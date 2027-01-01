//! Name resolution and desugaring into core terms (`docs/LANGUAGE.md` sections 3, 4
//! and 6).
//!
//! Errors inside an expression are reported and replaced by a `Hole`, so one declaration
//! can report several independent errors. A declaration with any error is not returned,
//! but its name is still added to the globals.

use crate::ast::{self, Arm as SArm, BinOp, Expr, ExprKind, Param as SParam, Stmt};
use crate::by;
use crate::codes;
use crate::constant;
use crate::depth::{self, MAX_CORE_DEPTH};
use crate::derive;
use crate::foreign::{self, Declared};
use crate::habits::instead_of_name;
use crate::hoist;
use crate::implied;
use crate::interfaces;
use crate::lexer;
use crate::made;
use crate::notes::Noted;
use crate::parser::{self, Header, HeaderKind, Item};
use crate::rounds;
use crate::services;
use crate::short;
use crate::similar::similar;
use crate::unique;
use crate::{Derived, Globals, Lookup, Vis};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use vow_core::builtins::*;
use vow_core::{
    Arith, Arm, AxiomDecl, CtorDecl, DataDecl, Decl, Diag, ExternDecl, FnDecl, FnKind, Form, Lends, Link, LoopVar, Motive, Mult, Name,
    Overflow, Param, RecDecl, Rounds, Run, Span, Term, TermRef, TypeConstDecl,
};

fn name(s: &str) -> Name {
    Rc::from(s)
}

/// The core binder name of a local: the binder `%x%N` of a pattern or of a service is `x`. A name
/// that the program does not have, `%tN` or `%part`, keeps its mark ([`vow_core::shown::name`]).
fn binder_name(s: &str) -> Name {
    name(crate::services::unnumbered(s))
}

/// The global that a `decreases` function `f` declares beside itself.
fn unfold_name(f: &str) -> String {
    format!("{f}.unfold")
}

/// Whether the name stands there itself: what a `derive` writes has the place of that word.
fn is_written(id: &ast::Ident) -> bool {
    (id.span.end - id.span.start) as usize == id.name.len()
}

fn mult(ghost: bool) -> Mult {
    if ghost {
        Mult::Ghost
    } else {
        Mult::Many
    }
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn global(n: &str, span: Span) -> TermRef {
    Rc::new(Term::Global { name: name(n.strip_prefix("%.").unwrap_or(n)), span })
}

fn hole(span: Span) -> TermRef {
    Rc::new(Term::Hole { span })
}

fn app(fun: TermRef, arg: TermRef, span: Span) -> TermRef {
    Rc::new(Term::App { fun, arg, span })
}

fn is_list(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::List(_))
}

/// The `Array` with the elements of the list `t`.
fn array_of(t: TermRef) -> TermRef {
    let span = t.span();
    let left_out = || Rc::new(Term::LeftOut { span });
    [left_out(), left_out(), t, Rc::new(Term::Auto { span })].into_iter().fold(global("vec.table_array", span), |f, x| app(f, x, span))
}

/// In how many vectors the type `ty` has an `Array(..)`: 0 for one itself, 1 for `vec.Vec(Array(..))`.
fn array_in(ty: &Term) -> Option<usize> {
    let (mut head, mut first) = (ty, None);
    while let Term::App { fun, arg, .. } = head {
        (head, first) = (fun, Some(arg));
    }
    match (head, first) {
        (Term::Global { name, .. }, Some(_)) if **name == *ARRAY => Some(0),
        (Term::Global { name, .. }, Some(of)) if matches!(&**name, "vec.Vec" | "vec.Table") => array_in(of).map(|n| n + 1),
        _ => None,
    }
}

fn boolean(value: bool, span: Span) -> TermRef {
    global(if value { BOOL_TRUE } else { BOOL_FALSE }, span)
}

/// A match on a `Bool`: `if scrut with proof { then_ } else { else_ }`. `!a`, `a && b` and
/// `a || b` are that, too.
fn cond(scrut: TermRef, proof: Option<&str>, then_: (TermRef, Span), else_: (TermRef, Span), span: Span) -> TermRef {
    let arm = |ctor: &str, (body, span): (TermRef, Span)| Arm { ctor: name(ctor), binders: Vec::new(), mults: Vec::new(), body, span };
    let arms = vec![arm("true", then_), arm("false", else_)];
    Rc::new(Term::Match { scrut, scrut_ty: None, eq_name: proof.map(name), motive: None, arms, borrow: false, span })
}

/// Whether an expression is a name, perhaps in braces.
fn is_name(mut e: &Expr) -> bool {
    loop {
        match &e.kind {
            ExprKind::Name(_) => return true,
            ExprKind::Block(b) if b.stmts.is_empty() => e = &b.tail,
            _ => return false,
        }
    }
}

/// `!scrut`.
fn not(scrut: TermRef, span: Span) -> TermRef {
    cond(scrut, None, (boolean(false, span), span), (boolean(true, span), span), span)
}

/// The name of the proof that a branch has of its condition when the program gives it none.
/// No expression can mention it; `auto` finds it by its type.
const UNNAMED: &str = "_";

/// The text of a file and what it may mention.
#[derive(Clone, Copy)]
pub(crate) struct File<'a> {
    pub src: &'a str,
    pub vis: Vis<'a>,
    pub allow_builtin: bool,
    /// Set for a function that an interface or an instance stands for.
    pub own: Option<&'a interfaces::Own>,
}

pub(crate) fn resolve_items(
    globals: &mut Globals,
    items: Vec<Item>,
    file: File,
    notes: &mut Noted,
    derived: &mut Vec<Derived>,
    diags: &mut Vec<Diag>,
) -> Vec<Decl> {
    let File { src, vis, allow_builtin, own: members } = file;
    let mut out = Vec::new();
    let mut later: HashMap<String, Option<FnKind>> =
        items.iter().flat_map(|i| declared(i).into_iter().map(move |n| (n, function_kind(i)))).collect();
    for item in items {
        for n in declared(&item) {
            later.remove(&n);
        }
        match item {
            Item::Failed(Some(header)) => register_header(globals, header, vis.file),
            Item::Failed(None) => {}
            Item::Group(mut members, span) => {
                let before = diags.len();
                for d in &mut members {
                    open(globals, d, vis, &later, diags);
                }
                let own = implied::complete(&mut members.iter_mut().collect::<Vec<_>>(), globals, vis, &later, notes.at(src), None, diags);
                let tests: Vec<_> = members.iter().filter_map(|d| tested(globals, d, vis)).collect();
                with_services(globals, &mut members, src, vis, &later, diags);
                let mut r = Resolver {
                    globals,
                    vis,
                    allow_builtin,
                    locals: Vec::new(),
                    aliases: Vec::new(),
                    loops: Vec::new(),
                    size: false,
                    signature: false,
                    members: members.iter().filter_map(|d| Some(function_name(d)?.to_string())).collect(),
                    later: &later,
                    lemmas: members.iter().filter_map(lemma).collect(),
                    diags,
                };
                // Every member is declared before the first body is read. A signature that
                // mentions one is refused by the kernel, which checks them with none declared.
                let declared: Vec<bool> = members.iter().map(|d| r.declare_function(d)).collect();
                let mut fns = members.into_iter().zip(declared).filter_map(|(d, ok)| r.function(d, ok));
                let group = fns.next().map(|first| RecDecl { first, rest: fns.collect(), span });
                let good = diags.len() == before;
                if good {
                    out.extend(group.map(Decl::Rec));
                }
                globals.insert_own(own);
                for d in tests.iter().filter(|_| good) {
                    out.extend(property(globals, d, file, derived, diags));
                }
            }
            Item::Decl(d) if matches!(*d, ast::Decl::Interface { .. }) => out.extend(interface(globals, *d, file, &later, diags)),
            Item::Decl(d) if matches!(*d, ast::Decl::Instance(_)) => {
                let ast::Decl::Instance(i) = *d else { continue };
                out.extend(instance(globals, &i, file, &later, diags));
            }
            Item::Decl(mut d) if matches!(*d, ast::Decl::Service { .. }) => {
                open(globals, &mut d, vis, &later, diags);
                let own = implied::complete(&mut [&mut *d], globals, vis, &later, notes.at(src), None, diags);
                let ast::Decl::Service { name, params, ops, span } = *d else { continue };
                globals.insert_operations(name.name.clone(), own);
                let before = diags.len();
                let (service, decls) = services::declare(&name, &params, &ops, span, globals, vis, diags);
                for d in decls {
                    // Each would report the same names.
                    if diags.len() == before {
                        let items = vec![Item::Decl(Box::new(d))];
                        out.extend(resolve_items(globals, items, file, &mut Noted::default(), &mut Vec::new(), diags));
                    }
                }
                let service = service.checked(diags.len() == before);
                globals.services.entry(name.name).or_insert(Rc::new(service));
            }
            Item::Decl(d) if matches!(*d, ast::Decl::Foreign { .. }) => {
                let header = crate::parser::header_of(&d);
                let ast::Decl::Foreign { name, what, span } = *d else { continue };
                let before = diags.len();
                let (decls, known) = foreign::declare(&name, what, span, globals, vis, diags);
                if diags.len() > before {
                    register_header(globals, header, vis.file);
                }
                for d in decls {
                    // The one that uses the other is the later one.
                    if diags.len() == before {
                        // An opaque type is written like a builtin one, which only the library may declare.
                        let file = File { allow_builtin: matches!(d, ast::Decl::TypeConst { .. }), ..file };
                        out.extend(resolve_items(
                            globals,
                            vec![Item::Decl(Box::new(d))],
                            file,
                            &mut Noted::default(),
                            &mut Vec::new(),
                            diags,
                        ));
                    }
                }
                if let Some(k) = known.filter(|_| diags.len() == before) {
                    globals.foreign.insert(name.name, k);
                }
            }
            Item::Decl(mut d) => {
                let before = diags.len();
                let ty = derive::type_info(&d).map(|(n, i)| (n.to_string(), i));
                if members.is_none() {
                    open(globals, &mut d, vis, &later, diags);
                }
                // A `derive` of the program gets the type as it is written.
                let written = match &*d {
                    ast::Decl::Data { derives, attrs, .. } if !attrs.is_empty() || derives.iter().any(|w| !made::is_built_in(&w.name)) => {
                        Some((d.clone(), derives.clone()))
                    }
                    _ => None,
                };
                let own = implied::complete(&mut [&mut *d], globals, vis, &later, notes.at(src), members, diags);
                // Its conditions are known as such now.
                let read_with = derive::read_with(&d, &|n| globals.type_info(n, vis));
                let layers = derive::layers(&d, &|n| globals.refines(n).map(str::to_string));
                let words = match &*d {
                    ast::Decl::Data { derives, refines, .. } if *refines || !derives.is_empty() => Some((d.clone(), derives.clone())),
                    _ => None,
                };
                let fields = if words.is_some() { derive::field_paths(&d, src, globals, vis) } else { HashSet::new() };
                let test = tested(globals, &d, vis);
                with_services(globals, std::slice::from_mut(&mut *d), src, vis, &later, diags);
                let mut r = Resolver {
                    globals,
                    vis,
                    allow_builtin,
                    locals: Vec::new(),
                    aliases: Vec::new(),
                    loops: Vec::new(),
                    size: false,
                    signature: false,
                    members: function_name(&d).map(str::to_string).into_iter().collect(),
                    later: &later,
                    lemmas: lemma(&d).into_iter().collect(),
                    diags,
                };
                if let Some(decl) = r.decl(*d) {
                    if diags.len() == before {
                        out.push(decl);
                    }
                }
                globals.insert_own(own);
                if let Some((n, mut i)) = ty {
                    if let Some(shape) = &mut i.shape {
                        shape.layers = layers;
                    }
                    globals.insert_type(n, derive::TypeInfo { read_with, ..i });
                }
                if let Some(d) = test.filter(|_| diags.len() == before) {
                    out.extend(property(globals, &d, file, derived, diags));
                }
                if let Some((d, words)) = words.filter(|_| diags.len() == before) {
                    // Each word sees what the ones before it declared, so one at a time.
                    let sorted = derive::WORDS.iter().filter_map(|w| words.iter().find(|x| x.name == *w));
                    // A refinement has a function that tests its condition, where that can be written.
                    let own = match &*d {
                        ast::Decl::Data { refines: true, name, .. } if globals.visible_kind("option.Option", vis).is_some() => {
                            Some(ast::Ident { name: derive::CHECK.into(), span: name.span })
                        }
                        _ => None,
                    };
                    for word in own.iter().chain(sorted) {
                        let text = match derive::expand(&d, word, &fields, src, globals, vis) {
                            Ok(text) => text,
                            Err(_) if word.name == derive::CHECK => continue,
                            Err(e) => {
                                diags.extend(e);
                                continue;
                            }
                        };
                        out.extend(written_for(globals, &text, word.span, &word.name, file, diags));
                        if let ast::Decl::Data { name, .. } = &*d {
                            derived.push(Derived {
                                data: name.name.clone(),
                                word: word.name.clone(),
                                span: word.span,
                                text,
                                made: None,
                                inner: Vec::new(),
                                by: None,
                                options: Vec::new(),
                            });
                        }
                    }
                }
                if let Some((d, words)) = written.filter(|_| diags.len() == before) {
                    let of = |w: &str| derive::options(w).iter().map(|o| (w.to_string(), o.to_string())).collect::<Vec<_>>();
                    let mut read: Vec<(String, String)> = words.iter().flat_map(|w| of(&w.name)).collect();
                    for word in words.iter().filter(|w| !made::is_built_in(&w.name)) {
                        if let Some(m) = made::make(globals, &d, word, &fields, file, diags) {
                            out.extend(m.decls);
                            derived.push(m.derived);
                            read.extend(m.options.into_iter().map(|o| (word.name.clone(), o)));
                        }
                    }
                    if diags.len() == before {
                        made::unread(&d, &read, diags);
                    }
                }
            }
        }
    }
    out
}

/// Writes out what `d` asks of its types, and remembers it for calls of `d`.
fn open(globals: &mut Globals, d: &mut ast::Decl, vis: Vis, later: &HashMap<String, Option<FnKind>>, diags: &mut Vec<Diag>) {
    let env = interfaces::Env { globals, vis, later: &|n| later.contains_key(n) };
    let bounds = interfaces::open(d, &env, diags);
    if let Some((name, defaults)) = by::declared(d, globals, vis, diags) {
        globals.defaults.entry(name).or_insert(defaults);
    }
    let Some((name, bounds)) = bounds else { return };
    let bounds = Rc::new(bounds);
    if let ast::Decl::Fn { decreases: Some(_), .. } = d {
        globals.bounds.entry(unfold_name(&name)).or_insert(bounds.clone());
    }
    globals.bounds.entry(name).or_insert(bounds);
}

/// The declarations of a function that an interface or an instance stands for.
fn made(globals: &mut Globals, made: interfaces::Made, bounds: interfaces::Bounds, file: File, diags: &mut Vec<Diag>) -> Vec<Decl> {
    if let ast::Decl::Fn { name, .. } = &made.decl {
        globals.bounds.entry(name.name.clone()).or_insert(Rc::new(bounds));
    }
    let file = File { own: Some(&made.own), ..file };
    resolve_items(globals, vec![Item::Decl(Box::new(made.decl))], file, &mut Noted::default(), &mut Vec::new(), diags)
}

fn interface(globals: &mut Globals, d: ast::Decl, file: File, later: &HashMap<String, Option<FnKind>>, diags: &mut Vec<Diag>) -> Vec<Decl> {
    let ast::Decl::Interface { name, params, bounds, members, .. } = d else { return Vec::new() };
    let known = |n: &str| later.contains_key(n);
    let mut out = Vec::new();
    if globals.is_of_library((&name.name, name.span, true), file.vis, &known, diags) {
        globals.interfaces.entry(name.name).or_insert_with(|| Rc::new(interfaces::Interface::failed(file.vis.file)));
        return out;
    }
    if globals.interfaces.contains_key(&name.name)
        || (!file.allow_builtin && globals.reserved_prefix(&name.name).is_some())
        || has_underscore_segment(&name.name)
    {
        let message = format!("invalid name for an interface: expected a new one outside those of the library, found `{}`", name.name);
        diags.push(Diag::new(codes::DUPLICATE_DECL, name.span, message));
        return out;
    }
    let before = diags.len();
    let env = interfaces::Env { globals, vis: file.vis, later: &known };
    let Some(mut opened) = interfaces::declare(&name, &params, &bounds, &members, &env, diags) else {
        globals.interfaces.insert(name.name, Rc::new(interfaces::Interface::failed(file.vis.file)));
        return out;
    };
    for m in &members {
        let env = interfaces::Env { globals, vis: file.vis, later: &known };
        let Some((function, asks)) = opened.member(m, &env, later, diags) else { break };
        if let Some((function, asks)) = opened.default(m) {
            let mut decls = made(globals, function, asks, file, diags);
            for f in decls.iter_mut().filter_map(|d| if let Decl::Fn(f) = d { Some(f) } else { None }) {
                f.member = Some(vow_core::MemberOf { of: None, member: format!("{}.{}", name.name, m.name.name).into() });
            }
            out.extend(decls);
        }
        let member = function.member();
        out.extend(made(globals, function, asks, file, diags));
        opened.add(member);
        // Each would report the same names, and the type of the parameter that stands for the member
        // those of its own once more.
        if diags.len() > before {
            let new = diags.split_off(before);
            let same = |o: &Diag, d: &Diag| o.message == d.message && (o.span == d.span || d.span == name.span);
            for (i, d) in new.iter().enumerate() {
                let again = new.iter().enumerate().any(|(k, o)| same(o, d) && (o.span != d.span || k < i));
                diags.extend((!again).then(|| d.clone()));
            }
            break;
        }
    }
    let (name, interface) = opened.done(diags.len() == before);
    globals.interfaces.insert(name, Rc::new(interface));
    out
}

fn instance(
    globals: &mut Globals,
    i: &ast::Instance,
    file: File,
    later: &HashMap<String, Option<FnKind>>,
    diags: &mut Vec<Diag>,
) -> Vec<Decl> {
    let known = |n: &str| later.contains_key(n);
    let mut out = Vec::new();
    let env = interfaces::Env { globals, vis: file.vis, later: &known };
    let before = diags.len();
    let members = interfaces::members(i, &env, diags);
    let declared = interfaces::Declared { file: file.vis.file, good: diags.len() == before };
    let known = globals.instances.entry((i.interface.name.clone(), i.of.name.clone())).or_insert(declared);
    known.good |= declared.good;
    let before = diags.len();
    for mut m in members {
        open(globals, &mut m.decl, file.vis, later, diags);
        // Once, and not for every member.
        if diags.len() > before {
            break;
        }
        let ast::Decl::Fn { name, .. } = &m.decl else { continue };
        globals.members.insert(name.name.clone(), m.note.clone());
        let bounds = globals.bounds.get(&name.name).map(|b| (**b).clone()).unwrap_or_default();
        let (name, member) = (name.name.clone(), m.member().map(|k| k.full().to_string()));
        let mut decls = made(globals, m, bounds, file, diags);
        for d in &mut decls {
            if let (Decl::Fn(f), Some(member)) = (d, &member) {
                if *f.name == *name {
                    f.member = Some(vow_core::MemberOf { of: Some(i.of.name.as_str().into()), member: member.as_str().into() });
                }
            }
        }
        out.extend(decls);
    }
    out
}

/// Makes parameters of the services in `decls`, which are one declaration or a group, and
/// remembers what each needs.
fn with_services(
    globals: &mut Globals,
    decls: &mut [ast::Decl],
    src: &str,
    vis: Vis,
    later: &HashMap<String, Option<FnKind>>,
    diags: &mut Vec<Diag>,
) {
    let own: Vec<_> = decls.iter().filter_map(|d| services::needs_of(d, src)).collect();
    let env = services::Env { globals, vis, own: &own, later: &|n| later.contains_key(n) };
    let uses: Vec<_> = decls.iter_mut().map(|d| services::expand(d, &env, diags)).collect();
    let names = decls.iter().map(|d| declared_by(d).pop());
    let uses: HashMap<_, _> = names.zip(uses).filter_map(|(n, u)| Some((n?, u))).collect();
    for (name, needs) in own {
        let needs = needs.using(uses.get(&name).cloned().unwrap_or_default());
        globals.needs.entry(name).or_insert(needs);
    }
}

/// The declarations of `text`, which stands for `word` at `span`.
fn written_for(globals: &mut Globals, text: &str, span: Span, word: &str, file: File, diags: &mut Vec<Diag>) -> Vec<Decl> {
    let before = diags.len();
    let mut tokens = lexer::lex(file.vis.file, text, diags);
    tokens.iter_mut().for_each(|t| t.span = span);
    let items = parser::parse(&tokens, diags);
    let out = resolve_items(globals, items, File { src: text, ..file }, &mut Noted::default(), &mut Vec::new(), diags);
    for x in &mut diags[before..] {
        x.notes.push(crate::derived_note(word));
    }
    out
}

/// A copy of `d`, whose conditions are parameters by now and which has none for services, when it may be a test with parameters that is to be run.
fn tested(globals: &Globals, d: &ast::Decl, vis: Vis) -> Option<ast::Decl> {
    let there = matches!(d, ast::Decl::Fn { name, params, .. } if name.name.starts_with("test.") && !params.is_empty());
    (there && globals.tested == Some(vis.file)).then(|| d.clone())
}

/// What runs the test `d` ([`derive::property`]).
fn property(globals: &mut Globals, d: &ast::Decl, file: File, derived: &mut Vec<Derived>, diags: &mut Vec<Diag>) -> Vec<Decl> {
    let ast::Decl::Fn { name, .. } = d else { return Vec::new() };
    match derive::property(d, file.src, globals, file.vis) {
        None => Vec::new(),
        Some(Err(e)) => {
            diags.extend(e);
            Vec::new()
        }
        Some(Ok((data, text))) => {
            // What is written has procs under `test.` that look like tests and are none.
            let of = globals.tested.take();
            let out = written_for(globals, &text, name.span, crate::TEST_WORD, file, diags);
            globals.tested = of;
            derived.push(Derived {
                data,
                word: crate::TEST_WORD.into(),
                span: name.span,
                text,
                made: None,
                inner: Vec::new(),
                by: None,
                options: Vec::new(),
            });
            out
        }
    }
}

/// The names that `item` declares, of its constructors too.
fn declared(item: &Item) -> Vec<String> {
    let (name, ctors): (&str, Vec<&str>) = match item {
        Item::Failed(None) => return Vec::new(),
        Item::Group(members, _) => return members.iter().flat_map(declared_by).collect(),
        Item::Failed(Some(h)) => match &h.kind {
            HeaderKind::Data { ctors, .. } => (&h.name, ctors.iter().map(|(c, _)| c.as_str()).collect()),
            _ => (&h.name, Vec::new()),
        },
        Item::Decl(d) => return declared_by(d),
    };
    with_ctors(name, ctors)
}

/// Whether `item` declares procs or `fn`s, if either.
fn function_kind(item: &Item) -> Option<FnKind> {
    let of = |d: &ast::Decl| match d {
        ast::Decl::Fn { kind, .. } => Some(*kind),
        ast::Decl::Foreign { what: Declared::Proc { .. }, .. } => Some(FnKind::Proc),
        _ => None,
    };
    match item {
        Item::Group(members, _) => members.first().and_then(of),
        Item::Decl(d) => of(d),
        Item::Failed(Some(Header { kind: HeaderKind::Fn { kind, .. }, .. })) => Some(*kind),
        Item::Failed(_) => None,
    }
}

/// The name of the function that `d` declares.
fn function_name(d: &ast::Decl) -> Option<&str> {
    match d {
        ast::Decl::Fn { name, .. } | ast::Decl::Extern { name, .. } => Some(&name.name),
        _ => None,
    }
}

fn declared_by(d: &ast::Decl) -> Vec<String> {
    match d {
        ast::Decl::Data { name, ctors, .. } => with_ctors(&name.name, ctors.iter().map(|c| c.name.name.as_str()).collect()),
        ast::Decl::Service { name, ops, .. } => {
            with_ctors(&name.name, ops.iter().filter(|o| o.real.is_some()).map(|o| o.name.name.as_str()).collect())
        }
        ast::Decl::Instance(_) => Vec::new(),
        ast::Decl::Fn { name, .. }
        | ast::Decl::Extern { name, .. }
        | ast::Decl::TypeConst { name, .. }
        | ast::Decl::Axiom { name, .. }
        | ast::Decl::Interface { name, .. } => {
            vec![name.name.clone()]
        }
        ast::Decl::Foreign { name, what: Declared::Struct(c), .. } => with_ctors(&name.name, vec![&c.name.name]),
        ast::Decl::Foreign { name, .. } => vec![name.name.clone()],
    }
}

fn with_ctors(name: &str, ctors: Vec<&str>) -> Vec<String> {
    ctors.into_iter().map(|c| format!("{name}.{c}")).chain([name.to_string()]).collect()
}

fn has_underscore_segment(path: &str) -> bool {
    path.split('.').any(|s| s == "_")
}

fn fn_kind(kind: FnKind, params: u32) -> GlobalKind {
    match kind {
        FnKind::Total => GlobalKind::Fn { params },
        FnKind::Proc => GlobalKind::Proc { params },
    }
}

fn register_header(globals: &mut Globals, h: Header, file: u32) {
    if has_underscore_segment(&h.name) || globals.is_taken(&h.name) || globals.reserved_prefix(&h.name).is_some() {
        return;
    }
    match h.kind {
        HeaderKind::Data { params, ctors } => {
            globals.insert(h.name.clone(), GlobalKind::Data { params }, file);
            for (c, fields) in ctors {
                let full = format!("{}.{}", h.name, c);
                if c != "_" && !globals.is_taken(&full) {
                    globals.insert(full, GlobalKind::Ctor { params, fields }, file);
                }
            }
        }
        HeaderKind::Fn { kind, params, decreases } => {
            let unfold = unfold_name(&h.name);
            // The types are not known, so a call that gives fewer arguments is no error.
            globals.insert_implied(h.name.clone(), implied::Implied { params, facts: params, ..implied::Implied::default() });
            globals.insert(h.name, fn_kind(kind, params), file);
            if decreases && !globals.is_taken(&unfold) {
                globals.insert(unfold, GlobalKind::Fn { params }, file);
            }
        }
        HeaderKind::Axiom => globals.insert(h.name, GlobalKind::Const, file),
        HeaderKind::Const { table } => {
            let unfold = unfold_name(&h.name);
            globals.insert_constant(h.name, file);
            if table && !globals.is_taken(&unfold) {
                globals.insert(unfold, GlobalKind::Fn { params: 0 }, file);
            }
        }
        HeaderKind::TypeConst { params } => globals.insert(h.name, GlobalKind::TypeConst { params }, file),
        HeaderKind::Interface => {
            globals.interfaces.entry(h.name).or_insert(Rc::new(interfaces::Interface::failed(file)));
        }
        HeaderKind::Service => {
            globals.services.insert(h.name.clone(), Rc::new(services::Service::failed()));
            globals.insert(h.name, GlobalKind::Proc { params: 0 }, file)
        }
    }
}

/// The name of the lemma that `d` gets for its measure.
fn lemma(d: &ast::Decl) -> Option<String> {
    match d {
        ast::Decl::Fn { kind: FnKind::Total, name, decreases: Some(_), constant: false, .. } => Some(unfold_name(&name.name)),
        _ => None,
    }
}

enum Head {
    /// `K.f..` where this many bytes are the name of a constant `K`.
    Part(usize),
    Underscore,
    Local(u32),
    /// `x.f..` where `x` is this local variable and no visible global but a constant has that name, or only a function that
    /// cannot be mentioned in the signature that this is.
    Field(u32),
    Special(&'static str, usize),
    Global(GlobalKind),
    /// A global declared in a file this file cannot see.
    Hidden,
    Unknown,
}

struct Resolver<'a> {
    globals: &'a mut Globals,
    vis: Vis<'a>,
    allow_builtin: bool,
    locals: Vec<String>,
    /// Other names of locals (`ExprKind::Rename`): the name, the position in `locals` of what
    /// it means, and how many locals were there when it was given.
    aliases: Vec<(String, usize, usize)>,
    /// The enclosing loops, innermost last, with their number of variables. A lambda
    /// pushes `None`: `continue` and `break` cannot reach through it.
    loops: Vec<Option<usize>>,
    /// Whether the place is an argument in the type of a parameter, where an unknown name is most
    /// likely a size.
    size: bool,
    /// Whether this is a signature. It can mention everything but the functions of `members`.
    signature: bool,
    /// The functions that are declared here: one, or those of a group.
    members: HashSet<String>,
    /// The names that this file declares after the current declaration.
    later: &'a HashMap<String, Option<FnKind>>,
    /// The lemmas `f.unfold` of the functions that are being declared, which are there after them.
    lemmas: Vec<String>,
    diags: &'a mut Vec<Diag>,
}

/// In `loops`, any number of variables.
const ANY: usize = usize::MAX;

/// How many diagnostics a file may have for an unknown name to get a hint.
const MAX_NOTED: usize = 50;

impl<'a> Resolver<'a> {
    fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diag::new(code, span, message));
    }

    /// What `op` stands for when it is `+`, `-` or `*` in a file where these do not wrap.
    fn arithmetic(&self, op: BinOp) -> Option<Form> {
        let prove = match self.globals.overflow(self.vis.file) {
            Overflow::Prove => true,
            Overflow::Trap => false,
            Overflow::Wrap => return None,
        };
        let op = match op {
            BinOp::Add => Arith::Add,
            BinOp::Sub => Arith::Sub,
            BinOp::Mul => Arith::Mul,
            _ => return None,
        };
        Some(Form::Arith { op, prove })
    }

    fn insert(&mut self, n: String, kind: GlobalKind) {
        self.globals.insert(n, kind, self.vis.file);
    }

    /// Reports a `builtin` declaration in a file that may not have one.
    fn check_builtin_allowed(&mut self, span: Span) -> bool {
        if self.allow_builtin {
            return true;
        }
        let kw = Span::new(span.file, span.start, span.start.saturating_add(7).min(span.end));
        self.error(
            codes::BUILTIN_NOT_ALLOWED,
            kw,
            "builtin declaration outside the standard library: expected `fn`, `proc`, `type` \
             or `extern`, found `builtin`"
                .to_string(),
        );
        false
    }

    // ---- declarations ----

    /// Reports `_` segments and duplicates. Returns whether the name may be declared.
    fn decl_name_ok(&mut self, id: &ast::Ident) -> bool {
        if has_underscore_segment(&id.name) {
            self.error(
                codes::UNDERSCORE,
                id.span,
                format!("invalid declaration name: expected a name without a `_` segment, found `{}`", id.name),
            );
            false
        } else if let Some(i) = interfaces::operated(self.globals, &id.name) {
            let message = format!("`{}` would hide what `{i}` gives the operators: expected another name, or `by derive` in that instance after this function, found a second one", id.name);
            self.error(codes::INSTANCE_HIDDEN, id.span, message);
            false
        } else if self.globals.is_at_module(self.vis.file) && self.of_library(&id.name, id.span, is_written(id)) {
            // Of `std/std.vow`, too, whose names are reserved.
            !self.globals.is_taken(&id.name)
        } else if let Some(prefix) =
            self.globals.reserved_prefix(&id.name).filter(|_| !self.allow_builtin && !self.globals.is_member(&id.name))
        {
            let prefix = prefix.to_string();
            self.error(
                codes::RESERVED_PREFIX,
                id.span,
                format!("reserved name: expected a name outside `{prefix}` and `{prefix}.*`, which belong to the library that reserved them, found `{}`", id.name),
            );
            false
        } else if self.of_library(&id.name, id.span, is_written(id)) {
            // One that is not there is declared all the same: what uses it has no error of its own.
            !self.globals.is_taken(&id.name)
        } else if self.globals.is_taken(&id.name) {
            self.error(
                codes::DUPLICATE_DECL,
                id.span,
                format!("duplicate declaration: expected a new name, found `{}` which is already declared", id.name),
            );
            false
        } else {
            true
        }
    }

    /// Reports a name of the library, and says whether it is one.
    fn of_library(&mut self, name: &str, span: Span, written: bool) -> bool {
        let later = self.later;
        self.globals.is_of_library((name, span, written), self.vis, &|n| later.contains_key(n), self.diags)
    }

    /// Reports a constant `a.b.c` beside another one `a.b`, whose field `c` has the same path.
    fn constant_name_ok(&mut self, id: &ast::Ident) -> bool {
        let Some(other) = self.globals.overlapping_constant(&id.name).map(str::to_string) else { return true };
        let (short, long) = if other.len() < id.name.len() { (&other, &id.name) } else { (&id.name, &other) };
        let message =
            format!("two meanings of a name: expected a name that is no field of another constant, found `{long}` beside `{short}`");
        self.error(codes::DUPLICATE_DECL, id.span, message);
        false
    }

    /// Reports the first expression whose core term would be too deep to build safely.
    /// Each expression comes with the number of binders around it: the kernel nests
    /// parameters and fields into `Pi` chains, so a wide declaration is a deep term.
    fn too_deep<'e>(&mut self, exprs: impl IntoIterator<Item = (&'e Expr, usize)>) -> bool {
        for (e, binders) in exprs {
            let depth = depth::bound(e).saturating_add(binders as u64);
            if depth > MAX_CORE_DEPTH {
                self.error(
                    codes::NESTING_TOO_DEEP,
                    e.span,
                    format!(
                        "expression nested too deeply: expected a core term at most \
                         {MAX_CORE_DEPTH} levels deep, found one up to {depth} levels deep"
                    ),
                );
                return true;
            }
        }
        false
    }

    /// Declares the function `d` by its name and its number of parameters. False when the name
    /// cannot be declared, which is reported.
    fn declare_function(&mut self, d: &ast::Decl) -> bool {
        let ast::Decl::Fn { kind, name, params, constant, .. } = d else { return false };
        let ok = self.decl_name_ok(name) && (!constant || self.constant_name_ok(name));
        if ok {
            if *constant {
                self.globals.insert_constant(name.name.clone(), self.vis.file);
            } else {
                self.insert(name.name.clone(), fn_kind(*kind, count(params.len())));
            }
        }
        ok
    }

    /// The positions of the `ref` parameters that the result of `-> ref T` or `-> ref(a, b) T` is a part of.
    fn lends(&mut self, lends: Option<&ast::Lends>, params: &[ast::Param], host: Option<&str>) -> Lends {
        let l = lends?;
        let at = |i: usize| count(i);
        let borrowed: Vec<u32> = params.iter().enumerate().filter(|(_, p)| p.mult == Mult::Ref).map(|(i, _)| at(i)).collect();
        if let Some(what) = host {
            self.error(
                codes::LENDS,
                l.span,
                format!("expected a result that the caller owns, because {what} has a caller that is no Vow program, found `-> ref`"),
            );
        } else if borrowed.is_empty() {
            let msg = "expected a `ref` parameter that the result `-> ref` is a part of, found none";
            self.error(codes::LENDS, l.span, msg.to_string());
        }
        if l.of.is_empty() {
            return Some(borrowed);
        }
        let mut of = Vec::new();
        for id in &l.of {
            let found = params.iter().rposition(|p| p.name.name == id.name).filter(|i| params[*i].mult == Mult::Ref);
            match found.map(at) {
                Some(i) if !of.contains(&i) => of.push(i),
                Some(_) => self.error(codes::LENDS, id.span, format!("expected each parameter once, found `{}` twice", id.name)),
                None => self.error(codes::LENDS, id.span, format!("expected a `ref` parameter of this function, found `{}`", id.name)),
            }
        }
        of.sort_unstable();
        Some(of)
    }

    /// The function `d`, for which [`Resolver::declare_function`] returned `ok`.
    fn function(&mut self, d: ast::Decl, ok: bool) -> Option<FnDecl> {
        let ast::Decl::Fn { kind, name: id, params, ret, lends, decreases, ends, body, export, compile, needs: _, constant, span } = d
        else {
            return None;
        };
        if constant {
            self.constant(&id.name, &body);
        }
        let env = hoist::Env { globals: self.globals, vis: self.vis };
        let reported = self.diags.len();
        let mut body = hoist::hoist_fn(env, kind, &params, &ret, decreases.as_ref(), body, self.diags);
        let n = params.len();
        let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
        let measure = decreases.iter().map(|m| (m, n));
        let deep = self.too_deep(types.chain([(&ret, n), (&body, n)]).chain(measure));
        // `f.unfold` is declared after `f`'s body, which therefore cannot use it.
        let unfold = decreases.as_ref().filter(|_| ok && kind == FnKind::Total).map(|m| m.span);
        if deep {
            if let Some(at) = unfold {
                self.declare_unfold(&id.name, count(n), at);
            }
            return None;
        }
        if self.diags.len() == reported {
            unique::check(&mut body);
        }
        self.signature = true;
        let core_params = self.params(&params);
        let ret = self.expr(&ret);
        let decreases = decreases.as_ref().map(|m| self.expr(m));
        self.signature = false;
        let body = self.expr(&body);
        // A name reported there may have been moved to where it is unknown.
        let par: Vec<Span> = self.diags[reported..].iter().filter(|d| d.code == codes::PAR_EARLIER_RESULT).map(|d| d.span).collect();
        self.diags.retain(|d| d.code != codes::UNKNOWN_NAME || !par.contains(&d.span));
        self.locals.clear();
        if let Some(at) = unfold {
            self.declare_unfold(&id.name, count(n), at);
        }
        let host = if export { Some("an `export`") } else { None };
        let lends = self.lends(lends.as_ref(), &params, host);
        Some(FnDecl {
            kind,
            name: name(&id.name),
            params: core_params,
            ret,
            lends,
            assumes: Vec::new(),
            limits: Vec::new(),
            body,
            export,
            compile,
            decreases,
            ends,
            constant,
            member: None,
            span,
        })
    }

    /// Reports the first part of the value `e` of the constant `name` that is not known before the program
    /// runs.
    fn constant(&mut self, name: &str, e: &Expr) {
        if let Some((at, what)) = constant::unknown(name, e, self.globals, self.vis) {
            let message = format!("expected literals, operators, constructors and other constants as the value of a `const`, found {what}");
            self.diags.push(
                Diag::new(codes::CONST_VALUE, at.span, message)
                    .note("hint: a `fn` without parameters may compute its value: `fn limit() -> i64 { .. }`, used as `limit()`"),
            );
        }
    }

    /// Resolves one declaration. Returns `None` when it is too deep to resolve; the
    /// caller drops it anyway when any error was reported.
    fn decl(&mut self, d: ast::Decl) -> Option<Decl> {
        match d {
            ast::Decl::Data { name: id, params, sort, ctors, refines: _, derives: _, attrs: _, span } => {
                let ok = self.decl_name_ok(&id);
                let n_params = count(params.len());
                if ok {
                    self.insert(id.name.clone(), GlobalKind::Data { params: n_params });
                }
                hoist::check_data(hoist::Env { globals: self.globals, vis: self.vis }, &params, &ctors, self.diags);
                let n = params.len();
                let types = params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| (&p.ty, i))
                    .chain(ctors.iter().flat_map(|c| c.fields.iter().enumerate().map(move |(i, f)| (&f.ty, n + i))));
                if self.too_deep(types) {
                    for c in &ctors {
                        let full = format!("{}.{}", id.name, c.name.name);
                        if ok && c.name.name != "_" && !self.globals.is_taken(&full) {
                            let fields = count(c.fields.len());
                            self.insert(full, GlobalKind::Ctor { params: n_params, fields });
                        }
                    }
                    return None;
                }
                let core_params = self.params(&params);
                let mut seen = HashSet::new();
                let mut core_ctors = Vec::new();
                let mut to_register = Vec::new();
                for c in &ctors {
                    let full = format!("{}.{}", id.name, c.name.name);
                    if c.name.name == "_" {
                        self.error(
                            codes::UNDERSCORE,
                            c.name.span,
                            "invalid constructor name: expected an identifier other than `_`, found `_`".to_string(),
                        );
                    } else if !seen.insert(c.name.name.clone()) {
                        self.error(
                            codes::DUPLICATE_CTOR,
                            c.name.span,
                            format!(
                                "duplicate constructor: expected a new constructor name in `{}`, found `{}` again",
                                id.name, c.name.name
                            ),
                        );
                    } else if ok && self.of_library(&full, c.name.span, false) {
                        if !self.globals.is_taken(&full) {
                            to_register.push((full, count(c.fields.len())));
                        }
                    } else if ok && self.globals.is_taken(&full) {
                        self.error(
                            codes::DUPLICATE_DECL,
                            c.name.span,
                            format!("duplicate declaration: expected a new name, found `{full}` which is already declared"),
                        );
                    } else {
                        to_register.push((full, count(c.fields.len())));
                    }
                    let fields = self.params(&c.fields);
                    self.locals.truncate(params.len());
                    if ok {
                        let arrays = fields.iter().enumerate().filter_map(|(i, f)| Some((i, array_in(&f.ty)?)));
                        let arrays = arrays.map(|(i, n)| ((format!("{}.{}", id.name, c.name.name), params.len() + i), n));
                        self.globals.arrays.extend(arrays);
                    }
                    core_ctors.push(CtorDecl { name: name(&c.name.name), fields, span: c.span });
                }
                self.locals.clear();
                if ok {
                    for (full, fields) in to_register {
                        self.insert(full, GlobalKind::Ctor { params: n_params, fields });
                    }
                }
                Some(Decl::Data(DataDecl { name: name(&id.name), params: core_params, sort, ctors: core_ctors, ends: Vec::new(), span }))
            }
            // `resolve_items` has replaced it.
            ast::Decl::Service { .. } | ast::Decl::Interface { .. } | ast::Decl::Instance(_) | ast::Decl::Foreign { .. } => None,
            ast::Decl::Fn { .. } => {
                let ok = self.declare_function(&d);
                self.function(d, ok).map(Decl::Fn)
            }
            ast::Decl::Extern { kind, name: id, params, ret, lends, link, span } => {
                let allowed = link != Link::Builtin || self.check_builtin_allowed(span);
                if self.decl_name_ok(&id) {
                    self.insert(id.name.clone(), fn_kind(kind, count(params.len())));
                }
                hoist::check_signature(hoist::Env { globals: self.globals, vis: self.vis }, &params, Some(&ret), self.diags);
                let n = params.len();
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
                if !allowed || self.too_deep(types.chain([(&ret, n)])) {
                    return None;
                }
                self.signature = true;
                let core_params = self.params(&params);
                let ret = self.expr(&ret);
                self.signature = false;
                self.locals.clear();
                let lends = self.lends(lends.as_ref(), &params, None);
                Some(Decl::Extern(ExternDecl { kind, name: name(&id.name), params: core_params, ret, lends, link, span }))
            }
            ast::Decl::TypeConst { name: id, params, sort, span } => {
                let allowed = self.check_builtin_allowed(span);
                if self.decl_name_ok(&id) {
                    let n = count(params.len());
                    self.insert(id.name.clone(), GlobalKind::TypeConst { params: n });
                }
                hoist::check_signature(hoist::Env { globals: self.globals, vis: self.vis }, &params, None, self.diags);
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
                if !allowed || self.too_deep(types) {
                    return None;
                }
                let core_params = self.params(&params);
                self.locals.clear();
                Some(Decl::TypeConst(TypeConstDecl { name: name(&id.name), params: core_params, sort, span }))
            }
            ast::Decl::Axiom { name: id, ty, span } => {
                hoist::check_axiom(hoist::Env { globals: self.globals, vis: self.vis }, &ty, self.diags);
                if self.too_deep([(&ty, 0)]) {
                    if self.decl_name_ok(&id) {
                        self.insert(id.name.clone(), GlobalKind::Const);
                    }
                    return None;
                }
                let core_ty = self.expr(&ty);
                if self.decl_name_ok(&id) {
                    self.insert(id.name.clone(), GlobalKind::Const);
                }
                Some(Decl::Axiom(AxiomDecl { name: name(&id.name), ty: core_ty, span }))
            }
        }
    }

    /// Declares `f.unfold` for the `decreases` function `f`, reporting a clash at the
    /// measure.
    fn declare_unfold(&mut self, f: &str, params: u32, measure: Span) {
        let unfold = unfold_name(f);
        if !self.of_library(&unfold, measure, false) && self.globals.is_taken(&unfold) {
            self.error(
                codes::DUPLICATE_DECL,
                measure,
                format!(
                    "duplicate declaration: expected `{unfold}`, which `decreases` declares for \
                     `{f}`, to be a new name, found it already declared"
                ),
            );
        } else {
            self.insert(unfold, GlobalKind::Fn { params });
        }
    }

    /// Resolves parameters in sequence, leaving their names pushed on `locals`.
    fn params(&mut self, params: &[SParam]) -> Vec<Param> {
        params
            .iter()
            .map(|p| {
                self.size = p.mult != Mult::Ghost && matches!(p.ty.kind, ExprKind::Call { .. });
                let ty = self.expr(&p.ty);
                self.size = false;
                self.locals.push(p.name.name.clone());
                Param { mult: p.mult, name: binder_name(&p.name.name), ty, span: p.span }
            })
            .collect()
    }

    // ---- names ----

    fn lookup(&self, n: &str) -> Option<u32> {
        self.position(n).map(|at| count(self.locals.len().saturating_sub(at + 1)))
    }

    /// The position in `locals` of what the local name `n` means.
    fn position(&self, n: &str) -> Option<usize> {
        let local = self.locals.iter().rposition(|l| l == n);
        let alias = self.aliases.iter().rfind(|(a, ..)| a == n);
        match (local, alias) {
            // The later of the two hides the other.
            (Some(l), Some((_, _, since))) if l >= *since => Some(l),
            (_, Some((_, target, _))) => Some(*target),
            (l, None) => l,
        }
    }

    fn classify(&self, path: &str) -> Head {
        if path == "_" {
            return Head::Underscore;
        }
        // The only name with a dot that a local has is that of a member for a type parameter.
        if let Some(i) = self.lookup(path) {
            return Head::Local(i);
        }
        match path.strip_prefix("%.").unwrap_or(path) {
            SPECIAL_EQ => return Head::Special(SPECIAL_EQ, 3),
            SPECIAL_REFL => return Head::Special(SPECIAL_REFL, 2),
            SPECIAL_EQ_ELIM => return Head::Special(SPECIAL_EQ_ELIM, 6),
            _ => {}
        }
        let found = self.globals.lookup(path, self.vis);
        // A constant looks like a field, so the variable or the shorter constant in front of it wins. A function does not: it
        // is called.
        let constant = self.globals.is_constant(path, self.vis);
        if constant || self.signature && self.members.contains(path) || !matches!(found, Lookup::Found(_)) {
            if let Some(i) = path.split_once('.').and_then(|(x, _)| self.lookup(x)) {
                return Head::Field(i);
            }
            if let Some(n) = self.constant_before(path).filter(|n| !constant || self.globals.is_constant(&path[..*n], self.vis)) {
                return Head::Part(n);
            }
        }
        match found {
            Lookup::Found(k) => Head::Global(k),
            Lookup::Hidden => Head::Hidden,
            Lookup::Missing => Head::Unknown,
        }
    }

    /// Reports a variable in what a `derive` of the program made that is in the way of something that the file of that
    /// `derive` sees under the same name, or of something that an expression of the type means by it. Which of them is meant nobody
    /// can tell.
    fn captured(&mut self, path: &str, span: Span) {
        let Some(making) = &self.globals.making else { return };
        let its = &making.its;
        let vis = Vis { file: self.vis.file, visible: Some(its) };
        let sees = |g: &Globals| g.file_of(path).is_some_and(|f| its.contains(&f)) && g.visible_kind(path, vis).is_some();
        // The other way round: a condition of the type reads a field, and since then the type has declared something with that name.
        if making.fields.contains(path) && making.is_field(path, span) && matches!(self.classify(path), Head::Global(_)) {
            let message =
                format!("`{path}` reads a field in the condition of `{}`, and is a declaration by now: it could be either", making.data);
            self.diags.push(Diag::new(codes::DERIVE_CAPTURE, span, message).note("give the field another name"));
            return;
        }
        let (seen, meant) = (sees(self.globals), making.meant.contains(path) && !making.is_field(path, span));
        if !(seen || meant) || !matches!(self.classify(path), Head::Local(_) | Head::Field(_)) {
            return;
        }
        if meant {
            let data = &making.data;
            let message = format!("`{path}` is a variable here, and `{data}` means something else by that name: it could be either");
            let note =
                "a `derive` reads fields into variables of its own, which `derive.fresh` names; else give what the type means another name";
            self.diags.push(Diag::new(codes::DERIVE_CAPTURE, span, message).note(note));
        } else {
            let message = format!("`{path}` is a variable here, and also a name that the `derive` sees: it could mean either");
            let note = "give one of the two another name; in a `derive`, `derive.fresh` makes one for a variable";
            self.diags.push(Diag::new(codes::DERIVE_CAPTURE, span, message).note(note));
        }
    }

    /// The length of the longest name of a constant that `path` starts with.
    fn constant_before(&self, path: &str) -> Option<usize> {
        let constant = |n: &usize| matches!(self.globals.lookup(&path[..*n], self.vis), Lookup::Found(GlobalKind::Const));
        path.rmatch_indices('.').map(|(n, _)| n).find(constant).filter(|n| &path[..*n] != I64)
    }

    fn underscore_error(&mut self, span: Span) {
        self.error(codes::UNDERSCORE, span, "`_` cannot be referenced: expected a named variable, found `_`".to_string());
    }

    fn unknown_error(&mut self, path: &str, span: Span) {
        // Once for each declaration: the first place says what to do.
        let size = std::mem::take(&mut self.size);
        self.error(
            codes::UNKNOWN_NAME,
            span,
            format!("unknown name: expected a local variable or a global declared earlier, found `{path}`"),
        );
        // Looking at every name takes time, and a file with this many errors has one cause.
        if self.diags.len() > MAX_NOTED {
            return;
        }
        let note = if self.lemmas.iter().any(|n| n == path) {
            let whole = if self.lemmas.len() == 1 { "function whose body it is about" } else { "group" };
            format!("hint: `{path}` is there after the {whole}: a proof that needs it goes there")
        } else if self.later.contains_key(path) {
            let group = match self.later[path] {
                Some(FnKind::Proc) => "; procs that call each other go in one group, `rec { proc .. proc .. }`",
                Some(FnKind::Total) => {
                    "; `fn`s that call each other go in one group, each with a measure: `rec { fn .. decreases n { .. } fn .. }`"
                }
                None => "",
            };
            format!("`{path}` is declared further down in this file; move its declaration up, before this one{group}")
        } else if let Some(hint) = instead_of_name(path) {
            hint.to_string()
        } else if size && !path.contains('.') {
            format!("hint: a size or a type that the parameters mention is a parameter itself, before them: `ghost {path}: i64`; a call leaves it out")
        } else {
            let known = || self.locals.iter().map(String::as_str).chain(self.globals.visible_names(self.vis)).filter(|n| !n.contains('%'));
            let quoted = |names: &[&str]| names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(" or ");
            // A function can have such a name as well: `Str.at`.
            let made = |n: &str| self.globals.visible_kind(n, self.vis).is_none_or(|k| matches!(k, GlobalKind::Ctor { .. }));
            let mut constructors: Vec<&str> = known().filter(|n| is_constructor(n, path) && made(n)).collect();
            constructors.sort_unstable();
            constructors.dedup();
            let last = path.rsplit('.').next().unwrap_or(path);
            if !constructors.is_empty() && constructors.len() <= 3 {
                format!("hint: in an expression a constructor has its type in front: {}", quoted(&constructors))
            } else if last != path && known().any(|n| n == last) {
                format!("hint: `{last}` is there without a name in front: an `import` adds none")
            } else {
                let names = similar(path, known());
                if names.is_empty() {
                    return;
                }
                format!("hint: did you mean {}?", quoted(&names))
            }
        };
        if let Some(d) = self.diags.last_mut() {
            d.notes.push(note);
        }
    }

    fn hidden_error(&mut self, path: &str, span: Span) {
        self.error(
            codes::NOT_VISIBLE,
            span,
            format!(
                "`{path}` is declared in a file that is not imported: expected a name from this \
                 file, an imported file or the standard library, found `{path}`"
            ),
        );
    }

    fn special_error(&mut self, form: &str, arity: usize, found: Option<usize>, span: Span) {
        let found = match found {
            None => "no argument list".to_string(),
            Some(1) => "1 argument".to_string(),
            Some(n) => format!("{n} arguments"),
        };
        self.error(
            codes::SPECIAL_ARITY,
            span,
            format!("special form `{form}` must be fully applied: expected exactly {arity} arguments, found {found}"),
        );
    }

    /// A name that is not the callee of a call.
    fn name_ref(&mut self, path: &str, span: Span) -> TermRef {
        self.captured(path, span);
        match self.classify(path) {
            Head::Underscore => self.underscore_error(span),
            Head::Local(idx) => return Rc::new(Term::Var { idx, span }),
            Head::Field(idx) => return self.field_access(idx, path, span),
            Head::Part(n) => return self.part_access(n, path, span),
            Head::Special(form, arity) => self.special_error(form, arity, None, span),
            Head::Global(GlobalKind::Fn { params: 0 } | GlobalKind::Proc { params: 0 }) => {
                self.error(codes::ZERO_PARAM_CALL, span, format!("`{path}` has no parameters: expected `{path}()`, found `{path}`"))
            }
            Head::Global(GlobalKind::Proc { params }) => self.error(
                codes::PROC_ARITY,
                span,
                format!("proc `{path}` must be called: expected exactly {params} arguments, found no argument list"),
            ),
            Head::Global(_) => return global(path, span),
            Head::Hidden => self.hidden_error(path, span),
            Head::Unknown => self.unknown_error(path, span),
        }
        hole(span)
    }

    /// The field access `path`, whose first name is the local variable `idx`.
    fn field_access(&mut self, idx: u32, path: &str, span: Span) -> TermRef {
        if has_underscore_segment(path) {
            self.underscore_error(span);
            return hole(span);
        }
        let var = Rc::new(Term::Var { idx, span });
        path.split('.').skip(1).fold(var, |scrut, f| Rc::new(Term::Field { scrut, field: name(f), span }))
    }

    /// The field access `path`, whose first `n` bytes are the name of a constant.
    fn part_access(&mut self, n: usize, path: &str, span: Span) -> TermRef {
        let (constant, fields) = (global(&path[..n], span), path[n..].trim_start_matches('.'));
        fields.split('.').fold(constant, |scrut, f| Rc::new(Term::Field { scrut, field: name(f), span }))
    }

    fn args(&mut self, args: &[Expr]) -> Vec<TermRef> {
        args.iter().map(|a| self.passed_proc(a).unwrap_or_else(|| self.expr(a))).collect()
    }

    /// The argument `e` when it is a proc that is passed on without being called: its name,
    /// or its name with only the first arguments, which the kernel requires to be ghost.
    fn passed_proc(&mut self, e: &Expr) -> Option<TermRef> {
        let (callee, given) = match &e.kind {
            ExprKind::Name(_) => (e, None),
            ExprKind::Call { callee, groups } if groups.len() == 1 => (&**callee, groups.first()),
            _ => return None,
        };
        let ExprKind::Name(path) = &callee.kind else { return None };
        let Head::Global(GlobalKind::Proc { params }) = self.classify(path) else { return None };
        if given.map_or(0, |g| g.args.len()) >= params as usize {
            return None;
        }
        let f = global(path, callee.span);
        let Some(g) = given else { return Some(f) };
        Some(self.args(&g.args).into_iter().fold(f, |f, x| app(f, x, g.span)))
    }

    fn apply(&mut self, mut head: TermRef, groups: &[ast::ArgGroup], ctor_hint: Option<&str>) -> TermRef {
        for g in groups {
            if g.args.is_empty() {
                let message = match ctor_hint {
                    Some(c) => format!("a constructor with no fields takes no parentheses: expected `{c}`, found `{c}()`"),
                    None => "empty argument list: expected at least one argument (`()` is only for a fn or proc \
                             with no parameters), found `()`"
                        .to_string(),
                };
                self.error(codes::EMPTY_ARGS, g.span, message);
                head = hole(g.span);
            }
            for arg in self.args(&g.args) {
                head = app(head, arg, g.span);
            }
        }
        head
    }

    fn call(&mut self, callee: &Expr, groups: &[ast::ArgGroup]) -> TermRef {
        let ExprKind::Name(path) = &callee.kind else {
            let head = self.expr(callee);
            return self.apply(head, groups, None);
        };
        let span = callee.span;
        let Some((g0, rest)) = groups.split_first() else {
            return self.name_ref(path, span);
        };
        self.captured(path, span);
        match self.classify(path) {
            Head::Underscore => {
                self.underscore_error(span);
                self.args(&g0.args);
                self.apply(hole(span), rest, None)
            }
            Head::Local(idx) => self.apply(Rc::new(Term::Var { idx, span }), groups, None),
            here @ (Head::Field(_) | Head::Part(_)) if g0.args.is_empty() => {
                let of = match here {
                    Head::Part(n) => &path[..n],
                    _ => path.split('.').next().unwrap_or(path),
                };
                self.diags.push(
                    Diag::new(
                        codes::EMPTY_ARGS,
                        Span::new(span.file, span.start, g0.span.end),
                        format!("empty argument list: a field of `{of}` cannot be called with `()`"),
                    )
                    .note("hint: there are no methods; the value is an argument, as in `Str.len(s)`, `Array.len(a)` and `vec.len(v)`"),
                );
                hole(span)
            }
            Head::Field(idx) => {
                let head = self.field_access(idx, path, span);
                self.apply(head, groups, None)
            }
            Head::Part(n) => {
                let head = self.part_access(n, path, span);
                self.apply(head, groups, None)
            }
            Head::Special(form, arity) => {
                let a = self.args(&g0.args);
                let head = if a.len() != arity {
                    self.special_error(form, arity, Some(a.len()), g0.span);
                    hole(g0.span)
                } else {
                    let s = g0.span;
                    let c = |i: usize| a[i].clone();
                    Rc::new(match form {
                        SPECIAL_EQ => Term::Eq { ty: c(0), lhs: c(1), rhs: c(2), span: s },
                        SPECIAL_REFL => Term::Refl { ty: c(0), val: c(1), span: s },
                        _ => Term::EqElim { ty: c(0), lhs: c(1), rhs: c(2), motive: c(3), proof: c(4), base: c(5), span: s },
                    })
                };
                self.apply(head, rest, None)
            }
            Head::Global(GlobalKind::Fn { params: 0 } | GlobalKind::Proc { params: 0 }) => {
                let head = if g0.args.is_empty() {
                    global(path, g0.span)
                } else {
                    let n = g0.args.len();
                    self.error(
                        codes::ZERO_PARAM_CALL,
                        g0.span,
                        format!("`{path}` has no parameters: expected `{path}()`, found {n} argument{}", if n == 1 { "" } else { "s" }),
                    );
                    self.args(&g0.args);
                    hole(g0.span)
                };
                self.apply(head, rest, None)
            }
            Head::Global(GlobalKind::Const) if g0.args.is_empty() => {
                self.error(codes::EMPTY_ARGS, g0.span, format!("`{path}` is not a function: expected `{path}`, found `{path}()`"));
                self.apply(global(path, span), rest, None)
            }
            Head::Global(GlobalKind::Proc { params }) => {
                let a = self.args(&g0.args);
                let head = if a.len() != params as usize {
                    // Neither says anything of the parameters that are not written.
                    let marks = g0.args.iter().filter(|a| interfaces::is_mark(a)).count();
                    let hidden = self.globals.bounds(path, self.vis).map_or(0, |b| b.len());
                    self.error(
                        codes::PROC_ARITY,
                        g0.span,
                        format!(
                            "proc `{path}` must be called with all its arguments: expected exactly {}, \
                             found {}",
                            params as usize - hidden,
                            a.len() - marks
                        ),
                    );
                    hole(g0.span)
                } else {
                    a.into_iter().fold(global(path, span), |f, x| app(f, x, g0.span))
                };
                self.apply(head, rest, None)
            }
            Head::Global(GlobalKind::Ctor { params, fields })
                if rest.is_empty() && g0.args.len() == (params + fields) as usize && g0.args.iter().any(is_list) =>
            {
                let mut head = global(path, span);
                for (i, a) in g0.args.iter().enumerate() {
                    // Only the declaration of the field says which of the lists are arrays.
                    if let Some(within) = self.globals.arrays.get(&(path.clone(), i)).copied() {
                        let x = self.with_arrays(a, within);
                        head = app(head, x, g0.span);
                        continue;
                    }
                    for x in self.args(std::slice::from_ref(a)) {
                        head = app(head, x, g0.span);
                    }
                }
                head
            }
            Head::Global(kind) => {
                let hint = matches!(kind, GlobalKind::Ctor { .. }).then_some(path.as_str());
                self.apply(global(path, span), groups, hint)
            }
            head @ (Head::Hidden | Head::Unknown) => {
                if matches!(head, Head::Hidden) {
                    self.hidden_error(path, span);
                } else {
                    self.unknown_error(path, span);
                }
                for g in groups {
                    self.args(&g.args);
                }
                hole(span)
            }
        }
    }

    /// The element or field `e`, where the lists that are in `within` other lists are arrays.
    fn with_arrays(&mut self, e: &Expr, within: usize) -> TermRef {
        match (&e.kind, within.checked_sub(1)) {
            (ExprKind::List(made), None) => array_of(self.expr(made)),
            (ExprKind::List(made), Some(within)) => self.elements_with_arrays(made, within),
            _ => self.expr(e),
        }
    }

    /// The same for each element of a list. `made` is how the parser made it: `vec.table_join(T, a, b, v, w)` of two parts, or
    /// `vec.table_4(T, ..)` and such of its elements.
    fn elements_with_arrays(&mut self, made: &Expr, within: usize) -> TermRef {
        let ExprKind::Call { callee, groups } = &made.kind else { return self.expr(made) };
        let joined = matches!(&callee.kind, ExprKind::Name(f) if f == "vec.table_join");
        let mut head = self.expr(callee);
        for g in groups {
            for (i, a) in g.args.iter().enumerate() {
                let x = match i {
                    3.. if joined => self.elements_with_arrays(a, within),
                    1.. if !joined => self.with_arrays(a, within),
                    _ => self.expr(a),
                };
                head = app(head, x, g.span);
            }
        }
        head
    }

    // ---- expressions ----

    fn expr(&mut self, e: &Expr) -> TermRef {
        let span = e.span;
        match &e.kind {
            ExprKind::Int(value) => Rc::new(Term::Int { value: *value, span }),
            ExprKind::Bool(b) => boolean(*b, span),
            // All but the first are gone here, but for errors.
            ExprKind::Hole | ExprKind::Provide(_) | ExprKind::Short(_) | ExprKind::Try { .. } => hole(span),
            ExprKind::Str(bytes) => Rc::new(Term::Str { bytes: bytes.clone(), span }),
            ExprKind::Own => Rc::new(Term::Own { span }),
            ExprKind::Float(bits) => Rc::new(Term::Float { bits: *bits, span }),
            ExprKind::Auto => Rc::new(Term::Auto { span }),
            ExprKind::LeftOut => Rc::new(Term::LeftOut { span }),
            ExprKind::Global(name) => global(name, span),
            ExprKind::List(e) => self.expr(e),
            ExprKind::Condition(e) | ExprKind::Holds(e) => {
                Rc::new(Term::Eq { ty: global(BOOL, span), lhs: self.expr(e), rhs: boolean(true, span), span })
            }
            ExprKind::At { base, index } => {
                let args = [self.expr(base), self.expr(index)];
                Rc::new(Term::ByType { form: Form::At, args, span })
            }
            ExprKind::Text(parts) => {
                let floats = self.globals.library_kind(FLOAT_PUSH, self.vis).is_some();
                let mut acc: Option<TermRef> = None;
                for p in parts {
                    let x = self.expr(p);
                    let form = if matches!(&p.kind, ExprKind::Name(n) if hoist::is_fresh(n)) {
                        Form::Take { floats }
                    } else {
                        Form::Show { floats }
                    };
                    acc = Some(match acc {
                        Some(text) => Rc::new(Term::ByType { form, args: [text, x], span: Span::new(span.file, span.start, p.span.end) }),
                        None => x,
                    });
                }
                acc.unwrap_or_else(|| hole(span))
            }
            ExprKind::Loop { vars, ret, ends, body } => self.loop_expr(vars, ret, ends, body, span),
            ExprKind::Continue { args, .. } => {
                let args = self.args(args);
                match self.loops.last() {
                    Some(Some(n)) if *n != args.len() && *n != ANY => {
                        let n = *n;
                        self.error(
                            codes::CONTINUE_ARITY,
                            span,
                            format!(
                                "wrong number of arguments to `continue`: expected {n}, one per \
                                 variable of the innermost loop, found {}",
                                args.len()
                            ),
                        );
                    }
                    Some(Some(_)) => {}
                    _ => self.outside_loop("continue", span),
                }
                Rc::new(Term::Continue { args, span })
            }
            ExprKind::Break { value } => {
                let value = self.expr(value);
                if !matches!(self.loops.last(), Some(Some(_))) {
                    self.outside_loop("break", span);
                }
                Rc::new(Term::Break { value, span })
            }
            ExprKind::Type(level) => Rc::new(Term::Type { level: *level, span }),
            ExprKind::Name(path) => self.name_ref(path, span),
            ExprKind::Call { callee, groups } => self.call(callee, groups),
            ExprKind::Field { scrut, field } => {
                let scrut = self.expr(scrut);
                if field.name == "_" {
                    self.underscore_error(field.span);
                    return hole(span);
                }
                Rc::new(Term::Field { scrut, field: name(&field.name), span })
            }
            ExprKind::Binary { ops, operands } => {
                let mut acc = self.expr(&operands[0]);
                for (i, (op, op_span)) in ops.iter().enumerate() {
                    let rhs = self.expr(&operands[i + 1]);
                    let s = operands[0].span.to(operands[i + 1].span);
                    // By the type of what is compared, unless one of them can only be a number.
                    if matches!(op, BinOp::Eq | BinOp::Ne) && !operands.iter().any(short::is_number) {
                        acc = Rc::new(Term::ByType { form: Form::Equal, args: [acc, rhs], span: s });
                        if *op == BinOp::Ne {
                            acc = not(acc, s);
                        }
                        continue;
                    }
                    if let Some(form) = self.arithmetic(*op) {
                        acc = Rc::new(Term::ByType { form, args: [acc, rhs], span: s });
                        continue;
                    }
                    let (f, a, b) = match op {
                        BinOp::Add | BinOp::AddWraps => (I64_ADD, acc, rhs),
                        BinOp::Sub | BinOp::SubWraps => (I64_SUB, acc, rhs),
                        BinOp::Mul | BinOp::MulWraps => (I64_MUL, acc, rhs),
                        BinOp::Eq => (I64_EQ, acc, rhs),
                        BinOp::Lt => (I64_LT, acc, rhs),
                        BinOp::Le => (I64_LE, acc, rhs),
                        BinOp::Gt => (I64_LT, rhs, acc),
                        BinOp::Ge => (I64_LE, rhs, acc),
                        BinOp::AddF => (F64_ADD, acc, rhs),
                        BinOp::SubF => (F64_SUB, acc, rhs),
                        BinOp::MulF => (F64_MUL, acc, rhs),
                        BinOp::DivF => (F64_DIV, acc, rhs),
                        BinOp::EqF => (F64_EQ, acc, rhs),
                        BinOp::LtF => (F64_LT, acc, rhs),
                        BinOp::LeF => (F64_LE, acc, rhs),
                        BinOp::GtF => (F64_LT, rhs, acc),
                        BinOp::GeF => (F64_LE, rhs, acc),
                        BinOp::Ne => (I64_EQ, acc, rhs),
                        BinOp::NeF => (F64_EQ, acc, rhs),
                    };
                    acc = app(app(global(f, *op_span), a, s), b, s);
                    if matches!(op, BinOp::Ne | BinOp::NeF) {
                        acc = not(acc, s);
                    }
                }
                acc
            }
            ExprKind::Neg { op_span, operand } => {
                let x = self.expr(operand);
                let zero = Rc::new(Term::Int { value: 0, span: *op_span });
                if let Some(form) = self.arithmetic(BinOp::Sub) {
                    return Rc::new(Term::ByType { form, args: [zero, x], span });
                }
                app(app(global(I64_SUB, *op_span), zero, span), x, span)
            }
            ExprKind::Not { operand, .. } => {
                let x = self.expr(operand);
                not(x, span)
            }
            ExprKind::Rename { names, body } => {
                let mark = self.aliases.len();
                // What has the name beside it may itself be another name. None of these is in scope of the others.
                let new: Vec<_> =
                    names.iter().filter_map(|(id, of)| self.position(of).map(|at| (id.name.clone(), at, self.locals.len()))).collect();
                self.aliases.extend(new);
                // A `continue` that `rounds` left as it is stands in a wrong place, whatever is in it.
                let round = names.iter().any(|(id, _)| rounds::is_round(&id.name));
                let vars = if round { self.loops.last_mut().map(|l| l.replace(ANY)) } else { None };
                let body = self.expr(body);
                if let (Some(vars), Some(l)) = (vars, self.loops.last_mut()) {
                    *l = vars;
                }
                self.aliases.truncate(mark);
                body
            }
            ExprKind::Logic { and, operands, .. } => {
                // Each operand is in the branches where the ones before it did not decide,
                // and in scope of the proofs of that.
                let mark = self.locals.len();
                let mut parts = Vec::with_capacity(operands.len());
                for o in operands {
                    parts.push((self.expr(o), o.span));
                    self.locals.push(UNNAMED.to_string());
                }
                self.locals.truncate(mark);
                let (mut acc, end) = parts.pop().unwrap_or_else(|| (hole(span), span));
                for (x, at) in parts.into_iter().rev() {
                    let s = at.to(end);
                    let decided = (boolean(!and, at), at);
                    let (then_, else_) = if *and { ((acc, s), decided) } else { (decided, (acc, s)) };
                    acc = cond(x, Some(OPERAND), then_, else_, s);
                }
                acc
            }
            ExprKind::Pi { binder, dom, cod } => {
                let dom = self.expr(dom);
                let (m, n) = match binder {
                    Some((m, id)) => (*m, id.name.as_str()),
                    None => (Mult::Many, "_"),
                };
                self.locals.push(n.to_string());
                let cod = self.expr(cod);
                self.locals.pop();
                Rc::new(Term::Pi { mult: m, name: binder_name(n), dom, cod, span })
            }
            ExprKind::Lam { params, body, .. } => {
                self.loops.push(None);
                let mark = self.locals.len();
                let doms: Vec<TermRef> = params
                    .iter()
                    .map(|p| {
                        let ty = self.expr(&p.ty);
                        self.locals.push(p.name.name.clone());
                        ty
                    })
                    .collect();
                let mut body = self.expr(body);
                self.locals.truncate(mark);
                self.loops.pop();
                for (i, (p, dom)) in params.iter().zip(doms).enumerate().rev() {
                    let s = if i == 0 { span } else { Span::new(span.file, p.span.start, span.end) };
                    body = Rc::new(Term::Lam { mult: p.mult, name: binder_name(&p.name.name), dom, body, span: s });
                }
                body
            }
            ExprKind::Block(b) => {
                let mark = self.locals.len();
                let mut parts = Vec::new();
                for s in &b.stmts {
                    match s {
                        Stmt::Let { ghost, name: id, ty, val, span: s } => {
                            let ty = ty.as_ref().map(|t| self.expr(t));
                            let val = self.expr(val);
                            parts.push((mult(*ghost), id.name.as_str(), ty, val, *s, Run::Here));
                            self.locals.push(id.name.clone());
                        }
                        Stmt::Expr { expr, span: s } => {
                            let val = self.expr(expr);
                            parts.push((Mult::Many, "_", None, val, *s, Run::Here));
                            self.locals.push("_".to_string());
                        }
                        Stmt::Par { branches, .. } => {
                            for (i, b) in branches.iter().enumerate() {
                                let ty = b.ty.as_ref().map(|t| self.expr(t));
                                let val = self.expr(&b.val);
                                let run = if i + 1 < branches.len() { Run::WithNext } else { Run::Here };
                                parts.push((Mult::Many, b.name.name.as_str(), ty, val, b.span, run));
                                self.locals.push(b.name.name.clone());
                            }
                        }
                        Stmt::Spawn { call, span: s } => {
                            let val = self.expr(call);
                            parts.push((Mult::Many, "_", Some(global(UNIT, call.span)), val, *s, Run::Spawn));
                            self.locals.push("_".to_string());
                        }
                    }
                }
                let mut body = self.expr(&b.tail);
                self.locals.truncate(mark);
                for (m, n, ty, val, s, run) in parts.into_iter().rev() {
                    let s = Span::new(span.file, s.start, span.end);
                    body = Rc::new(Term::Let { mult: m, name: binder_name(n), ty, val, body, span: s, run });
                }
                body
            }
            ExprKind::Match(m) => {
                let scrut = self.expr(&m.scrut);
                let motive = m.returns.as_ref().map(|r| {
                    let n = m.as_name.as_ref().map_or("_", |id| id.name.as_str());
                    self.locals.push(n.to_string());
                    let body = self.expr(r);
                    self.locals.pop();
                    Motive { name: name(n), body }
                });
                // Arms for `true` and `false` have the proof as the branches of `if` do. So has a
                // match on a variable, a call or `v[i]`, for `auto`, unless it is `match x { c(a, b) => a }`: that is
                // the field `a` of `x`, a place, and proves nothing.
                let on_bool = m.arms.iter().any(|a| matches!(a.ctor.name.as_str(), "true" | "false"));
                // So does the name that a `for` gives to an element.
                let place = matches!(m.arms.as_slice(), [a] if is_name(&a.body) || a.ctor.name == EACH);
                let on_value = matches!(&*scrut, Term::Var { .. } | Term::App { .. } | Term::ByType { form: Form::At, .. })
                    && !place
                    && !m.arms.is_empty();
                let proof = m.with_name.as_ref().map(|h| h.name.as_str()).or((on_bool || on_value).then_some(UNNAMED));
                let arms = m.arms.iter().map(|arm| self.arm(arm, m.with_name.as_ref(), proof)).collect();
                Rc::new(Term::Match { scrut, scrut_ty: None, eq_name: proof.map(name), motive, arms, borrow: m.lent, span })
            }
            ExprKind::If { cond: test, with_name, then_, else_ } => {
                let scrut = self.expr(test);
                let h = with_name.as_ref().map_or(UNNAMED, |h| h.name.as_str());
                self.locals.push(h.to_string());
                let (yes, no) = (self.expr(then_), self.expr(else_));
                self.locals.pop();
                cond(scrut, Some(h), (yes, then_.span), (no, else_.span), span)
            }
        }
    }

    fn outside_loop(&mut self, form: &str, span: Span) {
        let found = if self.loops.is_empty() { "outside any loop" } else { "inside a lambda, which a loop cannot be left through" };
        self.error(codes::OUTSIDE_LOOP, span, format!("`{form}` outside a loop: expected it in the body of a `loop`, found it {found}"));
    }

    /// `loop (vars) -> ret { body }`: each initial value and `ret` are in the scope outside
    /// the loop, each variable's type in scope of the earlier variables, and the body in
    /// scope of all of them.
    fn loop_expr(&mut self, vars: &[ast::LoopVar], ret: &Expr, ends: &ast::Rounds, body: &Expr, span: Span) -> TermRef {
        let inits: Vec<TermRef> = vars.iter().map(|v| self.expr(&v.init)).collect();
        let ret = self.expr(ret);
        let mark = self.locals.len();
        let mut core_vars = Vec::with_capacity(vars.len());
        for (v, init) in vars.iter().zip(inits) {
            let ty = self.expr(&v.ty);
            self.locals.push(v.name.name.clone());
            core_vars.push(LoopVar { mult: v.mult, name: name(&v.name.name), ty, init, span: v.span });
        }
        let ends = match ends {
            ast::Rounds::Unsaid => Rounds::Unsaid,
            ast::Rounds::By(m) => Rounds::By(self.expr(m)),
            ast::Rounds::Forever => Rounds::Forever,
        };
        self.loops.push(Some(vars.len()));
        let body = self.expr(body);
        self.loops.pop();
        self.locals.truncate(mark);
        Rc::new(Term::Loop { vars: core_vars, ret, ends, body, span })
    }

    /// An arm in scope of the proof `proof`, which the program named `with_name`.
    fn arm(&mut self, arm: &SArm, with_name: Option<&ast::Ident>, proof: Option<&str>) -> Arm {
        let mut seen = HashSet::new();
        for b in arm.binders.iter().chain(with_name) {
            if b.name != "_" && !seen.insert(b.name.as_str()) {
                self.error(
                    codes::DUPLICATE_BINDER,
                    b.span,
                    format!("duplicate binder in match arm: expected distinct names, found `{}` twice", b.name),
                );
            }
        }
        let mark = self.locals.len();
        self.locals.extend(arm.binders.iter().map(|b| b.name.clone()));
        self.locals.extend(proof.map(str::to_string));
        let body = self.expr(&arm.body);
        self.locals.truncate(mark);
        Arm {
            ctor: name(&arm.ctor.name),
            binders: arm.binders.iter().map(|b| binder_name(&b.name)).collect(),
            mults: Vec::new(),
            body,
            span: arm.span,
        }
    }
}

/// Whether `name` is the constructor `word` of a type: `Shape.dot` for `dot`. Types begin with a capital letter.
pub(crate) fn is_constructor(name: &str, word: &str) -> bool {
    let owner = name.rsplit_once('.').filter(|(_, last)| *last == word).map(|(owner, _)| owner.rsplit('.').next().unwrap_or(owner));
    owner.is_some_and(|o| o.starts_with(|c: char| c.is_ascii_uppercase()))
}
