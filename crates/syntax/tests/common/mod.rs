//! Test-only printer: renders core terms and declarations as text with explicit de Bruijn
//! indices. A variable prints as `name@idx`, where `name` is looked up from the binder the
//! index points at, so a wrong index shows up as a wrong or `?` name.
//!
//! Format:
//! - `x@0`, globals by name, `Type(n)`, integers, `?`
//! - `(f a b)` for `App(App(f, a), b)`
//! - `(pi x: A. B)`, `(lam x: A. b)`, `(let x: T = v. b)`, with `ghost` after the keyword
//! - `(Eq A a b)`, `(refl A a)`, `(Eq.elim A a b P h d)`
//! - `(match s with h returns z. T | c(x, y) => b | d => e)`
//! - `Own`, `auto`, string literals as Rust debug strings of their bytes (`"a\n"`)
//! - `(loop (x: A = a, ghost y: B = b) -> R. body)`, `(continue a b)`, `(break v)`
//! - binders and parameters carry `ghost `, `ref ` or `linear ` before their name
#![allow(dead_code)]

use std::collections::HashSet;
use vow_core::{Decl, Diag, Form, Link, Mult, Param, Sort, Term};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// The standard library's builtin declarations.
pub const STD: &str = include_str!("../../../../std/builtins.vow");
pub const VEC: &str = include_str!("../../../../std/vec.vow");

fn g(m: Mult) -> &'static str {
    match m {
        Mult::Ghost => "ghost ",
        Mult::Many => "",
        Mult::Linear => "linear ",
        Mult::Ref => "ref ",
    }
}

fn sort(s: Sort) -> String {
    match s {
        Sort::Type(n) => format!("Type({n})"),
        Sort::Own => "Own".to_string(),
    }
}

pub fn term(t: &Term, names: &mut Vec<String>) -> String {
    match t {
        Term::Var { idx, .. } => {
            let i = *idx as usize;
            let n = if i < names.len() {
                names[names.len() - 1 - i].clone()
            } else {
                "?".to_string()
            };
            format!("{n}@{idx}")
        }
        Term::Global { name, .. } => name.to_string(),
        Term::Type { level, .. } => format!("Type({level})"),
        Term::Pi {
            mult,
            name,
            dom,
            cod,
            ..
        } => {
            let d = term(dom, names);
            names.push(name.to_string());
            let c = term(cod, names);
            names.pop();
            format!("(pi {}{name}: {d}. {c})", g(*mult))
        }
        Term::Lam {
            mult,
            name,
            dom,
            body,
            ..
        } => {
            let d = term(dom, names);
            names.push(name.to_string());
            let b = term(body, names);
            names.pop();
            format!("(lam {}{name}: {d}. {b})", g(*mult))
        }
        Term::App { .. } => {
            let mut args = Vec::new();
            let mut head = t;
            while let Term::App { fun, arg, .. } = head {
                args.push(arg);
                head = fun;
            }
            let mut s = format!("({}", term(head, names));
            for a in args.iter().rev() {
                s.push(' ');
                s.push_str(&term(a, names));
            }
            s.push(')');
            s
        }
        Term::Let {
            mult,
            name,
            ty,
            val,
            body,
            ..
        } => {
            let ty = ty
                .as_ref()
                .map(|t| format!(": {}", term(t, names)))
                .unwrap_or_default();
            let v = term(val, names);
            names.push(name.to_string());
            let b = term(body, names);
            names.pop();
            format!("(let {}{name}{ty} = {v}. {b})", g(*mult))
        }
        Term::Int { value, .. } => value.to_string(),
        Term::Eq { ty, lhs, rhs, .. } => {
            format!(
                "(Eq {} {} {})",
                term(ty, names),
                term(lhs, names),
                term(rhs, names)
            )
        }
        Term::Refl { ty, val, .. } => format!("(refl {} {})", term(ty, names), term(val, names)),
        Term::EqElim {
            ty,
            lhs,
            rhs,
            motive,
            proof,
            base,
            ..
        } => format!(
            "(Eq.elim {} {} {} {} {} {})",
            term(ty, names),
            term(lhs, names),
            term(rhs, names),
            term(motive, names),
            term(proof, names),
            term(base, names)
        ),
        Term::Match {
            scrut,
            eq_name,
            motive,
            arms,
            ..
        } => {
            let mut s = format!("(match {}", term(scrut, names));
            if let Some(h) = eq_name {
                s.push_str(&format!(" with {h}"));
            }
            if let Some(m) = motive {
                names.push(m.name.to_string());
                s.push_str(&format!(" returns {}. {}", m.name, term(&m.body, names)));
                names.pop();
            }
            for arm in arms {
                let mark = names.len();
                names.extend(arm.binders.iter().map(|b| b.to_string()));
                names.extend(eq_name.iter().map(|h| h.to_string()));
                let pat = if arm.binders.is_empty() {
                    arm.ctor.to_string()
                } else {
                    let bs: Vec<String> = arm.binders.iter().map(|b| b.to_string()).collect();
                    format!("{}({})", arm.ctor, bs.join(", "))
                };
                s.push_str(&format!(" | {pat} => {}", term(&arm.body, names)));
                names.truncate(mark);
            }
            s.push(')');
            s
        }
        Term::Field { scrut, field, .. } => format!("(. {} {field})", term(scrut, names)),
        Term::Hole { .. } => "?".to_string(),
        Term::Own { .. } => "Own".to_string(),
        Term::Auto { .. } => "auto".to_string(),
        Term::LeftOut { .. } => "_".to_string(),
        Term::ByType { form, args: [a, b], .. } => {
            let form = match form {
                Form::At => "At",
                Form::Show { floats: false } => "Show",
                Form::Show { floats: true } => "ShowAll",
                Form::Take { floats: false } => "Take",
                Form::Take { floats: true } => "TakeAll",
            };
            format!("({form} {} {})", term(a, names), term(b, names))
        }
        Term::Str { bytes, .. } => format!("{:?}", String::from_utf8_lossy(bytes)),
        Term::Float { bits, .. } => format!("{:?}", f64::from_bits(*bits)),
        Term::Loop {
            vars, ret, body, ..
        } => {
            let mark = names.len();
            let inits: Vec<String> = vars.iter().map(|v| term(&v.init, names)).collect();
            let r = term(ret, names);
            let mut parts = Vec::new();
            for (v, init) in vars.iter().zip(inits) {
                let ty = term(&v.ty, names);
                parts.push(format!("{}{}: {ty} = {init}", g(v.mult), v.name));
                names.push(v.name.to_string());
            }
            let b = term(body, names);
            names.truncate(mark);
            format!("(loop ({}) -> {r}. {b})", parts.join(", "))
        }
        Term::Continue { args, .. } => {
            let mut s = "(continue".to_string();
            for a in args {
                s.push(' ');
                s.push_str(&term(a, names));
            }
            s.push(')');
            s
        }
        Term::Break { value, .. } => format!("(break {})", term(value, names)),
    }
}

fn params(ps: &[Param], names: &mut Vec<String>) -> String {
    let parts: Vec<String> = ps
        .iter()
        .map(|p| {
            let s = format!("{}{}: {}", g(p.mult), p.name, term(&p.ty, names));
            names.push(p.name.to_string());
            s
        })
        .collect();
    format!("({})", parts.join(", "))
}

pub fn decl(d: &Decl) -> String {
    let mut names = Vec::new();
    match d {
        Decl::Data(d) => {
            let ps = params(&d.params, &mut names);
            let ctors: Vec<String> = d
                .ctors
                .iter()
                .map(|c| {
                    let mut ns = names.clone();
                    if c.fields.is_empty() {
                        c.name.to_string()
                    } else {
                        format!("{}{}", c.name, params(&c.fields, &mut ns))
                    }
                })
                .collect();
            format!(
                "type {}{ps} : {} {{ {} }}",
                d.name,
                sort(d.sort),
                ctors.join(" | ")
            )
        }
        Decl::Fn(f) => {
            let kw = match f.kind {
                vow_core::FnKind::Total => "fn",
                vow_core::FnKind::Proc => "proc",
            };
            let ps = params(&f.params, &mut names);
            let ret = term(&f.ret, &mut names);
            let dec = f
                .decreases
                .as_ref()
                .map(|m| format!(" decreases {}", term(m, &mut names)))
                .unwrap_or_default();
            // The names that only the front end gave have a mark, which says nothing about the tree.
            let body = term(&f.body, &mut names).replace("%t", "t").replace("%part", "part");
            let export = if f.export { "export " } else { "" };
            format!("{export}{kw} {}{ps} -> {ret}{dec} = {body}", f.name)
        }
        Decl::Rec(r) => {
            let members: Vec<String> = r.members().map(|f| decl(&Decl::Fn(f.clone()))).collect();
            format!("rec {{ {} }}", members.join(" "))
        }
        Decl::Axiom(a) => format!("axiom {} : {}", a.name, term(&a.ty, &mut names)),
        Decl::Extern(e) => {
            let kw = match e.kind {
                vow_core::FnKind::Total => "fn",
                vow_core::FnKind::Proc => "proc",
            };
            let ps = params(&e.params, &mut names);
            let ret = term(&e.ret, &mut names);
            match &e.link {
                Link::Builtin => format!("builtin {kw} {}{ps} -> {ret}", e.name),
                Link::Import { module, name } => {
                    format!("extern {kw} {}{ps} -> {ret} = {module:?} {name:?}", e.name)
                }
            }
        }
        Decl::TypeConst(t) => {
            let ps = params(&t.params, &mut names);
            format!("builtin type {}{ps} : {}", t.name, sort(t.sort))
        }
    }
}

/// Globals with the standard library (`std/builtins.vow`, file 0) loaded.
pub fn std_globals() -> Globals {
    let mut globals = Globals::with_builtins();
    let options = ParseOptions {
        allow_builtin: true,
        visible: None,
    };
    if let Err(diags) = parse_file(&mut globals, 0, STD, &options) {
        panic!("std/builtins.vow failed:\n{}", render(&diags));
    }
    globals
}

/// Parses `src` as file 1 after the standard library, which is visible to it.
pub fn parse_std(src: &str) -> Result<Vec<Decl>, Vec<Diag>> {
    let mut globals = std_globals();
    let visible: HashSet<u32> = [0].into();
    let options = ParseOptions {
        allow_builtin: false,
        visible: Some(&visible),
    };
    parse_file(&mut globals, 1, src, &options)
}

/// Like [`ok`], after the standard library.
pub fn ok_std(src: &str) -> String {
    match parse_std(src) {
        Ok(decls) => decls.iter().map(decl).collect::<Vec<_>>().join("\n"),
        Err(diags) => panic!("unexpected errors for {src:?}:\n{}", render(&diags)),
    }
}

/// Like [`errs`], after the standard library.
pub fn errs_std(src: &str) -> Vec<Diag> {
    match parse_std(src) {
        Ok(decls) => panic!(
            "expected errors for {src:?}, got:\n{}",
            decls.iter().map(decl).collect::<Vec<_>>().join("\n")
        ),
        Err(diags) => diags,
    }
}

/// Parses `src` against the builtins and prints every declaration, one per line.
pub fn ok(src: &str) -> String {
    let mut globals = Globals::with_builtins();
    match parse_file(&mut globals, 0, src, &ParseOptions::default()) {
        Ok(decls) => decls.iter().map(decl).collect::<Vec<_>>().join("\n"),
        Err(diags) => panic!("unexpected errors for {src:?}:\n{}", render(&diags)),
    }
}

/// The printed form of the last declaration of `src`.
pub fn last(src: &str) -> String {
    ok(src).lines().last().unwrap_or_default().to_string()
}

/// The diagnostics for `src`, which must fail.
pub fn errs(src: &str) -> Vec<Diag> {
    let mut globals = Globals::with_builtins();
    match parse_file(&mut globals, 0, src, &ParseOptions::default()) {
        Ok(decls) => panic!(
            "expected errors for {src:?}, got:\n{}",
            decls.iter().map(decl).collect::<Vec<_>>().join("\n")
        ),
        Err(diags) => diags,
    }
}

pub fn codes(src: &str) -> Vec<&'static str> {
    errs(src).iter().map(|d| d.code).collect()
}

pub fn render(diags: &[Diag]) -> String {
    diags
        .iter()
        .map(|d| format!("{} {}..{}: {}", d.code, d.span.start, d.span.end, d.message))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The body of a one-off `proc t(...)` wrapped around `body`, printed.
pub fn proc_body(prelude: &str, params: &str, body: &str) -> String {
    let src = format!("{prelude}\nproc t({params}) -> i64 {{ {body} }}");
    let printed = last(&src);
    let i = printed.find(" = ").expect("printed proc has a body");
    printed[i + 3..].to_string()
}

/// The body of a one-off `fn t(...)` wrapped around `body`, printed.
pub fn fn_body(prelude: &str, params: &str, ret: &str, body: &str) -> String {
    let src = format!("{prelude}\nfn t({params}) -> {ret} {{ {body} }}");
    let printed = last(&src);
    let i = printed.find(" = ").expect("printed fn has a body");
    printed[i + 3..].to_string()
}
