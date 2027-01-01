//! What a diagnostic about a call says of the function: its parameters as declared. A call
//! with an argument too few or too many otherwise shows as a type that does not fit, far from
//! what has to change.

use vow_core::builtins::UNIT_UNIT;
use vow_core::{Decl, Diag, Mult, Name, Param, Span, Term};

use crate::check::{Checker, Ctx, R};
use crate::codes::*;
use crate::operators::{operator, written_as};
use crate::pretty::{mult_prefix, render as pretty, render_in};
use crate::term_util::spine;
use crate::value::{vbad, vvar, Head, Val, V};

/// The longest signature that a note shows in full.
const SHOWN: usize = 400;

pub(crate) struct Signature {
    name: String,
    /// Each parameter as it is declared, such as `ref a: Array(T, n)`.
    params: Vec<String>,
    ret: Option<String>,
}

impl Signature {
    fn text(&self) -> String {
        let params = self.params.join(", ");
        let ret = self.ret.as_ref().map_or_else(String::new, |r| format!(" -> {r}"));
        let all = format!("{}({params}){ret}", self.name);
        if all.len() <= SHOWN {
            all
        } else {
            self.name.clone()
        }
    }
}

/// Whether `t` is the value of a block without a final expression or of an `else` that is left
/// out: the parser puts it at an empty place.
pub(crate) fn is_no_value(t: &Term) -> bool {
    matches!(t, Term::Global { name, span } if &**name == UNIT_UNIT && span.start == span.end && *span != Span::NONE)
}

/// What to write instead of an operator on `i64` when the operand with the number `operand` has the type `actual`. `first` is
/// the first one, with what to call this one.
fn operand_hint(head: &Term, actual: &str, operand: usize, first: Option<(&Term, &str)>) -> Option<String> {
    let Term::Global { name, .. } = head else { return None };
    let hint = match actual {
        _ if !name.starts_with("i64.") => return None,
        "Bool" if &**name == "i64.eq" => Some("hint: `==` compares two values of one type; a truth value is its own test, `a` or `!a`"),
        "Str" => Some("hint: operators are for numbers; `Str.concat(a, b)` joins two strings, `==` compares them, and `std.push_i64(s, n)` appends a number"),
        "f64" => Some("hint: the operators on `f64` end with a dot, such as `+.` and `<.`; `f64.from_i64(n)` converts a number"),
        "f32" => Some("hint: the operators on `f32` end with a dot, such as `+.` and `<.`; `f32.of(x)` makes one of an `f64`"),
        // A type of the program, such as `Colour`.
        _ if &**name == "i64.eq" && actual.starts_with(|c: char| c.is_ascii_uppercase()) && !actual.contains(' ') => {
            Some("hint: `==` compares two values of one type; `match` looks at one")
        }
        _ => None,
    };
    if let (None, Some(i)) = (hint, operator(name)) {
        // `1 + x`: the first operand says for which type the operator is.
        if operand > 0 && matches!(actual, "i128" | "u64") {
            let sign = written_as(name);
            return Some(match first {
                Some((Term::Int { value: 0, .. }, x)) if sign == "-" => {
                    format!("hint: for `{actual}` there is no `-{x}`; write `{actual}.of(0) - {x}`")
                }
                Some((Term::Int { value, .. }, x)) if sign == "-" => {
                    format!("hint: the first operand says for which type `-` is, and a number alone is an `i64`; write `{actual}.of({value}) - {x}`")
                }
                Some((Term::Int { value, .. }, x)) => {
                    format!(
                        "hint: the first operand says for which type `{sign}` is, and a number alone is an `i64`; write `{x} {sign} {value}`"
                    )
                }
                _ => format!("hint: the first operand is an `i64`, so this one has to be one, too; `{actual}.of(n)` makes one of it"),
            });
        }
        // `3 < x` and `-x`: no instance helps.
        if operand > 0 {
            return Some(format!(
                "hint: the first operand is a number, so this one has to be a number, too; with an instance of `{i}` the operator stands between two values of `{actual}`"
            ));
        }
        return Some(format!(
            "hint: this operator is for numbers and for types with an instance of `{i}`: `instance {i}({actual}) {{ .. }}` beside the type, or `where {actual}: {i}` if it is a type parameter"
        ));
    }
    hint.map(str::to_string)
}

/// Whether `head` is one of the functions that a list `[a, b]` is made of, whose calls nobody has written.
pub(crate) fn is_of_a_list(head: &Term) -> bool {
    matches!(head, Term::Global { name, .. } if name.starts_with("vec.table_"))
}

impl Checker<'_> {
    /// How the function `head` is declared: a function, a constructor or a type. `None` for
    /// what has no declaration with parameters, and for the operators.
    fn signature(&self, head: &Term) -> Option<Signature> {
        let Term::Global { name, .. } = head else { return None };
        let (params, ret): (Vec<&Param>, _) = match self.ev.g.get(name)?.decl.as_deref()? {
            Decl::Fn(f) => (f.params.iter().collect(), Some(&f.ret)),
            Decl::Extern(e) => (e.params.iter().collect(), Some(&e.ret)),
            Decl::TypeConst(t) => (t.params.iter().collect(), None),
            Decl::Data(d) if d.name == *name => (d.params.iter().collect(), None),
            Decl::Data(d) => {
                let c = d.ctors.iter().find(|c| name.strip_prefix(&*d.name).is_some_and(|n| n[1..] == *c.name))?;
                (d.params.iter().chain(&c.fields).collect(), None)
            }
            // The environment holds each member of a group as a function of its own.
            Decl::Axiom(_) | Decl::Rec(_) => return None,
        };
        let operator = params.len() <= 2 && (name.starts_with("i64.") || name.starts_with("f64."));
        if params.is_empty() || operator {
            return None;
        }
        let lends = match self.ev.g.get(name)?.decl.as_deref()? {
            Decl::Fn(f) => f.lends.as_ref(),
            Decl::Extern(e) => e.lends.as_ref(),
            _ => None,
        };
        let refs = params.iter().filter(|p| p.mult == Mult::Ref).count();
        let mut scope: Vec<String> = Vec::new();
        let params = params.into_iter().map(|p| {
            let text = format!("{}{}: {}", mult_prefix(p.mult), p.name, render_in(&p.ty, &mut scope));
            scope.push(p.name.to_string());
            text
        });
        let params = params.collect();
        let lent = match lends {
            Some(of) if of.len() == refs => "ref ".to_string(),
            Some(of) => {
                let names: Vec<&str> = of.iter().filter_map(|i| scope.get(*i as usize)).map(|n| &**n).collect();
                format!("ref({}) ", names.join(", "))
            }
            _ => String::new(),
        };
        Some(Signature { name: name.to_string(), params, ret: ret.map(|r| format!("{lent}{}", render_in(r, &mut scope))) })
    }

    /// The parameters of `head` as they are declared, and all of its declaration.
    pub(crate) fn declared(&self, head: &Term) -> Option<(Vec<String>, String)> {
        let s = self.signature(head)?;
        let text = s.text();
        Some((s.params, text))
    }

    /// The name of the function `head` and the names of its parameters.
    pub(crate) fn parameter_names(&self, head: &Term) -> Option<(Name, Vec<Name>)> {
        let Term::Global { name, .. } = head else { return None };
        let (mut names, mut ty) = (Vec::new(), self.ev.g.get(name)?.ty.clone());
        while let Val::Pi(_, n, _, c) = &*ty.clone() {
            names.push(n.clone());
            ty = self.ev.inst(c, vbad());
        }
        Some((name.clone(), names))
    }

    /// The type of parameter `i` of `head`, as it is declared.
    pub(crate) fn condition(&self, head: &Term, i: usize) -> Option<String> {
        self.signature(head)?.params.get(i)?.split_once(": ").map(|(_, ty)| ty.to_string())
    }

    /// Adds to the last diagnostic, a type that does not fit at `at`, which parameter of
    /// `head` the argument number `i` of `n` is for.
    pub(crate) fn note_parameter(&mut self, head: &Term, (i, n): (usize, usize), at: Span, first: Option<(&Term, &str)>) {
        if !self.diags.last().is_some_and(|d| d.code == E_MISMATCH && d.span == at) {
            return;
        }
        if is_of_a_list(head) {
            return;
        }
        let note = match self.signature(head) {
            Some(s) => {
                let Some(p) = s.params.get(i) else { return };
                let note = format!("argument {} is for the parameter `{p}` of `{}`", i + 1, s.text());
                let of = s.params.len();
                if n < of && [": Type", ": Own"].iter().any(|t| p.ends_with(t)) {
                    self.note_last(note);
                    format!("hint: the call gives {n} of {of} arguments: give all of them, or leave out all of those at the start that the others say")
                } else {
                    note
                }
            }
            None => {
                let actual = self.diags.last().and_then(|d| d.notes.iter().find_map(|n| n.strip_prefix("actual: ")));
                let Some(hint) = actual.and_then(|a| operand_hint(head, a, i, first)) else { return };
                hint.to_string()
            }
        };
        self.note_last(note);
    }

    /// The same for an argument of a call that leaves out its first `left` of `n`: when those exist at
    /// run time, the others may have been meant for them, in a function that waits for the rest.
    pub(crate) fn note_waiting(&mut self, head: &Term, (i, n, left): (usize, usize, usize), at: Span) {
        self.note_parameter(head, (i, n), at, None);
        let Some(s) = self.signature(head).filter(|s| s.params.first().is_some_and(|p| !p.starts_with("ghost "))) else { return };
        let Some((name, names)) = self.parameter_names(head) else { return };
        let names: Vec<&str> = names.iter().map(|n| &**n).collect();
        let waits = names.get(n - left..).unwrap_or_default();
        if s.params.len() == n && !waits.contains(&"_") && self.diags.last().is_some_and(|d| d.code == E_MISMATCH && d.span == at) {
            let (out, waits, all) = (names[..left].join("`, `"), waits.join(", "), names.join(", "));
            self.note_last(format!("hint: this call leaves out `{out}`, which the others say; a function that waits for the rest is `fn({waits}) => {name}({all})`"));
        }
    }

    /// Adds to the last diagnostic, a function where a value of another type is expected,
    /// which arguments `t` lacks.
    pub(crate) fn note_missing(&mut self, t: &Term) {
        let (head, args) = spine(t);
        let Some(s) = self.signature(head) else { return };
        let Some(next) = s.params.get(args.len()) else { return };
        let given = match args.len() {
            0 => "no arguments".to_string(),
            1 => "1 argument".to_string(),
            n => format!("{n} arguments"),
        };
        // `option.Option.none`: only types are missing, and those a call leaves out.
        if args.is_empty()
            && s.params.iter().all(|p| p.starts_with("ghost ") || s.ret.is_none() && [": Type", ": Own"].iter().any(|t| p.ends_with(t)))
        {
            self.note_last(format!("hint: write `{}()`; the type follows from the one that is expected", s.name));
            return;
        }
        let note = format!("this is a function: it has {given} and needs {}, next `{next}`, of `{}`", s.params.len(), s.text());
        self.note_last(note);
    }

    /// The error for the argument at `at`, one of the `given` that `head` is applied to, which
    /// is more than it takes.
    pub(crate) fn too_many(&self, head: &Term, given: usize, at: Span) -> Option<Diag> {
        if let Some(d) = self.type_as_function(head, given, at) {
            return Some(d);
        }
        let s = self.signature(head).filter(|s| s.params.len() < given)?;
        let message = format!("too many arguments for `{}`: expected {}, found {given}", s.name, s.params.len());
        Some(Diag::new(E_NOT_FUNCTION, at, message).note(format!("it is declared `{}`", s.text())))
    }

    /// Reports `arg`, a function of the type `ty`, where one of the type `dom` with more parameters is wanted. The lambda that calls
    /// it would have too many arguments, which nobody wrote.
    pub(crate) fn enough_parameters(&mut self, ctx: &Ctx, arg: &Term, ty: &V, dom: &V) -> R<()> {
        let parameters = |of: &V| {
            let (mut mults, mut depth, mut t) = (Vec::new(), ctx.depth(), of.clone());
            while let Val::Pi(m, name, _, c) = &*t {
                mults.push((*m, name.clone()));
                let next = self.ev.inst(c, vvar(depth));
                depth += 1;
                t = next;
            }
            // What a variable stands for can be a function, too.
            let done = !matches!(&*t, Val::Neu(h, _) if !matches!(h, Head::Global(_)));
            (mults, done)
        };
        let ((has, done), (wants, _)) = (parameters(ty), parameters(dom));
        if has.len() >= wants.len() || !done {
            return Ok(());
        }
        let name = pretty(arg, &ctx.names);
        let s = if has.len() == 1 { "" } else { "s" };
        let message = format!("`{name}` takes {} parameter{s}, and a function of {} is wanted here", has.len(), wants.len());
        let mut d = Diag::new(E_NOT_FUNCTION, arg.span(), message).note(format!("expected: {}", self.show(ctx, dom)));
        if let Some(s) = self.signature(arg) {
            d = d.note(format!("it is declared `{}`", s.text()));
        }
        let values: Vec<&str> = wants.iter().filter(|(m, _)| *m != Mult::Ghost).map(|(_, n)| &**n).collect();
        let named = values.iter().enumerate().all(|(i, n)| *n != "_" && !values[..i].contains(n));
        if named && values.len() == has.iter().filter(|(m, _)| *m != Mult::Ghost).count() {
            let binder = |(m, n): &(Mult, Name)| if *m == Mult::Ghost { "ghost _".to_string() } else { format!("{}{n}", mult_prefix(*m)) };
            let binders: Vec<String> = wants.iter().map(binder).collect();
            let word = if self.is_proc_type(ctx.depth(), ty) || self.mentions_proc(arg) { "proc" } else { "fn" };
            d = d.note(format!("hint: write `{word}({}) => {name}({})`", binders.join(", "), values.join(", ")));
        }
        self.diags.push(d);
        Err(())
    }

    /// The error for a type that is used like one of its constructors.
    fn type_as_function(&self, head: &Term, given: usize, at: Span) -> Option<Diag> {
        let Term::Global { name, .. } = head else { return None };
        let decl = self.ev.g.get(name)?.decl.clone()?;
        let Decl::Data(d) = &*decl else { return None };
        if d.name != *name || given <= d.params.len() {
            return None;
        }
        let ctors = d.ctors.iter().map(|c| {
            let ctor = Term::Global { name: format!("{name}.{}", c.name).into(), span: at };
            self.signature(&ctor).map_or_else(|| format!("`{name}.{}`", c.name), |s| format!("`{}`", s.text()))
        });
        let ctors: Vec<String> = ctors.take(4).collect();
        let message = format!("`{name}` is a type, not a function: expected {} arguments, found {given}", d.params.len());
        Some(Diag::new(E_NOT_FUNCTION, at, message).note(format!("hint: a constructor makes a value of it: {}", ctors.join(", "))))
    }

    pub(crate) fn note_last(&mut self, note: String) {
        if let Some(d) = self.diags.last_mut() {
            d.notes.push(note);
        }
    }
}
