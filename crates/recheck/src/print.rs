//! A core term in a few words, for a difference that [`crate::body`] reports. It is for people only: nothing reads it.

use vow_core::builtins::OVERFLOWING;
use vow_core::shown;
use vow_core::{Mult, Rounds, Run, Term, TermRef};

use crate::env::spine;

/// `t` in the scope `names`, the innermost last, cut after about `most` bytes.
pub fn print(t: &Term, names: &[String], most: usize) -> String {
    let mut p = Printer { names: names.to_vec(), out: String::new(), most };
    p.term(t);
    p.out
}

struct Printer {
    names: Vec<String>,
    out: String,
    most: usize,
}

fn mult(m: Mult) -> &'static str {
    match m {
        Mult::Ghost => "ghost ",
        Mult::Ref => "ref ",
        Mult::Many | Mult::Linear => "",
    }
}

fn sign(name: &str) -> Option<&'static str> {
    let of = OVERFLOWING.iter().find(|o| [o.exact, o.or_stop].contains(&name));
    if let Some(of) = of {
        return Some(match of.wraps {
            "i64.add" => "+",
            "i64.sub" => "-",
            _ => "*",
        });
    }
    Some(match name {
        "i64.add" => "+%",
        "i64.sub" => "-%",
        "i64.mul" => "*%",
        "i64.eq" => "==",
        "i64.lt" => "<",
        "i64.le" => "<=",
        _ => return None,
    })
}

impl Printer {
    /// A long name or text is cut, too.
    fn say(&mut self, s: &str) {
        match s.char_indices().find(|(at, _)| *at > self.most) {
            Some((at, _)) => {
                self.out.push_str(&s[..at]);
                self.out.push_str("..");
            }
            None => self.out.push_str(s),
        }
    }

    fn list(&mut self, items: &[TermRef]) {
        self.say("(");
        for (i, t) in items.iter().enumerate() {
            if i > 0 {
                self.say(", ");
            }
            self.term(t);
        }
        self.say(")");
    }

    fn under(&mut self, names: &[&str], f: impl FnOnce(&mut Self)) {
        self.names.extend(names.iter().map(|n| n.to_string()));
        f(self);
        self.names.truncate(self.names.len() - names.len());
    }

    fn term(&mut self, t: &Term) {
        if self.out.len() > self.most {
            if !self.out.ends_with("..") {
                self.say("..");
            }
            return;
        }
        match t {
            Term::Var { idx, .. } => {
                let name = self.names.len().checked_sub(*idx as usize + 1).map_or("?", |i| &self.names[i]);
                let name = match name {
                    "_" => "_".to_string(),
                    n => shown::name(n).to_string(),
                };
                self.say(&name);
            }
            Term::Global { name, .. } => self.say(match &**name {
                "Bool.true" => "true",
                "Bool.false" => "false",
                n => n,
            }),
            Term::Type { level: 0, .. } => self.say("Type"),
            Term::Type { level, .. } => self.say(&format!("Type({level})")),
            Term::Own { .. } => self.say("Own"),
            Term::Int { value, .. } => self.say(&value.to_string()),
            Term::Float { bits, .. } => self.say(&format!("{:?}", f64::from_bits(*bits))),
            // No byte is written shorter than it is.
            Term::Str { bytes, .. } => self.say(&format!("{:?}", String::from_utf8_lossy(&bytes[..bytes.len().min(self.most + 4)]))),
            Term::Auto { .. } => self.say("auto"),
            Term::Hole { .. } | Term::LeftOut { .. } | Term::ByType { .. } => self.say("?"),
            Term::Pi { mult: m, name, dom, cod, .. } => {
                self.say(&format!("({}{}: ", mult(*m), shown::name(name)));
                self.term(dom);
                self.say(") -> ");
                self.under(&[name], |p| p.term(cod));
            }
            Term::Lam { mult: m, name, body, .. } => {
                self.say(&format!("fn({}{}) => ", mult(*m), shown::name(name)));
                self.under(&[name], |p| p.term(body));
            }
            Term::App { fun, arg, .. } => {
                let (head, args) = spine(&std::rc::Rc::new(Term::App { fun: fun.clone(), arg: arg.clone(), span: t.span() }));
                if let Term::Global { name, .. } = &*head {
                    if let (Some(op), [a, b, ..]) = (sign(name), args.as_slice()) {
                        self.say("(");
                        self.term(a);
                        self.say(&format!(" {op} "));
                        self.term(b);
                        self.say(")");
                        return;
                    }
                }
                self.term(&head);
                self.list(&args);
            }
            Term::Let { mult: m, name, val, body, run, .. } => {
                let how = match run {
                    Run::Here => "",
                    Run::WithNext => "par ",
                    Run::Spawn => "spawn ",
                };
                self.say(&format!("{how}{}let {} = ", mult(*m), shown::name(name)));
                self.term(val);
                self.say("; ");
                self.under(&[name], |p| p.term(body));
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                self.say("Eq");
                self.list(&[ty.clone(), lhs.clone(), rhs.clone()]);
            }
            Term::Refl { ty, val, .. } => {
                self.say("refl");
                self.list(&[ty.clone(), val.clone()]);
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                self.say("Eq.elim");
                self.list(&[ty, lhs, rhs, motive, proof, base].map(Clone::clone));
            }
            Term::Match { scrut, eq_name, arms, .. } => {
                self.say("match ");
                self.term(scrut);
                self.say(" { ");
                for (i, a) in arms.iter().enumerate() {
                    if i > 0 {
                        self.say(", ");
                    }
                    self.say(&a.ctor);
                    if !a.binders.is_empty() {
                        let names: Vec<&str> = a.binders.iter().map(|b| shown::name(b)).collect();
                        self.say(&format!("({})", names.join(", ")));
                    }
                    self.say(" => ");
                    let mut names: Vec<&str> = a.binders.iter().map(|b| &**b).collect();
                    names.extend(eq_name.as_deref());
                    self.under(&names, |p| p.term(&a.body));
                }
                self.say(" }");
            }
            Term::Loop { vars, ends, body, .. } => {
                self.say("loop (");
                for (i, v) in vars.iter().enumerate() {
                    if i > 0 {
                        self.say(", ");
                    }
                    self.say(&format!("{}{} = ", mult(v.mult), shown::name(&v.name)));
                    self.term(&v.init);
                }
                self.say(")");
                let names: Vec<&str> = vars.iter().map(|v| &*v.name).collect();
                self.under(&names, |p| {
                    if let Rounds::By(m) = ends {
                        p.say(" ends by ");
                        p.term(m);
                    }
                    p.say(" { ");
                    p.term(body);
                    p.say(" }");
                });
            }
            Term::Continue { args, .. } => {
                self.say("continue");
                self.list(args);
            }
            Term::Break { value, .. } => {
                self.say("break");
                self.list(std::slice::from_ref(value));
            }
            Term::Field { scrut, field, .. } => {
                self.term(scrut);
                self.say(&format!(".{field}"));
            }
        }
    }
}
