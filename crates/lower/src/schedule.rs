//! What a program says about itself when it runs with a plan for its threads (`vow_backend::schedule`): a call of an
//! import in front of every operation that another thread can notice, and of every call of a proc in the user's
//! code, so that a report can name the line. No other program has any of this.

use super::*;
use vow_backend::schedule::{ASKS_TOKEN, AT, MADE, MODULE, NO_TOKEN, OP, STOPS_TOKEN};

/// A place that such a program names by its number.
#[derive(Clone, Debug)]
pub struct Site {
    pub span: Span,
    /// What is called there; `spawn` and `par let` for these.
    pub name: String,
    /// The program's own code, not the library.
    pub user: bool,
}

/// The places so far.
pub(crate) struct Sites {
    /// The files of the library.
    library: Vec<u32>,
    pub(crate) list: Vec<Site>,
}

impl Sites {
    pub(crate) fn new(library: &[u32]) -> Sites {
        Sites { library: library.to_vec(), list: Vec::new() }
    }
}

impl Lowerer<'_> {
    /// The number of a place, when the program is to say such things.
    fn site(&mut self, cx: &Cx, name: &str, span: Span) -> Option<i64> {
        let sites = self.sites.as_mut()?;
        let span = cx.span_or(span);
        sites.list.push(Site { span, name: name.to_string(), user: !sites.library.contains(&span.file) });
        Some(sites.list.len() as i64 - 1)
    }

    fn announce(&mut self, name: &str, args: Vec<Expr>) -> Expr {
        let id = match self.imports.iter().position(|i| i.module == MODULE && i.name == name) {
            Some(i) => i,
            None => {
                let params = vec![Ty::I64; args.len()];
                self.imports.push(Import { module: MODULE.into(), name: name.into(), params, ret: Ty::Unit, c: None });
                self.imports.len() - 1
            }
        };
        Expr::CallImport { import: ImportId(id as u32), args }
    }

    /// Says that the user's code calls `name` next.
    pub(crate) fn at(&mut self, cx: &Cx, name: &str, span: Span) -> Option<Expr> {
        let site = self.site(cx, name, span)?;
        let user = self.sites.as_ref().is_some_and(|s| s.list[site as usize].user);
        user.then(|| self.announce(AT, vec![Expr::Int(site)]))
    }

    /// [`Lowerer::at`] in front of the call `e` of `f`, if that is a proc.
    pub(crate) fn at_call(&mut self, cx: &mut Cx, f: &FnDecl, span: Span, e: Expr) -> Expr {
        if f.kind != FnKind::Proc {
            return e;
        }
        match self.at(cx, &f.name, span) {
            Some(at) => cx.seq(at, e),
            None => e,
        }
    }

    /// The call `e` of the builtin `name` with the values `v`, with what is to be said about it.
    pub(crate) fn announced(&mut self, cx: &mut Cx, name: &str, span: Span, v: &[Expr], e: Expr) -> Expr {
        // `None`: it makes something that others wait for.
        let what = match name {
            "chan.send" | "chan.recv" | "chan.close" | "chan.stop" | "task.ticket" | "arc.release" if !v.is_empty() => {
                Some((v[0].clone(), NO_TOKEN))
            }
            "task.recv_once" | "task.send_once" if !v.is_empty() => Some((v[0].clone(), ASKS_TOKEN)),
            "task.flag" | "task.pause_once" => Some((Expr::Int(0), ASKS_TOKEN)),
            "task.stop" => Some((Expr::Int(0), STOPS_TOKEN)),
            // Nobody notices these. The calling thread is there until all others have ended, or until a time.
            "task.threads" | "time.wait_once" => Some((Expr::Int(0), NO_TOKEN)),
            "chan.new" | "arc.new" | "task.make" | "task.sprout" => None,
            _ => return e,
        };
        let Some(site) = self.site(cx, name, span) else { return e };
        let e = match what {
            Some((object, token)) => {
                let say = self.announce(OP, vec![Expr::Int(site), object, Expr::Int(token)]);
                cx.seq(say, e)
            }
            None => {
                let made = cx.fresh(Ty::I64);
                let say = self.announce(MADE, vec![Expr::Int(site), Expr::Local(made)]);
                let body = cx.seq(say, Expr::Local(made));
                Expr::Let { local: made, val: Box::new(e), body: Box::new(body) }
            }
        };
        self.after_at(cx, site, e)
    }

    fn after_at(&mut self, cx: &mut Cx, site: i64, e: Expr) -> Expr {
        if !self.sites.as_ref().is_some_and(|s| s.list[site as usize].user) {
            return e;
        }
        let at = self.announce(AT, vec![Expr::Int(site)]);
        cx.seq(at, e)
    }
}
