//! `vow core FILE -o OUT`: the checked declarations of a program and of all that it imports, as bytes for another checker
//! ([`vow_core::written`]).

use std::cell::RefCell;
use std::rc::Rc;

use vow_core::{Decl, Diag, Span};
use vow_kernel::Env;

use super::Failure;
use crate::{check_loaded, load, new_checker, render, say, DeclChecker, FIRST_USER_FILE};

/// A checker that keeps what it accepted, in its order.
struct Keep {
    inner: Box<dyn DeclChecker>,
    all: Rc<RefCell<Vec<Decl>>>,
}

impl DeclChecker for Keep {
    fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        let checked = self.inner.check_decl(decl)?;
        self.all.borrow_mut().push(checked.clone());
        Ok(checked)
    }

    fn place(&mut self, checked: &Decl, at: Span) {
        self.inner.place(checked, at);
    }

    fn env(&self) -> &Env {
        self.inner.env()
    }

    fn reused(&self) -> usize {
        self.inner.reused()
    }

    fn rechecked(&self) -> Option<usize> {
        self.inner.rechecked()
    }

    fn accepted(&self) -> (usize, Option<usize>) {
        self.inner.accepted()
    }

    fn assumptions(&self) -> Vec<String> {
        self.inner.assumptions()
    }
}

pub fn core(argv: &[String]) -> Result<u8, Failure> {
    let (mut file, mut out) = (None, None);
    let mut args = argv.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-o" => out = Some(args.next().ok_or_else(|| Failure::Usage("`-o` needs a file".into()))?),
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            _ if file.is_some() => return Err(Failure::Usage(format!("unexpected argument `{a}`"))),
            _ => file = Some(a),
        }
    }
    let file = file.ok_or_else(|| Failure::Usage("missing FILE".into()))?;
    let out = out.ok_or_else(|| Failure::Usage("missing `-o OUT`".into()))?;
    let loaded = load::load(file, None, FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let all = Rc::new(RefCell::new(Vec::new()));
    // Both checkers look at everything here: what they accept is what another one is compared with.
    let checked = check_loaded(Box::new(Keep { inner: new_checker(true, true), all: all.clone() }), &loaded);
    if !checked.ok() {
        return Err(Failure::Rejected(checked.diags.iter().map(|d| render::human(d, &checked.sources, file)).collect()));
    }
    let all = all.borrow();
    let (bytes, left_out) = vow_core::written::write(all.iter(), &reasons(&all)?);
    let place = std::path::Path::new(out);
    let inputs = loaded.files.iter().map(|f| std::path::Path::new(f.path.as_str()));
    if std::iter::once(std::path::Path::new(file)).chain(inputs).any(|i| crate::files::same_file(i, place)) {
        return Err(Failure::Usage(format!("the output {out} is a file of the program; choose another -o")));
    }
    std::fs::write(place, &bytes).map_err(|e| Failure::Io(format!("cannot write {out}: {e}")))?;
    for n in &left_out {
        say!("too large, only its name is written: {n}");
    }
    say!("{out}: {} declarations, {} bytes", all.len(), bytes.len());
    Ok(0)
}

/// Why each `auto` in `all` holds, as the second checker finds it.
fn reasons(all: &[Decl]) -> Result<vow_core::written::Reasons, Failure> {
    let mut second = vow_recheck::Rechecker::new();
    second.note_reasons();
    for d in all {
        let name = d.name();
        second.add(d).map_err(|e| Failure::Rejected(e.into_iter().map(|e| format!("{name}: {}\n", e.message)).collect()))?;
    }
    Ok(second.reasons())
}
