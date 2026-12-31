//! `extern "C"` for the second reader of statements, written from docs/FFI.md: what such a declaration means in Vow, and
//! what C gets for each parameter. Like [`crate::read`] it shares nothing with `vow-syntax`.
//!
//! Two things are compared with the text. The terms that both checkers saw: the types, the conditions that a number
//! fits, and the type `NAME.Result`, which is in no file. And the C side ([`Foreign`]), which no checker looks at and which
//! the back ends follow: the width and the sign of a number, what is lent and what C keeps, the library and the symbol.

use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::foreign::{CArg, CFunction, CStruct, CType, Foreign, MAX_NESTING};
use vow_core::{DataDecl, ExternDecl, FnKind, Mult, Sort, Term, TermRef};

use crate::env::spine;
use crate::read::{At, Expr, Param as Written, Says};
use crate::statement::{same_mult, Look, Means, Said, Statements};

/// The type of what a function with more than one result gives, after its name, and the constructor and the first field.
pub(crate) const RESULT: &str = "Result";
const GOT: &str = "got";
const RETURNED: &str = "result";

const OWNED: &str = "option.Owned";

/// The level of a variable that is not there: nothing is equal to it.
const ABSENT: usize = usize::MAX / 2;

const fn int(bytes: u8, signed: bool) -> CType {
    CType::Int { bytes, signed }
}

/// A `long` of a declaration. Its size on the target is the business of the code around a call, and nothing here says that a number fits.
const LONG: CType = CType::Long { bytes: 8, signed: true };
const ULONG: CType = CType::Long { bytes: 8, signed: false };

/// A word, the type of Vow for it, what it is in C, and the least and the greatest number that it holds.
type Word = (&'static str, &'static str, CType, Option<(i64, i64)>);

#[rustfmt::skip]
const WORDS: &[Word] = &[
    ("c.schar",   I64,  int(1, true),   Some((-128, 127))),
    ("c.uchar",   I64,  int(1, false),  Some((0, 255))),
    ("c.short",   I64,  int(2, true),   Some((-32_768, 32_767))),
    ("c.ushort",  I64,  int(2, false),  Some((0, 65_535))),
    ("c.int",     I64,  int(4, true),   Some((-2_147_483_648, 2_147_483_647))),
    ("c.uint",    I64,  int(4, false),  Some((0, 4_294_967_295))),
    ("c.long",    I64,  LONG,           None),
    ("c.ulong",   I64,  ULONG,          None),
    ("c.size",    I64,  CType::Size,    Some((0, i64::MAX))),
    ("c.bool",    BOOL, CType::Bool,    None),
    ("c.float",   F64,  CType::Float,   None),
    ("c.double",  F64,  CType::Double,  None),
    ("c.address", I64,  CType::Address, None),
    (I64,         I64,  int(8, true),   None),
    (BOOL,        BOOL, CType::Bool,    None),
    (F64,         F64,  CType::Double,  None),
];

/// `extern "C" proc`, as it is written and as Vow sees it.
#[derive(Clone, Debug)]
pub(crate) struct Procedure<'s> {
    /// Without its conditions.
    written: Vec<Written<'s>>,
    gives: Option<Expr<'s>>,
    library: Vec<u8>,
    symbol: Vec<u8>,
    /// The parameters in Vow: the first `own` are written, then come the conditions that numbers fit, then those of `where`.
    pub params: Vec<Written<'s>>,
    own: usize,
    /// What comes back.
    pub results: Vec<Back<'s>>,
}

/// One of the results: what the function returns or what it leaves in a parameter.
#[derive(Clone, Debug)]
pub(crate) struct Back<'s> {
    pub param: Written<'s>,
    /// How many of the parameters stand in front of it. Only these can its type mention.
    knows: usize,
}

/// The one argument of the call of `word`.
fn only<'e, 's>(e: &'e Expr<'s>, word: &str) -> Option<&'e Expr<'s>> {
    match e {
        Expr::Call(f, args) if is(f, word) && args.len() == 1 => args.first(),
        _ => None,
    }
}

/// Whether `name` is a word that means something of its own in `extern "C"`: no file of a program may declare it.
pub(crate) fn is_word(name: &str) -> bool {
    let others = ["c.string", "c.in", "c.out", "c.inout", "c.data", "c.is", "c.null", "c.rest"];
    others.contains(&name) || WORDS.iter().any(|w| w.0 == name && name.starts_with("c."))
}

fn is(e: &Expr, word: &str) -> bool {
    matches!(e, Expr::Name(path) if path.join(".") == word)
}

fn word(e: &Expr) -> Option<&'static Word> {
    WORDS.iter().find(|w| is(e, w.0))
}

fn name(n: &str) -> Expr<'_> {
    Expr::Name(vec![n])
}

/// The type of Vow for the type `e` of a declaration for C.
fn in_vow<'s>(e: &Expr<'s>) -> Expr<'s> {
    if let Some((_, vow, ..)) = word(e) {
        return name(vow);
    }
    if is(e, "c.string") {
        return name(STR);
    }
    if let Some(of) = ["c.in", "c.out", "c.inout"].iter().find_map(|w| only(e, w)) {
        return in_vow(of);
    }
    if let Some(of) = only(e, "c.data") {
        return of.clone();
    }
    let each = |params: &[Written<'s>]| params.iter().map(|p| Written { ty: in_vow(&p.ty), ..p.clone() }).collect();
    match e {
        Expr::Call(f, args) if only(e, OWNED).is_some_and(|of| is(of, "c.string")) => {
            Expr::Call(f.clone(), args.iter().map(in_vow).collect())
        }
        Expr::Proc(params, to) => Expr::Proc(each(params), to.as_ref().map(|t| Box::new(in_vow(t)))),
        Expr::Arrow(params, to) => Expr::Arrow(each(params), Box::new(in_vow(to))),
        _ => e.clone(),
    }
}

/// The conditions that the number `x` of the type `e` fits.
fn fits<'s>(x: &'s str, e: &Expr<'s>) -> Vec<Expr<'s>> {
    let of = ["c.in", "c.inout"].iter().find_map(|w| only(e, w)).unwrap_or(e);
    let Some((.., Some((lo, hi)))) = word(of) else { return Vec::new() };
    let least = |a, b| Expr::Two("<=", Box::new(a), Box::new(b));
    let mut out = vec![least(Expr::Int(*lo, At(0)), name(x))];
    if *hi != i64::MAX {
        out.push(least(name(x), Expr::Int(*hi, At(0))));
    }
    out
}

fn condition(ty: Expr) -> Written {
    Written { mult: Mult::Ghost, name: "_", ty, condition: false, by: None }
}

/// The fields in Vow of a struct with the fields `written` in C. A constructor has one condition.
pub(crate) fn structure<'s>(written: &[Written<'s>]) -> Vec<Written<'s>> {
    let conditions: Vec<Expr> = written.iter().flat_map(|f| fits(f.name, &f.ty)).collect();
    let all = conditions.into_iter().rev().reduce(|rest, first| Expr::Two("&&", Box::new(first), Box::new(rest)));
    written.iter().map(|f| Written { ty: in_vow(&f.ty), ..f.clone() }).chain(all.map(condition)).collect()
}

impl<'s> Procedure<'s> {
    pub fn new(
        written: Vec<Written<'s>>,
        gives: Option<Expr<'s>>,
        conditions: Vec<Written<'s>>,
        (library, symbol): (Vec<u8>, Vec<u8>),
    ) -> Procedure<'s> {
        let (mut params, mut facts, mut results) = (Vec::new(), Vec::new(), Vec::new());
        for p in &written {
            if p.mult == Mult::Ghost {
                params.push(p.clone());
                continue;
            }
            let mine = Written { ty: in_vow(&p.ty), ..p.clone() };
            if only(&p.ty, "c.out").is_some() || only(&p.ty, "c.inout").is_some() {
                results.push(Back { param: mine.clone(), knows: params.len() });
            }
            if !is(&p.ty, "c.null") && !is(&p.ty, "c.rest") && ["c.is", "c.out"].iter().all(|w| only(&p.ty, w).is_none()) {
                facts.extend(fits(p.name, &p.ty).into_iter().map(condition));
                params.push(mine);
            }
        }
        let own = params.len();
        if let Some(ty) = gives.as_ref().filter(|e| !is(e, UNIT)) {
            let param = Written { mult: Mult::Many, name: RETURNED, ty: in_vow(ty), condition: false, by: None };
            results.insert(0, Back { param, knows: own });
        }
        params.extend(facts);
        params.extend(conditions);
        Procedure { written, gives, library, symbol, params, own, results }
    }

    /// Whether it has a type `NAME.Result`.
    pub fn has_record(&self) -> bool {
        self.results.len() > 1
    }

    /// The parameters of `NAME.Result` that `d` has, by their places.
    pub fn of_record(&self, d: &DataDecl) -> Option<Vec<usize>> {
        let place = |p: &vow_core::Param| {
            let n = p.name.strip_prefix('%')?;
            self.params[..self.own].iter().position(|w| w.name == n)
        };
        d.params.iter().map(place).collect()
    }
}

/// Why the C side of a text is not known.
enum Unknown {
    /// The type of this name was not read.
    Unread(String),
    /// It is no form that a declaration for C can have.
    No,
}

type Told<T> = Result<T, Unknown>;

impl Statements<'_> {
    /// What the type `e` is in C.
    fn in_c(&self, e: &Expr, depth: u32) -> Told<CType> {
        if let Some((_, _, t, _)) = word(e) {
            return Ok(t.clone());
        }
        if is(e, "c.string") {
            return Ok(CType::Text { maybe: false });
        }
        if let Some(of) = only(e, OWNED) {
            return match self.in_c(of, depth)? {
                CType::Text { .. } => Ok(CType::Text { maybe: true }),
                CType::Handle { name, .. } => Ok(CType::Handle { name, maybe: true }),
                _ => Err(Unknown::No),
            };
        }
        if only(e, "c.data").is_some() {
            return Ok(CType::Data);
        }
        let Expr::Name(path) = e else { return Err(Unknown::No) };
        let name = path.join(".");
        match self.says(&name) {
            Some(Says::Opaque) => Ok(CType::Handle { name: Rc::from(name), maybe: false }),
            Some(Says::Data { of_c: Some(fields), .. }) if depth < MAX_NESTING => {
                let fields = fields.iter().map(|f| Ok((Rc::from(f.name), self.in_c(&f.ty, depth + 1)?)));
                Ok(CType::Struct(Rc::new(CStruct { name: Rc::from(&*name), fields: fields.collect::<Told<_>>()? })))
            }
            None if self.unread().iter().any(|u| u.name == name) => Err(Unknown::Unread(name)),
            _ => Err(Unknown::No),
        }
    }

    /// How C gets the parameter `p`.
    fn passed(&self, p: &Written) -> Told<CArg> {
        let (e, lent) = (&p.ty, p.mult == Mult::Ref);
        let pointer = |t: &CType| matches!(t, CType::Handle { .. } | CType::Data);
        if is_buffer(e) {
            return if lent { Ok(CArg::Lent) } else { Err(Unknown::No) };
        }
        if let Some(of) = only(e, "c.inout").filter(|_| !lent) {
            return if is_buffer(of) { Ok(CArg::Buffer) } else { Ok(CArg::InOut(self.in_c(of, 0)?)) };
        }
        let value = match e {
            _ if is(e, "c.null") => CArg::Is(0),
            _ if is(e, "c.rest") => CArg::Rest,
            Expr::Proc(..) | Expr::Arrow(..) => CArg::Function(Rc::new(self.called(e)?)),
            _ => match (only(e, "c.is"), only(e, "c.in"), only(e, "c.out")) {
                (Some(Expr::Int(n, _)), ..) => CArg::Is(*n),
                (Some(Expr::Minus(n)), ..) => match **n {
                    Expr::Int(n, _) => CArg::Is(n.wrapping_neg()),
                    _ => return Err(Unknown::No),
                },
                (_, Some(of), _) => CArg::In(self.in_c(of, 0)?),
                (.., Some(of)) => CArg::Out(self.in_c(of, 0)?),
                _ => match self.in_c(e, 0)? {
                    CType::Text { .. } if lent => return Ok(CArg::Text),
                    t if lent && pointer(&t) => return Ok(CArg::Borrowed(t)),
                    t => CArg::Value(t),
                },
            },
        };
        if lent {
            return Err(Unknown::No);
        }
        Ok(value)
    }

    /// What C sees of the proc type `e`.
    fn called(&self, e: &Expr) -> Told<CFunction> {
        match e {
            Expr::Proc(params, to) => {
                let args = params.iter().map(|p| self.passed(p)).collect::<Told<_>>()?;
                Ok(CFunction { args, ret: self.given(to.as_deref())? })
            }
            Expr::Arrow(params, to) => {
                let mut args = params.iter().map(|p| self.passed(p)).collect::<Told<Vec<_>>>()?;
                let rest = self.called(to)?;
                args.extend(rest.args);
                Ok(CFunction { args, ret: rest.ret })
            }
            _ => Err(Unknown::No),
        }
    }

    fn given(&self, e: Option<&Expr>) -> Told<Option<CType>> {
        e.filter(|e| !is(e, UNIT)).map(|e| self.in_c(e, 0)).transpose()
    }
}

fn is_buffer(e: &Expr) -> bool {
    is(e, STR) || matches!(e, Expr::Call(f, _) if [BYTES, ARRAY, I32S, I16S, F32S].iter().any(|w| is(f, w)))
}

/// Whether a value of this type can be used only once.
fn is_linear(t: &CType) -> bool {
    matches!(t, CType::Handle { .. } | CType::Text { .. } | CType::Data)
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    pub(crate) fn procedure(&mut self, w: &'p Procedure<'s>, e: &ExternDecl, c: &Foreign) -> Said {
        if e.kind != FnKind::Proc {
            return Err("the kind of the declaration".into());
        }
        self.params(&w.params, &e.params)?;
        let same = match w.results.as_slice() {
            [] => matches!(&*e.ret, Term::Global { name, .. } if &**name == UNIT),
            [one] => self.knowing(w, one.knows, None, |l| l.same(&one.param.ty, &e.ret)),
            _ => self.record_of(w, e),
        };
        if !same {
            return Err("its result".into());
        }
        self.c_side(w, c)
    }

    /// Whether the result of `e` is `NAME.Result` of its own parameters.
    fn record_of(&self, w: &Procedure, e: &ExternDecl) -> bool {
        let (head, args) = spine(&e.ret);
        let Term::Global { name, .. } = &*head else { return false };
        let Some(vow_core::Decl::Data(d)) = (self.declared)(name) else { return false };
        let place = |t: &TermRef| match &**t {
            Term::Var { idx, .. } => self.depth.checked_sub(*idx as usize + 1),
            _ => None,
        };
        **name == *format!("{}.{RESULT}", e.name)
            && d.name == *name
            && w.of_record(d).is_some_and(|of| of.len() == args.len() && of.iter().zip(&args).all(|(i, a)| place(a) == Some(*i)))
    }

    /// Compares under the names of the first `knows` parameters of `w` alone. In the record `NAME.Result` these are the
    /// variables that `record` has for them, and one that it does not have is equal to nothing.
    fn knowing<T>(&mut self, w: &'p Procedure<'s>, knows: usize, record: Option<&[usize]>, f: impl FnOnce(&mut Self) -> T) -> T {
        let level = |i: usize| record.map_or(i, |of| of.iter().position(|p| *p == i).unwrap_or(ABSENT));
        let names = w.params[..knows].iter().enumerate().map(|(i, p)| (p.name, Means::Variable(level(i)))).collect();
        let around = std::mem::replace(&mut self.names, names);
        let out = f(self);
        self.names = around;
        out
    }

    /// The type `NAME.Result`: a field for each result, over the parameters that their types mention.
    pub(crate) fn record(&mut self, w: &'p Procedure<'s>, d: &DataDecl) -> Said {
        let Some(of) = w.of_record(d).filter(|of| w.has_record() && of.is_sorted_by(|a, b| a < b)) else {
            return Err("the parameters of its type of results".into());
        };
        for (i, p) in of.iter().zip(&d.params) {
            if p.mult != Mult::Many || !self.knowing(w, *i, Some(&of), |l| l.same(&w.params[*i].ty, &p.ty)) {
                return Err(format!("the parameter `{}` of its type of results", w.params[*i].name));
            }
            self.bind("_", Some(&p.ty));
        }
        let fields = match d.ctors.as_slice() {
            [c] if *c.name == *GOT && c.fields.len() == w.results.len() => &c.fields,
            _ => return Err("its results".into()),
        };
        for (r, f) in w.results.iter().zip(fields) {
            let same = *f.name == *r.param.name
                && same_mult(Mult::Many, f.mult)
                && self.knowing(w, r.knows, Some(&of), |l| l.same(&r.param.ty, &f.ty));
            if !same {
                return Err(format!("the result `{}`", r.param.name));
            }
            self.bind("_", Some(&f.ty));
        }
        let args: Told<Vec<CArg>> = w.written.iter().filter(|p| p.mult != Mult::Ghost).map(|p| self.all.passed(p)).collect();
        let (Ok(args), Ok(ret)) = (args, self.all.given(w.gives.as_ref())) else { return Ok(()) };
        let linear = ret.is_some_and(|t| is_linear(&t))
            || args.iter().any(|a| matches!(a, CArg::Buffer) || matches!(a, CArg::Out(t) | CArg::InOut(t) if is_linear(t)));
        if d.sort == if linear { Sort::Own } else { Sort::Type(0) } {
            Ok(())
        } else {
            Err("the sort of its type of results".into())
        }
    }

    /// Whether the back ends will do with C what the text says.
    fn c_side(&mut self, w: &Procedure, c: &Foreign) -> Said {
        if *w.library != *c.library.as_bytes() || *w.symbol != *c.symbol.as_bytes() {
            return Err("the library or the name in C".into());
        }
        let written: Vec<_> = w.written.iter().filter(|p| p.mult != Mult::Ghost).collect();
        if written.len() != c.args.len() {
            return Err(format!("C gets {} parameters and not {}", c.args.len(), written.len()));
        }
        for (p, arg) in written.iter().zip(&c.args) {
            let told = self.all.passed(p).map(|a| a == *arg);
            self.told(told, &format!("how C gets the parameter `{}`", p.name))?;
        }
        let told = self.all.given(w.gives.as_ref()).map(|t| t == c.ret);
        self.told(told, "what C gives back")
    }

    fn told(&mut self, same: Told<bool>, what: &str) -> Said {
        match same {
            Ok(true) => Ok(()),
            Ok(false) | Err(Unknown::No) => Err(what.into()),
            Err(Unknown::Unread(of)) => {
                self.unsure.push(format!("{what}, because `{of}` is not read"));
                Ok(())
            }
        }
    }
}
