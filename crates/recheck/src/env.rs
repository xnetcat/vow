//! The global environment of the rechecker and the small term constructors it uses.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::{DataDecl, Mult, Name, Param, Sort, Span, Term, TermRef};

/// A primitive operation of LANGUAGE.md 5.3, computed on literals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    ShiftLeft,
    /// Fills with zeros.
    ShiftRight,
    /// Fills with the sign bit.
    ShiftRightSigned,
    Eq,
    Lt,
    Le,
}

impl Prim {
    /// Number of arguments, including the ghost proof of `div` and `rem`.
    pub(crate) fn arity(self) -> usize {
        match self {
            Prim::Div | Prim::Rem => 3,
            _ => 2,
        }
    }
}

/// What a global name denotes, as far as typing and reduction need to know.
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    /// A data type whose constructors are known: it may be matched on.
    Data(Rc<DataDecl>),
    /// A data type while its own constructors are checked: a constant, not matchable.
    DataPending,
    /// Constructor number `index` of the data type `data`.
    Ctor { data: Rc<DataDecl>, index: usize },
    /// A total function. `body` is `None` when it never unfolds (`decreases`,
    /// or while its own body is being checked). `rec_arg` is the structurally decreasing
    /// parameter of a recursive one.
    Fn { arity: usize, body: Option<TermRef>, rec_arg: Option<usize> },
    /// A `builtin fn` with this many parameters: total, and never unfolds.
    BuiltinFn { arity: usize },
    /// A procedure (declared, builtin or extern): never unfolds, runtime only.
    Proc { arity: usize },
    Prim(Prim),
    /// A `builtin type` (an opaque type constructor).
    BuiltinType,
    /// An axiom, `i64`, an imported or builtin total function's lemma, or a derived
    /// `f.unfold` lemma.
    Opaque,
}

#[derive(Clone, Debug)]
pub(crate) struct Global {
    /// The closed type of the global.
    pub ty: TermRef,
    pub kind: Kind,
}

pub(crate) type Globals = HashMap<Name, Global, Fast>;

/// A cheap multiplicative hasher for the rechecker's own tables (names and pointers),
/// where flooding resistance is not needed.
#[derive(Clone, Copy, Default)]
pub(crate) struct Fast;

#[derive(Default)]
pub(crate) struct FastHasher(u64);

impl std::hash::BuildHasher for Fast {
    type Hasher = FastHasher;
    fn build_hasher(&self) -> FastHasher {
        FastHasher(0)
    }
}

impl std::hash::Hasher for FastHasher {
    fn finish(&self) -> u64 {
        // The high bits are the well-mixed ones; the table indexes by the low bits.
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(b));
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

pub(crate) fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

pub(crate) fn var(idx: u32) -> TermRef {
    mk(Term::Var { idx, span: Span::NONE })
}

pub(crate) fn global(name: &str) -> TermRef {
    mk(Term::Global { name: name.into(), span: Span::NONE })
}

pub(crate) fn app(fun: TermRef, arg: TermRef) -> TermRef {
    mk(Term::App { fun, arg, span: Span::NONE })
}

pub(crate) fn apps(mut f: TermRef, args: &[TermRef]) -> TermRef {
    for a in args {
        f = app(f, a.clone());
    }
    f
}

pub(crate) fn sort_term(s: Sort) -> TermRef {
    match s {
        Sort::Type(level) => mk(Term::Type { level, span: Span::NONE }),
        Sort::Own => mk(Term::Own { span: Span::NONE }),
    }
}

/// `(params) -> body`, every parameter ghost when `ghost`.
pub(crate) fn pis(params: &[Param], ghost: bool, body: TermRef) -> TermRef {
    params.iter().rev().fold(body, |cod, p| {
        let mult = if ghost { Mult::Ghost } else { p.mult };
        mk(Term::Pi { mult, name: p.name.clone(), dom: p.ty.clone(), cod, span: Span::NONE })
    })
}

/// Splits `f(a1)..(an)` into `f` and `[a1, .., an]`, without recursion.
pub(crate) fn spine(t: &TermRef) -> (TermRef, Vec<TermRef>) {
    let mut args = Vec::new();
    let mut h = t.clone();
    while let Term::App { fun, arg, .. } = &*h {
        args.push(arg.clone());
        let next = fun.clone();
        h = next;
    }
    args.reverse();
    (h, args)
}

/// The universe level of a sort; `Own` counts as level 0 (LANGUAGE.md 9.4).
pub(crate) fn level(s: Sort) -> u32 {
    match s {
        Sort::Type(n) => n,
        Sort::Own => 0,
    }
}

/// The deepest nesting of `t`, computed with an explicit stack.
pub(crate) fn nesting(t: &Term) -> usize {
    let mut max = 0;
    let mut stack: Vec<(&Term, usize)> = vec![(t, 1)];
    while let Some((t, d)) = stack.pop() {
        max = max.max(d);
        for_children(t, &mut |c| stack.push((c, d + 1)));
    }
    max
}

/// Calls `f` on every direct subterm (ignoring binder structure).
pub(crate) fn for_children<'a>(t: &'a Term, f: &mut dyn FnMut(&'a Term)) {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Pi { dom, cod, .. } => {
            f(dom);
            f(cod);
        }
        Term::Lam { dom, body, .. } => {
            f(dom);
            f(body);
        }
        Term::App { fun, arg, .. } => {
            f(fun);
            f(arg);
        }
        Term::Let { ty, val, body, .. } => {
            if let Some(ty) = ty {
                f(ty);
            }
            f(val);
            f(body);
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            f(ty);
            f(lhs);
            f(rhs);
        }
        Term::Refl { ty, val, .. } => {
            f(ty);
            f(val);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            for x in [ty, lhs, rhs, motive, proof, base] {
                f(x);
            }
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            f(scrut);
            if let Some(s) = scrut_ty {
                f(s);
            }
            if let Some(m) = motive {
                f(&m.body);
            }
            for a in arms {
                f(&a.body);
            }
        }
        Term::Loop { vars, ret, body, .. } => {
            for v in vars {
                f(&v.ty);
                f(&v.init);
            }
            f(ret);
            f(body);
        }
        Term::Continue { args, .. } => {
            for a in args {
                f(a);
            }
        }
        Term::Break { value, .. } => f(value),
        Term::Field { scrut, .. } => f(scrut),
    }
}

/// Whether any node of `t` satisfies `p` (explicit stack, no recursion).
pub(crate) fn any_node(t: &Term, p: &mut dyn FnMut(&Term) -> bool) -> bool {
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if p(t) {
            return true;
        }
        for_children(t, &mut |c| stack.push(c));
    }
    false
}
