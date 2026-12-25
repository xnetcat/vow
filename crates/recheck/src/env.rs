//! The global environment of the rechecker and the small term constructors it uses.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::{DataDecl, Mult, Name, Param, Sort, Span, Term, TermRef};

/// A primitive operation of LANGUAGE.md 5.2, computed on literals.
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
    /// The number of zeros below the lowest bit that is set.
    TrailingZeros,
    /// Whether the result over the integers is between the smallest and the largest `i64`.
    SumFits,
    DifferenceFits,
    ProductFits,
    /// Another name for the operation `of`, with a proof as a third argument or without one.
    Same {
        of: &'static str,
        proof: bool,
    },
}

impl Prim {
    /// Number of arguments, including the ghost proof of `div` and `rem`.
    pub(crate) fn arity(self) -> usize {
        match self {
            Prim::Div | Prim::Rem | Prim::Same { proof: true, .. } => 3,
            Prim::TrailingZeros => 1,
            _ => 2,
        }
    }
}

/// What a global name denotes, as far as typing and reduction need to know.
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    /// A data type whose constructors are known: it may be matched on. `held` says which of
    /// its parameters are types that its values hold (`termination::held`).
    Data {
        decl: Rc<DataDecl>,
        held: Rc<[bool]>,
    },
    /// A data type while its own constructors are checked: a constant, not matchable.
    DataPending,
    /// Constructor number `index` of the data type `data`.
    Ctor {
        data: Rc<DataDecl>,
        index: usize,
    },
    /// A total function. `body` is `None` when it never unfolds (`decreases`,
    /// or while its own body is being checked). `rec_arg` is the structurally decreasing
    /// parameter of a recursive one.
    Fn {
        arity: usize,
        body: Option<TermRef>,
        rec_arg: Option<usize>,
        /// A `const`: without parameters, and its value belongs to the program (3.7).
        constant: bool,
    },
    /// A `builtin fn` with this many parameters: total, and never unfolds.
    BuiltinFn {
        arity: usize,
    },
    /// `builtin fn Str.len(ref s: Str) -> i64`: the number of bytes of a string literal, and
    /// stuck on anything else.
    Length,
    /// A procedure: never unfolds, runtime only. `body` says whether it is declared with one, and
    /// not `builtin` or `extern`.
    Proc {
        arity: usize,
        body: bool,
    },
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

/// The universe level of a sort; `Own` counts as level 0 (LANGUAGE.md 7.1).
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
    for_children_under(t, &mut |c, _| f(c));
}

/// The direct subterms of `t`, each with the number of variables that `t` binds in it.
pub(crate) fn for_children_under<'a>(t: &'a Term, f: &mut dyn FnMut(&'a Term, usize)) {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            f(dom, 0);
            f(body, 1);
        }
        Term::App { fun, arg, .. } => {
            f(fun, 0);
            f(arg, 0);
        }
        Term::Let { ty, val, body, .. } => {
            if let Some(ty) = ty {
                f(ty, 0);
            }
            f(val, 0);
            f(body, 1);
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            f(ty, 0);
            f(lhs, 0);
            f(rhs, 0);
        }
        Term::Refl { ty, val, .. } => {
            f(ty, 0);
            f(val, 0);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            for x in [ty, lhs, rhs, motive, proof, base] {
                f(x, 0);
            }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            f(scrut, 0);
            if let Some(s) = scrut_ty {
                f(s, 0);
            }
            if let Some(m) = motive {
                f(&m.body, 1);
            }
            for a in arms {
                f(&a.body, a.binders.len() + usize::from(eq_name.is_some()));
            }
        }
        Term::Loop { vars, ret, body, .. } => {
            for (i, v) in vars.iter().enumerate() {
                f(&v.ty, i);
                f(&v.init, 0);
            }
            f(ret, 0);
            f(body, vars.len());
        }
        Term::Continue { args, .. } => {
            for a in args {
                f(a, 0);
            }
        }
        Term::Break { value, .. } => f(value, 0),
        Term::Field { scrut, .. } => f(scrut, 0),
        Term::ByType { args, .. } => args.iter().for_each(|a| f(a, 0)),
    }
}

/// Whether the variable of index `idx` (at the top of `t`) occurs in `t` (explicit stack, no
/// recursion).
pub(crate) fn var_occurs(t: &Term, idx: usize) -> bool {
    let mut stack = vec![(t, idx)];
    while let Some((t, idx)) = stack.pop() {
        if matches!(t, Term::Var { idx: i, .. } if usize::try_from(*i).ok() == Some(idx)) {
            return true;
        }
        for_children_under(t, &mut |c, bound| stack.push((c, idx + bound)));
    }
    false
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
