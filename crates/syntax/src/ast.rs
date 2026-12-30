//! The surface syntax tree: what the parser produces before hoisting and resolution.
//! Binary chains, call groups and block statements are flat vectors so that walking the
//! tree recurses only as deep as the source nests parentheses and braces.

use crate::patterns::Case;
use std::rc::Rc;
use vow_core::{FnKind, Link, Mult, Sort, Span};

#[derive(Clone, Debug)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    // Modulo 2^64, in every file.
    AddWraps,
    SubWraps,
    MulWraps,
    // On `f64`.
    AddF,
    SubF,
    MulF,
    DivF,
    EqF,
    LtF,
    LeF,
    GtF,
    GeF,
    /// `a != b` is `!(a == b)`, on `i64` and on `f64`.
    Ne,
    NeF,
}

/// How tightly the operators of one kind bind: all of one level associate to the left,
/// except that comparisons do not chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Product,
    Sum,
    Comparison,
}

impl BinOp {
    pub fn level(self) -> Level {
        use BinOp::*;
        match self {
            Mul | MulWraps | MulF | DivF => Level::Product,
            Add | Sub | AddWraps | SubWraps | AddF | SubF => Level::Sum,
            Eq | Lt | Le | Gt | Ge | EqF | LtF | LeF | GtF | GeF | Ne | NeF => Level::Comparison,
        }
    }

    pub fn text(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Eq => "==",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::AddWraps => "+%",
            BinOp::SubWraps => "-%",
            BinOp::MulWraps => "*%",
            BinOp::AddF => "+.",
            BinOp::SubF => "-.",
            BinOp::MulF => "*.",
            BinOp::DivF => "/.",
            BinOp::EqF => "==.",
            BinOp::LtF => "<.",
            BinOp::LeF => "<=.",
            BinOp::GtF => ">.",
            BinOp::GeF => ">=.",
            BinOp::Ne => "!=",
            BinOp::NeF => "!=.",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// One parenthesised argument list of a call. `span` runs from the start of the callee
/// to this list's `)`.
#[derive(Clone, Debug)]
pub struct ArgGroup {
    pub args: Vec<Expr>,
    /// The arguments that are written with the name of their parameter. [`crate::implied`] compares
    /// these with the declaration and takes them away.
    pub names: Vec<ArgName>,
    pub span: Span,
}

impl ArgGroup {
    pub fn new(args: Vec<Expr>, span: Span) -> ArgGroup {
        ArgGroup { args, names: Vec::new(), span }
    }
}

/// The name before an argument, `count = 3`, and which of the arguments that are written it is.
#[derive(Clone, Debug)]
pub struct ArgName {
    pub at: usize,
    pub name: Ident,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// A literal, already negated when written `-5`.
    Int(i64),
    Bool(bool),
    /// An identifier or a dotted path.
    Name(String),
    Type(u32),
    Hole,
    /// A string literal's bytes.
    Str(Rc<[u8]>),
    /// The sort `Own`.
    Own,
    Auto,
    /// `loop (vars) -> ret { body }`. `body` is a block.
    Loop {
        vars: Vec<LoopVar>,
        ret: Box<Expr>,
        ends: Rounds,
        body: Box<Expr>,
    },
    Continue {
        args: Vec<Expr>,
        /// As in [`ArgGroup`]: those of the variables of the loop.
        names: Vec<ArgName>,
    },
    Break {
        value: Box<Expr>,
    },
    /// `callee(a, b)(c)`: one or more argument lists.
    Call {
        callee: Box<Expr>,
        groups: Vec<ArgGroup>,
    },
    /// `a op b op c`, read from the left: `operands.len() == ops.len() + 1`, all ops of
    /// one [`Level`], and a single one when that is `Comparison`.
    Binary {
        ops: Vec<(BinOp, Span)>,
        operands: Vec<Expr>,
    },
    Neg {
        op_span: Span,
        operand: Box<Expr>,
    },
    /// `(ghost x: A) -> B` when `binder` is set, otherwise `A -> B`. A type `proc(x: A) -> B`
    /// is `(x: A) -> proc(B)`, a call of the name `proc`, which is not an identifier.
    Pi {
        binder: Option<(Mult, Ident)>,
        dom: Box<Expr>,
        cod: Box<Expr>,
    },
    /// `fn(x: A) => body`, or `proc(x: A) => body` when `is_proc`: its body may call procs.
    Lam {
        params: Vec<Param>,
        body: Box<Expr>,
        is_proc: bool,
    },
    Block(Block),
    Match(Box<Match>),
    If {
        cond: Box<Expr>,
        with_name: Option<Ident>,
        then_: Box<Expr>,
        else_: Box<Expr>,
    },
    /// A float literal by its bits, already negated when written `-5.0`.
    Float(u64),
    /// `scrut.field` where `scrut` is not a name: `x.field` is a `Name` until names are
    /// resolved.
    Field {
        scrut: Box<Expr>,
        field: Ident,
    },
    /// `a && b && c` when `and`, `a || b || c` otherwise: an operand is evaluated only when
    /// those before it do not decide the value. `operands.len() == ops.len() + 1`.
    Logic {
        and: bool,
        ops: Vec<Span>,
        operands: Vec<Expr>,
    },
    Not {
        op_span: Span,
        operand: Box<Expr>,
    },
    /// An argument that a call leaves out, or the type of a parameter of a lambda that has none.
    /// The kernel finds it ([`vow_core::Term::LeftOut`]).
    LeftOut,
    /// A list `[a, b]` in the value of a constant, as the call of the functions of `std/vec.vow` that make it.
    List(Box<Expr>),
    /// A builtin global, whatever the names in scope are.
    Global(&'static str),
    /// A condition of a `where`, which becomes a [`ExprKind::Holds`] or, when it is written as an
    /// equation, that equation ([`crate::implied`]).
    Condition(Box<Expr>),
    /// The condition `e` where a type is expected: `Eq(Bool, e, true)`.
    Holds(Box<Expr>),
    /// `base[index]`.
    At {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    /// `$"a {x} b"`: the literals and the values in order, first a literal.
    Text(Vec<Expr>),
    /// `body`, where each identifier is another name of the variable with the name beside it
    /// ([`crate::patterns`]).
    Rename {
        names: Vec<(Ident, String)>,
        body: Box<Expr>,
    },
    /// `value?`: the value of its success, and otherwise the function is left. `at` is the `?`.
    /// [`crate::hoist`] turns it into a match with the marked arms of [`vow_core::passing`].
    Try {
        value: Box<Expr>,
        at: Span,
    },
    /// `provide S { .. }, .. { body }`. [`crate::services`] turns it into a block before proc
    /// calls are hoisted; nothing after that meets one.
    Provide(Box<Provide>),
    /// A form that stands for others. [`crate::implied`] writes those in its place, with the names in
    /// scope at hand ([`crate::short`]); nothing after that meets one.
    Short(Box<Short>),
}

#[derive(Clone, Debug)]
pub enum Short {
    /// `value in lo..hi` and `value in ".."`; `at` is the `in`.
    In {
        value: Expr,
        at: Span,
        within: Within,
    },
    /// A match with nested patterns whose last arm is a name alone: a constructor, or a name for the value.
    Rest {
        m: Match,
        cases: Vec<Case>,
    },
    /// `value with { field = e, .. }`.
    With {
        value: Expr,
        fields: Vec<(Ident, Expr)>,
    },
    For(Box<For>),
}

/// `for var in over with carried where conditions { body }`.
#[derive(Clone, Debug)]
pub struct For {
    pub var: Ident,
    pub over: Over,
    /// The value that a round gives to the next one, and the loop at the end.
    pub carried: Option<LoopVar>,
    pub conditions: Vec<LoopVar>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum Over {
    Range {
        lo: Expr,
        hi: Expr,
        closed: bool,
    },
    /// The elements of a value.
    Each(Expr),
}

#[derive(Clone, Debug)]
pub enum Within {
    /// `lo..hi`, or `lo..=hi` when `closed`.
    Range { lo: Expr, hi: Expr, closed: bool },
    /// The bytes of a string.
    Bytes(Rc<[u8]>, Span),
}

impl Short {
    /// The expressions in it, in the order of the source.
    pub fn parts(&self) -> Vec<&Expr> {
        match self {
            Short::In { value, within: Within::Range { lo, hi, .. }, .. } => vec![value, lo, hi],
            Short::In { value, within: Within::Bytes(..), .. } => vec![value],
            Short::Rest { m, cases } => [&m.scrut].into_iter().chain(&m.returns).chain(cases.iter().map(|c| &c.body)).collect(),
            Short::For(f) => {
                let over = match &f.over {
                    Over::Range { lo, hi, .. } => vec![lo, hi],
                    Over::Each(of) => vec![of],
                };
                let vars = f.carried.iter().chain(&f.conditions).flat_map(|v| [&v.ty, &v.init]);
                over.into_iter().chain(vars).chain([&f.body]).collect()
            }
            Short::With { value, fields } => [value].into_iter().chain(fields.iter().map(|(_, e)| e)).collect(),
        }
    }
}

/// A service with its type arguments, in a `needs` or a `provide`.
#[derive(Clone, Debug)]
pub struct Need {
    pub name: Ident,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Provide {
    pub given: Vec<Given>,
    /// A block.
    pub body: Expr,
}

/// One service of a `provide` and what carries out its operations.
#[derive(Clone, Debug)]
pub struct Given {
    pub service: Need,
    pub by: By,
}

#[derive(Clone, Debug)]
pub enum By {
    /// `{ op(x, y) => body, .. }`.
    Ops(Vec<GivenOp>),
    /// `= m(a, ..)`: the operation `op(x, y)` is `m.op(a, .., x, y)`.
    Named(Ident, Vec<Expr>),
}

#[derive(Clone, Debug)]
pub struct GivenOp {
    pub name: Ident,
    pub params: Vec<Ident>,
    pub body: Expr,
    pub span: Span,
}

/// `name(params) -> ret = real`.
#[derive(Clone, Debug)]
pub struct Op {
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Expr,
    /// The proc that `main` gets for it.
    pub real: Option<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Box<Expr>,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let {
        ghost: bool,
        name: Ident,
        ty: Option<Expr>,
        val: Expr,
        span: Span,
    },
    Expr {
        expr: Expr,
        span: Span,
    },
    /// `par let x = f(..), y = g(..);`, at least two branches.
    Par {
        branches: Vec<Branch>,
        span: Span,
    },
    /// `spawn f(..);`
    Spawn {
        call: Expr,
        span: Span,
    },
}

/// One branch of a `par let`: `name: ty = val`.
#[derive(Clone, Debug)]
pub struct Branch {
    pub name: Ident,
    pub ty: Option<Expr>,
    pub val: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Match {
    /// `match ref x`: the fields are lent, and `x` stays whole.
    pub lent: bool,
    pub scrut: Expr,
    pub as_name: Option<Ident>,
    pub with_name: Option<Ident>,
    pub returns: Option<Expr>,
    pub arms: Vec<Arm>,
}

#[derive(Clone, Debug)]
pub struct Arm {
    /// The bare constructor name, `true` or `false`, [`crate::patterns::REST`] or
    /// [`crate::patterns::REST_IF_ANY`]. With one of these two a binder is the whole value.
    pub ctor: Ident,
    pub binders: Vec<Ident>,
    pub body: Expr,
    pub span: Span,
}

/// What a `loop` says about how often it goes round.
#[derive(Clone, Debug)]
pub enum Rounds {
    Unsaid,
    /// `ends by m`.
    By(Box<Expr>),
    Forever,
}

impl Rounds {
    pub fn measure(&self) -> Option<&Expr> {
        match self {
            Rounds::By(m) => Some(m),
            Rounds::Unsaid | Rounds::Forever => None,
        }
    }

    pub fn measure_mut(&mut self) -> Option<&mut Expr> {
        match self {
            Rounds::By(m) => Some(m),
            Rounds::Unsaid | Rounds::Forever => None,
        }
    }
}

/// `ghost? name: ty = init`.
#[derive(Clone, Debug)]
pub struct LoopVar {
    /// `Ghost`, `Many`, or `Ref` for one that is a view.
    pub mult: Mult,
    pub name: Ident,
    pub ty: Expr,
    pub init: Expr,
    pub span: Span,
}

/// A parameter or a field. `mult` is `Ghost`, `Many` or `Ref`; the parser accepts `Ref`
/// only where section 3 allows it. The conditions of a `where` are the last ones: ghost, with a
/// type [`ExprKind::Condition`], and named `_` unless they have a name.
#[derive(Clone, Debug)]
pub struct Param {
    pub mult: Mult,
    pub name: Ident,
    pub ty: Expr,
    /// `by std.Ord.le`: the function whose instance a call takes that leaves the argument out ([`crate::by`]).
    pub by: Option<Ident>,
    pub span: Span,
}

/// The `ref` of `-> ref T`, or `ref(a, b)` with the parameters that the result is a part of.
#[derive(Clone, Debug)]
pub struct Lends {
    pub of: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Ctor {
    pub name: Ident,
    pub fields: Vec<Param>,
    pub span: Span,
}

/// `@name(args)`: something that a `derive` reads.
#[derive(Clone, Debug)]
pub struct Attr {
    pub on: Place,
    pub name: Ident,
    /// Nobody looks names up in these, or checks them.
    pub args: Vec<Expr>,
    pub span: Span,
}

/// What an [`Attr`] stands behind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Type,
    Ctor(usize),
    /// Of this constructor, this field.
    Field(usize, usize),
}

/// The condition after the `where` of something that has only one: of the constructor with the
/// fields or the operation with the parameters `params`, as the parser gives them.
pub fn condition(params: &[Param]) -> Option<&Param> {
    params.last().filter(|p| matches!(p.ty.kind, ExprKind::Condition(_)))
}

#[derive(Clone, Debug)]
pub enum Decl {
    Data {
        name: Ident,
        params: Vec<Param>,
        sort: Sort,
        ctors: Vec<Ctor>,
        /// `type T = base where ..`, with the constructor `of` and its field `self`.
        refines: bool,
        /// The words of `derive (..)`: one of `derive::WORDS`, or the name of a function.
        derives: Vec<Ident>,
        attrs: Vec<Attr>,
        span: Span,
    },
    Fn {
        kind: FnKind,
        name: Ident,
        params: Vec<Param>,
        ret: Expr,
        lends: Option<Lends>,
        /// `decreases m` of a `fn`, or the `m` of `ends by m` of a `proc`.
        decreases: Option<Expr>,
        /// `ends` or `forever`, only of a `proc`.
        ends: vow_core::Ends,
        body: Expr,
        export: bool,
        /// `compile fn`.
        compile: bool,
        /// The services after `needs`; the parser accepts them only on a `proc`.
        needs: Vec<Need>,
        /// `const NAME: ret = body;`: a `fn` without parameters that is used without `()`.
        constant: bool,
        span: Span,
    },
    /// `builtin fn`, `builtin proc` or `extern proc`. A builtin's span starts at the
    /// keyword `builtin`.
    Extern {
        kind: FnKind,
        name: Ident,
        params: Vec<Param>,
        ret: Expr,
        lends: Option<Lends>,
        link: Link,
        span: Span,
    },
    /// `builtin type`; the span starts at the keyword `builtin`.
    TypeConst {
        name: Ident,
        params: Vec<Param>,
        sort: Sort,
        span: Span,
    },
    Axiom {
        name: Ident,
        ty: Expr,
        span: Span,
    },
    /// `service name(params) { ops }`: at least one operation.
    Service {
        name: Ident,
        params: Vec<Param>,
        ops: Vec<Op>,
        span: Span,
    },
    /// `interface name(params) where .. { members }`.
    Interface {
        name: Ident,
        params: Vec<Param>,
        /// `where T: I`, as the parser gives conditions.
        bounds: Vec<Param>,
        members: Vec<Member>,
        span: Span,
    },
    /// `instance interface(of(params)) where .. { members }`.
    Instance(Box<Instance>),
    /// `extern "C" ..`, which [`crate::foreign`] turns into ordinary declarations.
    Foreign {
        name: Ident,
        what: crate::foreign::Declared,
        span: Span,
    },
}

/// `fn name(params) -> ret;` or `law name(params) -> ret;` in an interface, or with a body, which
/// an instance without this member gets. The conditions are the last parameters.
#[derive(Clone, Debug)]
pub struct Member {
    pub law: bool,
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Expr,
    pub body: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub interface: Ident,
    /// The type, and the parameters that it is applied to.
    pub of: Ident,
    pub params: Vec<Param>,
    pub bounds: Vec<Param>,
    /// The word of `by derive`, instead of members.
    pub derive: Option<Ident>,
    pub members: Vec<Written>,
    pub span: Span,
}

/// `fn name(params) { body }` or `law name(params) { body }` in an instance.
#[derive(Clone, Debug)]
pub struct Written {
    pub law: bool,
    pub name: Ident,
    pub params: Vec<Ident>,
    pub decreases: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

impl Decl {
    pub fn span(&self) -> Span {
        match self {
            Decl::Data { span, .. }
            | Decl::Fn { span, .. }
            | Decl::Extern { span, .. }
            | Decl::TypeConst { span, .. }
            | Decl::Axiom { span, .. }
            | Decl::Interface { span, .. }
            | Decl::Service { span, .. }
            | Decl::Foreign { span, .. } => *span,
            Decl::Instance(i) => i.span,
        }
    }
}
