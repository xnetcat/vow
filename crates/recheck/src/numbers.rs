//! Facts about numbers, as `facts.rs` reads them from terms. They are what the reader of certificates decides about, and
//! what the solver is asked, in its own words ([`Fact::asked`]).

/// A number of 64 bits.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Number {
    Const(i64),
    /// An unknown. Equal numbers are the same one.
    Unknown(u32),
    /// An unknown truth value: 1 for true and 0 for false. Counted apart from [`Number::Unknown`].
    Flag(u32),
    /// An operation of the language (LANGUAGE.md 5.2). It wraps.
    Op(Op, Box<Number>, Box<Number>),
    /// The first if the fact holds, else the second.
    If(Box<Fact>, Box<Number>, Box<Number>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    /// Truncating toward 0. What it is by 0 is not known, but for that the two numbers determine it.
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    /// To the right, filling with zeros.
    ShrU,
    /// To the right, filling with copies of the sign.
    ShrS,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rel {
    Eq,
    Lt,
    Le,
    /// The operation gives a number of 64 bits over the whole numbers.
    Fits(Op),
}

/// `lhs rel rhs` when `holds`, else that this is not so.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fact {
    pub rel: Rel,
    pub lhs: Number,
    pub rhs: Number,
    pub holds: bool,
}

impl Number {
    fn asked(&self) -> vow_arith::Expr {
        use vow_arith::Expr;
        match self {
            Number::Const(c) => Expr::Const(*c),
            Number::Unknown(a) => Expr::Atom(*a),
            Number::Flag(a) => Expr::Flag(*a),
            Number::Op(op, a, b) => {
                let (a, b) = (Box::new(a.asked()), Box::new(b.asked()));
                match op {
                    Op::Add => Expr::Add(a, b),
                    Op::Sub => Expr::Sub(a, b),
                    Op::Mul => Expr::Mul(a, b),
                    Op::Div => Expr::Div(a, b),
                    Op::Rem => Expr::Rem(a, b),
                    Op::And => Expr::And(a, b),
                    Op::Or => Expr::Or(a, b),
                    Op::Xor => Expr::Xor(a, b),
                    Op::Shl => Expr::Shl(a, b),
                    Op::ShrU => Expr::ShrU(a, b),
                    Op::ShrS => Expr::ShrS(a, b),
                }
            }
            Number::If(c, a, b) => Expr::If(Box::new(c.asked()), Box::new(a.asked()), Box::new(b.asked())),
        }
    }
}

impl Number {
    fn parts(&self) -> u64 {
        match self {
            Number::Const(_) | Number::Unknown(_) | Number::Flag(_) => 1,
            Number::Op(_, a, b) => 1 + a.parts() + b.parts(),
            Number::If(c, a, b) => c.parts() + a.parts() + b.parts(),
        }
    }
}

impl Fact {
    /// How many parts it is written with.
    pub(crate) fn parts(&self) -> u64 {
        1 + self.lhs.parts() + self.rhs.parts()
    }

    /// The fact in the words of the solver.
    pub fn asked(&self) -> vow_arith::Fact {
        let rel = match self.rel {
            Rel::Eq => vow_arith::Rel::Eq,
            Rel::Lt => vow_arith::Rel::Lt,
            Rel::Le => vow_arith::Rel::Le,
            Rel::Fits(Op::Sub) => vow_arith::Rel::Fits(vow_arith::Exact::Sub),
            Rel::Fits(Op::Mul) => vow_arith::Rel::Fits(vow_arith::Exact::Mul),
            Rel::Fits(_) => vow_arith::Rel::Fits(vow_arith::Exact::Add),
        };
        vow_arith::Fact { rel, lhs: self.lhs.asked(), rhs: self.rhs.asked(), holds: self.holds }
    }
}
