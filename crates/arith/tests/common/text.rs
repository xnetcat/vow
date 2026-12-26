//! Problems written as text, one per line: the goal and then the facts, in prefix notation
//! with `x0`, `x1`, .. for the unknowns and `f0`, .. for the flags. `(le x0 (+ x1 1))` is
//! `x0 <= x1 + 1` and `(!eq x0 0)` is `x0 != 0`.

use super::*;

pub fn write(hyps: &[Fact], goal: &Fact) -> String {
    let mut o = String::new();
    write_fact(goal, &mut o);
    for h in hyps {
        o.push(' ');
        write_fact(h, &mut o);
    }
    o
}

fn write_fact(f: &Fact, o: &mut String) {
    let rel = match f.rel {
        Rel::Eq => "eq",
        Rel::Lt => "lt",
        Rel::Le => "le",
        Rel::Fits(Exact::Add) => "add_fits",
        Rel::Fits(Exact::Sub) => "sub_fits",
        Rel::Fits(Exact::Mul) => "mul_fits",
    };
    *o += &format!("({}{rel} ", if f.holds { "" } else { "!" });
    write_expr(&f.lhs, o);
    o.push(' ');
    write_expr(&f.rhs, o);
    o.push(')');
}

fn write_expr(e: &Expr, o: &mut String) {
    let name = match e {
        Expr::Const(v) => return *o += &v.to_string(),
        Expr::Atom(v) => return *o += &format!("x{v}"),
        Expr::Flag(v) => return *o += &format!("f{v}"),
        Expr::Add(..) => "+",
        Expr::Sub(..) => "-",
        Expr::Mul(..) => "*",
        Expr::Div(..) => "/",
        Expr::Rem(..) => "%",
        Expr::And(..) => "and",
        Expr::Or(..) => "or",
        Expr::Xor(..) => "xor",
        Expr::Shl(..) => "shl",
        Expr::ShrU(..) => "shru",
        Expr::ShrS(..) => "shrs",
        Expr::If(c, x, y) => {
            *o += "(if ";
            write_fact(c, o);
            for e in [x, y] {
                o.push(' ');
                write_expr(e, o);
            }
            return o.push(')');
        }
    };
    *o += &format!("({name}");
    for x in operands(e) {
        o.push(' ');
        write_expr(x, o);
    }
    o.push(')');
}

struct Reader<'t> {
    words: std::iter::Peekable<std::vec::IntoIter<&'t str>>,
}

/// The facts and the goal of a line that [`write`] wrote.
pub fn read(line: &str) -> (Vec<Fact>, Fact) {
    let mut words = Vec::new();
    let mut rest = line.trim();
    while let Some(first) = rest.chars().next() {
        let n = if matches!(first, '(' | ')') { 1 } else { rest.find([' ', '(', ')']).unwrap_or(rest.len()) };
        let (word, more) = rest.split_at(n);
        words.push(word);
        rest = more.trim_start();
    }
    let mut r = Reader { words: words.into_iter().peekable() };
    let goal = r.fact();
    let mut hyps = Vec::new();
    while r.words.peek().is_some() {
        hyps.push(r.fact());
    }
    (hyps, goal)
}

impl Reader<'_> {
    fn next(&mut self) -> &str {
        self.words.next().expect("the line ends too early")
    }

    fn close(&mut self) {
        assert_eq!(self.next(), ")");
    }

    fn fact(&mut self) -> Fact {
        assert_eq!(self.next(), "(");
        let word = self.next().to_string();
        let rel = match word.trim_start_matches('!') {
            "eq" => Rel::Eq,
            "lt" => Rel::Lt,
            "le" => Rel::Le,
            "add_fits" => Rel::Fits(Exact::Add),
            "sub_fits" => Rel::Fits(Exact::Sub),
            "mul_fits" => Rel::Fits(Exact::Mul),
            w => panic!("not a relation: {w}"),
        };
        let (lhs, rhs) = (self.expr(), self.expr());
        self.close();
        Fact { rel, lhs, rhs, holds: !word.starts_with('!') }
    }

    fn expr(&mut self) -> Expr {
        let word = self.next().to_string();
        if word != "(" {
            return match (word.strip_prefix('x'), word.strip_prefix('f')) {
                (Some(v), _) => a(v.parse().expect("an unknown")),
                (_, Some(v)) => flag(v.parse().expect("a flag")),
                _ => c(word.parse().expect("a literal")),
            };
        }
        let op = self.next().to_string();
        if op == "if" {
            let (f, x, y) = (self.fact(), self.expr(), self.expr());
            self.close();
            return ite(f, x, y);
        }
        let (x, y) = (self.expr(), self.expr());
        self.close();
        match op.as_str() {
            "+" => add(x, y),
            "-" => sub(x, y),
            "*" => mul(x, y),
            "/" => div(x, y),
            "%" => rem(x, y),
            "and" => and(x, y),
            "or" => or(x, y),
            "xor" => xor(x, y),
            "shl" => shl(x, y),
            "shru" => shr_u(x, y),
            "shrs" => shr_s(x, y),
            w => panic!("not an operation: {w}"),
        }
    }
}
