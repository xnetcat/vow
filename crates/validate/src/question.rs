//! Questions about two integers: whether two of them are the same one, asked in different ways, and for which numbers the
//! answer is yes.

use crate::machine::{Kind, Token, Tokens};
use crate::{Arg, Is, Test};

/// Of two words `a is b`, or with `true` of the bits that both have whether `is` holds between them and 0.
pub(crate) type Question = (bool, Token, Token, Is);

/// The same question in one form for all ways to ask it.
///
/// Two words that are the same, or constants, may be so on this way only, and then it depends on the way of asking which
/// form comes out. Those are the questions that [`answer`] has an answer for.
pub(crate) fn plain(tokens: &mut Tokens, (mut and, mut a, mut b, mut is): Question) -> Question {
    let zero = tokens.of(Kind::Const(0));
    let top = tokens.of(Kind::Const(1 << 63));
    let constant = |t: Token| matches!(tokens.kind(t), Kind::Const(_));
    if constant(a) && !constant(b) || !constant(a) && !constant(b) && a > b {
        (a, b) = (b, a);
        is = if and { is } else { is.turned() };
    }
    if and && a == b {
        // All bits of one word.
        (and, b) = (false, zero);
    } else if and && b == top && matches!(is, Is::Same | Is::Different) {
        (and, b, is) = (false, zero, if is == Is::Same { Is::MoreOrSame } else { Is::Less });
    }
    if and {
        is = match is {
            Is::BelowOrSame => Is::Same,
            Is::Above => Is::Different,
            other => other,
        };
        return (and, a, b, is);
    }
    // `x <= 4` is `x < 5`, and without a sign `x < 1` is `x == 0`.
    if let Kind::Const(k) = tokens.kind(b) {
        let next = match is {
            Is::LessOrSame if k != i64::MAX as u64 => Some((Is::Less, k.wrapping_add(1))),
            Is::More if k != i64::MAX as u64 => Some((Is::MoreOrSame, k.wrapping_add(1))),
            Is::BelowOrSame if k != u64::MAX => Some((Is::Below, k + 1)),
            Is::Above if k != u64::MAX => Some((Is::AboveOrSame, k + 1)),
            _ => None,
        };
        let (now, k) = next.unwrap_or((is, k));
        let (now, k) = match (now, k) {
            (Is::Below, 1) => (Is::Same, 0),
            (Is::AboveOrSame, 1) => (Is::Different, 0),
            same => same,
        };
        (is, b) = (now, tokens.of(Kind::Const(k)));
    }
    (and, a, b, is)
}

/// The answer, if the words tell it on this way through the program.
fn answer(tokens: &Tokens, (and, a, b, is): Question) -> Option<bool> {
    let constant = |t: Token| if let Kind::Const(k) = tokens.kind(t) { Some(k) } else { None };
    match (constant(a), constant(b)) {
        (Some(x), Some(y)) if and => Some(is.holds(x & y, 0)),
        (Some(0), _) | (_, Some(0)) if and => Some(is.holds(0, 0)),
        (Some(x), Some(y)) => Some(is.holds(x, y)),
        _ if a == b && !and => Some(is.holds(0, 0)),
        _ => None,
    }
}

/// Whether `have` is the question `want`, or (`false`) its opposite. `None`: it is another one.
///
/// If both have an answer already, that decides: a program that asks another question on other ways is found on those.
pub(crate) fn same(tokens: &mut Tokens, have: Question, want: Question) -> Option<bool> {
    if let (Some(x), Some(y)) = (answer(tokens, have), answer(tokens, want)) {
        return Some(x == y);
    }
    let (have, want) = (plain(tokens, have), plain(tokens, want));
    let words = |q: Question| (q.0, q.1, q.2);
    match have.3 {
        _ if words(have) != words(want) => None,
        is if is == want.3 => Some(true),
        is if is == want.3.not() => Some(false),
        _ => None,
    }
}

impl Test {
    /// Whether it holds between the first two of `args`, if these are constants.
    pub(crate) fn settled(self, args: &[Arg]) -> Option<bool> {
        match args {
            [Arg::Const(a), Arg::Const(b), ..] if self.and => Some(self.is.holds(a & b, 0)),
            [Arg::Const(a), Arg::Const(b), ..] => Some(self.is.holds(*a, *b)),
            _ => None,
        }
    }
}

impl Is {
    pub(crate) fn holds(self, x: u64, y: u64) -> bool {
        let (i, j) = (x as i64, y as i64);
        match self {
            Is::Same => x == y,
            Is::Different => x != y,
            Is::Less => i < j,
            Is::LessOrSame => i <= j,
            Is::More => i > j,
            Is::MoreOrSame => i >= j,
            Is::Below => x < y,
            Is::BelowOrSame => x <= y,
            Is::Above => x > y,
            Is::AboveOrSame => x >= y,
        }
    }
}

/// Some of the numbers of 64 bits, without a sign: ranges in order, each with its last number, and a gap between any two.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Numbers(Vec<(u64, u64)>);

impl Numbers {
    pub(crate) fn between(first: u64, last: u64) -> Numbers {
        Numbers(vec![(first, last)])
    }

    /// Those for which `x is k` holds.
    pub(crate) fn that(is: Is, k: u64) -> Numbers {
        const TOP: u64 = 1 << 63;
        // The numbers in the order of the question: those with a sign begin at the lowest one.
        let signed = matches!(is, Is::Less | Is::LessOrSame | Is::More | Is::MoreOrSame);
        let turn = if signed { TOP } else { 0 };
        let at = k ^ turn;
        let ranges = match is {
            Is::Same => vec![(at, at)],
            Is::Different => {
                [at.checked_sub(1).map(|to| (0, to)), at.checked_add(1).map(|from| (from, u64::MAX))].into_iter().flatten().collect()
            }
            Is::Less | Is::Below => at.checked_sub(1).map(|to| (0, to)).into_iter().collect(),
            Is::LessOrSame | Is::BelowOrSame => vec![(0, at)],
            Is::More | Is::Above => at.checked_add(1).map(|from| (from, u64::MAX)).into_iter().collect(),
            Is::MoreOrSame | Is::AboveOrSame => vec![(at, u64::MAX)],
        };
        let mut all = Numbers::default();
        for (from, to) in ranges {
            // On either side of the place where the sign changes.
            for (low, high) in [(0, TOP - 1), (TOP, u64::MAX)] {
                let (from, to) = (from.max(low), to.min(high));
                if from <= to {
                    all.0.push((from ^ turn, to ^ turn));
                }
            }
        }
        all.order();
        all
    }

    /// Puts the ranges in order, and joins those without a gap.
    fn order(&mut self) {
        self.0.sort_unstable();
        self.0.dedup_by(|next, last| {
            let joins = last.1.checked_add(1).is_none_or(|behind| next.0 <= behind);
            if joins {
                last.1 = last.1.max(next.1);
            }
            joins
        });
    }

    pub(crate) fn and(&self, other: &Numbers) -> Numbers {
        let both = |x: &(u64, u64), y: &(u64, u64)| Some((x.0.max(y.0), x.1.min(y.1))).filter(|r| r.0 <= r.1);
        let mut all = Numbers(self.0.iter().flat_map(|x| other.0.iter().filter_map(move |y| both(x, y))).collect());
        all.order();
        all
    }

    pub(crate) fn or(&mut self, other: Numbers) {
        self.0.extend(other.0);
        self.order();
    }

    /// Whether any of them is from `first` to `last`.
    pub(crate) fn any(&self, first: u64, last: u64) -> bool {
        self.0.iter().any(|r| r.0 <= last && first <= r.1)
    }
}
