//! What to write instead of something that other languages have and Vow has not. Programs are
//! written by agents who know those languages, so these are the parse errors they meet first,
//! and a list of the tokens allowed at the place says little about them.

use crate::lexer::{Tok, Token};

/// How far back the start of the statement with an error is searched.
const BACK: usize = 60;

const LOOP: &str = "hint: the loops are `for i in 0..n { .. }`, `for x in v { .. }` and `loop (i: i64 = 0) -> T { if i < n { continue(i + 1) } else { break(x) } }`; what changes from one round to the next is a loop variable, in a `for` the one after `with`";
const CHANGE: &str =
    "hint: a variable never changes: `let x = ..;` makes a new one with the same name, and a loop gets new values with `continue(..)`";
const BLOCK_VALUE: &str = "hint: the last expression of a block is its value, without `;` after it; there is no `return`";
const TYPE_DECL: &str = "hint: a type lists its constructors: `type Point { at(x: i64, y: i64) }`, `type Colour { red, green }`";
const FUNCTION: &str = "hint: `fn name(a: T) -> R { .. }`, or `proc` when it has effects or a loop; a constant is `const LIMIT: i64 = 100;`, a lemma a `fn` that returns a proof";
const CONSTANT: &str = "hint: `const LIMIT: i64 = 100;`, with its type; a table is `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`";
const MODIFIER: &str = "hint: `ref` and `ghost` stand before the name: `ref a: T`, `ghost h: T`";

/// What to write instead at the token `at`, where the parser expected `expected`.
pub(crate) fn instead(toks: &[Token], at: usize, expected: &str) -> Option<&'static str> {
    let tok = |i: usize| toks.get(i).map(|t| &t.tok);
    let word = |i: usize| match tok(i) {
        Some(Tok::Ident(n)) => n.as_str(),
        _ => "",
    };
    let before = |n: usize| at.checked_sub(n).and_then(tok);
    let here = tok(at)?;
    if expected.starts_with("a declaration") {
        return match (here, word(at)) {
            (_, "struct" | "enum" | "data" | "class" | "record" | "union") => Some(TYPE_DECL),
            (_, "use" | "from" | "include" | "require" | "using" | "module") => {
                Some("hint: `import \"std/vec.vow\";`, at the top of the file")
            }
            (Tok::Let | Tok::Ghost, _) => Some(FUNCTION),
            (_, "def" | "func" | "function" | "fun" | "var" | "pub" | "public" | "static" | "lemma" | "theorem" | "async") => {
                Some(FUNCTION)
            }
            (_, "const" | "let") => Some(CONSTANT),
            _ => None,
        };
    }
    match (here, before(1)) {
        (Tok::Ref | Tok::Ghost, Some(Tok::Colon)) => return Some(MODIFIER),
        (Tok::Ref, Some(Tok::LParen | Tok::Comma)) if expected == "an expression" => {
            return Some("hint: a call says nothing about lending: `Str.len(s)`; the declaration of the function has the `ref`")
        }
        (Tok::Colon, _) if tok(at + 1) == Some(&Tok::Colon) => return Some("hint: a dot joins the parts of a name: `i64.div`, `Point.at`"),
        (Tok::Lt, Some(Tok::Lt)) => return Some("hint: `i64.shl(a, n)` shifts to the left"),
        (Tok::Gt, Some(Tok::Gt)) => {
            return Some("hint: `i64.shr_s(a, n)` shifts to the right and keeps the sign, `i64.shr_u(a, n)` does not")
        }
        (Tok::RParen, Some(Tok::LParen)) if expected.ends_with("a pattern") => {
            return Some("hint: the arm of a constructor without fields is its name alone: `nil => ..`")
        }
        (Tok::RParen, Some(Tok::LParen)) => return Some("hint: the type of nothing is `Unit`, its value `Unit.unit`"),
        _ => {}
    }
    if expected == "`else`" {
        return Some("hint: `else if`");
    }
    match here {
        Tok::Lt if expected == "`(`" => return Some("hint: a type is a parameter like any other: `fn f(ghost T: Type, x: T) -> T`"),
        Tok::LBrace if expected == "`->`" => return Some("hint: a `fn` has a result type, `fn f(..) -> T { .. }`; only a `proc` may give nothing"),
        Tok::DotDot => return Some("hint: a range stands after `in`: `for i in 0..n { .. }`, or the test `i in 0..n`"),
        Tok::Comma if expected == "`)`" => return Some("hint: there are no tuples; declare a type such as `type Pair { pair(a: i64, b: i64) }`"),
        Tok::Colon if expected == "`,` or `}`" => return Some(TYPE_DECL),
        Tok::Colon if expected == "`,` or `)`" => return Some("hint: an argument with the name of its parameter is `name = value`"),
        Tok::Arrow if expected.contains("`=>`") => return Some("hint: an arm is `pattern => value`"),
        Tok::If if expected.contains("`=>`") => return Some("hint: a pattern has no condition; test it with `if` in the arm"),
        Tok::FatArrow if expected.starts_with("`->`") => return Some("hint: a function value is `fn(x: A) => e`, or `proc(x: A) => e` when it has effects"),
        Tok::Ident(n) if n == "where" => return Some("hint: `where 0 < n` stands after the result type of a `fn`, a `proc` or a `loop`, or after the fields of a constructor"),
        Tok::Ident(n) if matches!(n.as_str(), "requires" | "ensures") => {
            return Some("hint: a condition on the arguments stands after the result type, `-> i64 where 0 < n`; one on the result is a lemma, a `fn` that returns a proof")
        }
        _ => {}
    }
    // Inside a statement: its first word tells what it was meant to be.
    let from = (at.saturating_sub(BACK)..at).rev().find(|&i| matches!(tok(i), Some(Tok::Semi | Tok::LBrace | Tok::RBrace | Tok::FatArrow)));
    let first = from.map_or(0, |i| i + 1);
    if (tok(first), here, expected) == (Some(&Tok::Let), &Tok::Else, "`;`") {
        return Some("hint: before `else` stands a constructor, not a variable: `let ok(x) = e else { .. };`, and `let ok() = e else { .. };` when it has no fields");
    }
    match (word(first), here) {
        ("const", _) if expected == "`;`" => return Some("hint: a `;` ends the value of a constant"),
        // In a declaration, and not in a statement that is meant to be one.
        ("const", _) if at > first + 1 => {}
        ("while" | "for", _) => return Some(LOOP),
        ("return", _) => return Some(BLOCK_VALUE),
        ("var" | "const" | "mut" | "assert", _) if first < at => {
            return Some(if word(first) == "assert" {
                "hint: `ghost let _: Eq(Bool, c, true) = auto;` makes the compiler prove `c`"
            } else {
                CHANGE
            })
        }
        (n, Tok::Assign) if !n.is_empty() => return Some(CHANGE),
        _ => {}
    }
    match (here, word(at), before(1)) {
        (_, "and" | "or", _) => Some("hint: `&&` is \"and\", `||` is \"or\""),
        (_, _, Some(Tok::Ident(n))) if n == "not" => Some("hint: `!a` is \"not\""),
        (_, _, Some(Tok::Ident(n))) if n == "mut" && before(2) == Some(&Tok::Let) => Some(CHANGE),
        (Tok::LBrace, _, Some(Tok::Ident(_))) => Some("hint: a constructor makes a value, with its arguments in order: `Point.at(1, 2)`"),
        _ => None,
    }
}

/// What to write instead of the character `c`, after a message about it.
pub(crate) fn instead_of_char(c: char) -> &'static str {
    match c {
        '&' => "; `&&` is \"and\" on `Bool`, `i64.and(a, b)` the bits of two numbers",
        '|' => "; `||` is \"or\" on `Bool`, `i64.or(a, b)` the bits of two numbers, `fn(x: A) => e` a function value",
        '/' => "; `i64.div(a, b)` is the quotient, `/.` divides `f64`s, and `//` starts a comment",
        '%' => "; `i64.rem(a, b)` is the remainder",
        '^' => "; `i64.xor(a, b)` is the exclusive or",
        '~' => "; `i64.xor(a, -1)` flips the bits of a number",
        '$' => "; a text with values is `$\"n is {n}\"`",
        '#' => "; `//` starts a comment",
        _ => "",
    }
}

/// What to write instead of the unknown name `name`.
pub(crate) fn instead_of_name(name: &str) -> Option<&'static str> {
    Some(match name {
        "int" | "Int" | "integer" | "i8" | "i16" | "i32" | "u8" | "u16" | "u32" | "u64" | "usize" | "isize" | "number" | "nat" | "Nat" | "byte" | "char" => {
            "hint: the type of numbers is `i64`"
        }
        "f32" => "hint: `f32` is a type of the library: `import \"std/f32.vow\";`",
        "float" | "double" | "Float" => "hint: the type of floating-point numbers is `f64`",
        "string" | "String" | "str" => "hint: the type of strings is `Str`",
        "void" | "unit" | "None" | "null" | "nil" => "hint: the type of nothing is `Unit`, its value `Unit.unit`; a value that may be missing is an `option.Option(T)` of std/option.vow",
        "Vec" | "Vector" | "List" | "list" | "array" | "vector" => "hint: a list that grows is a `vec.Vec(T)` of std/vec.vow; one of fixed length an `Array(T, n)`",
        "Map" | "HashMap" | "Dict" | "dict" | "map" => "hint: a map from strings is a `map.Map(V)` of std/map.vow, one from numbers an `intmap.Map(V)` of std/intmap.vow",
        "Option" | "Maybe" | "Some" | "some" | "none" => "hint: a value that may be missing is an `option.Option(T)` of std/option.vow, with the constructors `option.Option.some(T, x)` and `option.Option.none(T)`",
        "println" | "printf" | "puts" | "print" => "hint: `print(x)` writes one text, number or other value that has a text, as in `print($\"{a}, {b}\")`, and `print_line(x)` a line feed after it",
        "assert" => "hint: `ghost let _: Eq(Bool, c, true) = auto;` makes the compiler prove `c`",
        "not" => "hint: `!a` is \"not\"",
        _ => return None,
    })
}
