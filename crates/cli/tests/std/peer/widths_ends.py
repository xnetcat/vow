# Writes ../widths_ends.vow: quotients, rests and products at the ends of the numbers, as Python calculates them.
#   python3 crates/cli/tests/std/peer/widths_ends.py > crates/cli/tests/std/widths_ends.vow
#   vow fmt crates/cli/tests/std/widths_ends.vow
B, M = 1 << 32, 1 << 63
LEAST, MOST = -M, M - 1


def cut(n, d):
    """The quotient, cut toward zero, and the rest."""
    q = abs(n) // abs(d) * (1 if (n < 0) == (d < 0) else -1)
    return q, n - q * d


above = [M - 1, M, M + 1, M + B - 1, M + B, 3 * (M >> 1), 2 * M - B - 1, 2 * M - B, 2 * M - 3, 2 * M - 2, 2 * M - 1]
by = [1, 2, 3, *range(B - 2, B + 3), *range(M - 2, M + 3), *range(2 * M - 3, 2 * M)]
quotients = [(a, b, a // b, a % b) for a in above for b in by]
products = []
for a in (LEAST, -7, -1, 1, 7, MOST):
    for b in (LEAST, -B - 1, -1, 1, B + 1, MOST):
        for d in (LEAST, -10, -1, 1, 10, MOST):
            q, r = cut(a * b, d)
            products.append((a, b, d, a * b, q, r, q if LEAST <= q <= MOST else "none"))


def table(name, rows):
    lines = [" ".join(map(str, r)) + "\\n" for r in rows]
    parts, now = [], ""
    for line in lines:
        if len(now) + len(line) > 3000:
            parts, now = parts + [now], ""
        now += line
    for i, part in enumerate(parts + [now]):
        yield f'fn {name}{i}() -> Str {{\n  "{part}"\n}}\n'


q, p = list(table("quotients", quotients)), list(table("products", products))
print("""// Made by `peer/widths_ends.py`: `u64.div` and `u64.rem` for dividends from 2^63 - 1 on, `i128.mul`, `i128.div_rem` and `i128.mul_div` for each
// combination of signs with the ends of `i64`, with what Python calculates.
import "std/i128.vow";
import "std/option.vow";
import "std/text.vow";
import "std/u64.vow";
import "std/vec.vow";

fn number(ref s: Str) -> i64 { option.or(text.parse_i64(s), 0) }

fn large(ref s: Str) -> u64 { match u64.parse(s) { some(x) => x, none => u64.of(0) } }

fn joined(s: Str, more: Str) -> Str {
  let s = Str.push(s, ' ');
  let r = Str.concat(s, more);
  let _ = Str.drop(more);
  r
}

// `a b a/b a%b`
fn quotient(ref a: Str, ref b: Str) -> Str {
  let x = large(a);
  let y = large(b);
  if y.bits != 0 {
    joined(joined(joined(u64.show(x), u64.show(y)), u64.show(u64.div(x, y))), u64.show(u64.rem(x, y)))
  } else {
    "a divisor of 0"
  }
}

// `a b d a*b a*b/d a*b%d` and the quotient again, if it is an `i64`.
fn product(ref a: Str, ref b: Str, ref c: Str) -> Str {
  let x = number(a);
  let y = number(b);
  let d = number(c);
  if d != 0 {
    let p = i128.mul(x, y);
    let parts(q, r) = i128.div_rem(p, d);
    let s = joined(joined(Str.from_i64(x), Str.from_i64(y)), Str.from_i64(d));
    let s = joined(joined(joined(s, i128.show(p)), i128.show(q)), Str.from_i64(r));
    joined(s, match i128.mul_div(x, y, d) { some(m) => Str.from_i64(m), none => "none" })
  } else {
    "a divisor of 0"
  }
}

// How many lines there are, or a negative number if one is not what is calculated here.
proc agree(table: Str) -> i64 {
  let lines = text.to_vec(text.lines(table));
  Str.drop(table);
  let n = for i in 0..vec.len(lines) with n: i64 = 0 {
    let words = text.to_vec(text.words(lines[i]));
    let k = vec.len(words);
    let is = if k == 4 { quotient(words[0], words[1]) } else if k == 7 { product(words[0], words[1], words[2]) } else { "" };
    let good = Str.eq(is, lines[i]);
    if !good { print_line($"{is} is not {lines[i]}"); }
    Str.drop(is);
    vec.free_all(words, Str.drop);
    if good { n + 1 } else { n - 1000000 }
  };
  vec.free_all(lines, Str.drop);
  n
}
""")
print("\n".join(q + p))
print(f"proc test.quotients_of_u64() -> Bool {{ {' + '.join(f'agree(quotients{i}())' for i in range(len(q)))} == {len(quotients)} }}\n")
print(f"proc test.products_and_quotients_of_i128() -> Bool {{ {' + '.join(f'agree(products{i}())' for i in range(len(p)))} == {len(products)} }}")
