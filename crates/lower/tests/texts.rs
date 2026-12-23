//! `std/text.vow` where it looks at eight bytes at once: searching, comparing and sorting
//! pseudo-random strings of few different bytes, compared with Rust. The bytes are those
//! that such tests get wrong: 0, 1, those with the high bit and their neighbours. Everything
//! runs on all targets with leak checks.

mod common;

use common::*;

const FILES: [&str; 3] = ["std/option.vow", "std/vec.vow", "std/text.vow"];

/// The generator and the strings that both sides make: `t.text(x, most)` has fewer than `most` bytes.
const TOOLS: &str = r#"
fn t.next(x: i64) -> i64 { x * 6364136223846793005 + 1442695040888963407 }
fn t.pick(x: i64, n: i64) -> i64 { i64.shr_u(i64.shr_u(x, 33) * n, 31) }
fn t.byte(k: i64) -> i64 { match k { 0 => 97, 1 => 96, 2 => 0, 3 => 1, 4 => 128, 5 => 129, 6 => 255, _ => 98 } }
proc t.text(x: i64, most: i64, kinds: i64) -> Str {
  let n = t.pick(x, most);
  loop (i: i64 = 0, x: i64 = t.next(x), s: Str = "") -> Str {
    if i < n { continue(i + 1, t.next(x), text.push_byte(s, t.byte(t.pick(x, kinds)))) } else { break(s) }
  }
}
fn t.mix(h: i64, x: i64) -> i64 { let h = i64.xor(h, x) * 1099511628211; i64.xor(h, i64.shr_u(h, 29)) }
fn t.sign(x: i64) -> i64 { if x < 0 { -1 } else if x == 0 { 0 } else { 1 } }
fn t.place(o: option.Option(i64)) -> i64 { match o { none => -1, some(i) => i } }
proc t.whole(h: i64, ref s: Str) -> i64 {
  loop (i: i64 = 0, h: i64 = t.mix(h, Str.len(s))) -> i64 { if i < Str.len(s) { continue(i + 1, t.mix(h, text.byte_at(s, i))) } else { break(h) } }
}
proc t.list(h: i64, l: text.List) -> i64 {
  loop (h: i64 = h, l: text.List = l) -> i64 {
    match l { nil => break(h), cons(s, rest) => { let h = t.whole(h, s); Str.drop(s); continue(h, rest) } }
  }
}
"#;

fn next(x: &mut i64) -> i64 {
    std::mem::replace(x, x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407))
}
fn pick(x: i64, n: i64) -> i64 {
    (((x as u64 >> 33) * n as u64) >> 31) as i64
}
fn text(x: i64, most: i64, kinds: i64) -> Vec<u8> {
    let mut x = x;
    let n = pick(next(&mut x), most);
    (0..n).map(|_| [97, 96, 0, 1, 128, 129, 255, 98][pick(next(&mut x), kinds) as usize]).collect()
}
fn mix(h: i64, x: i64) -> i64 {
    let h = (h ^ x).wrapping_mul(1099511628211);
    h ^ (h as u64 >> 29) as i64
}
fn whole(h: i64, s: &[u8]) -> i64 {
    s.iter().fold(mix(h, s.len() as i64), |h, b| mix(h, i64::from(*b)))
}

fn run(main: &str) -> (String, i64) {
    run_all_files(&[&FILES[..], &[&format!("{TOOLS}{main}")]].concat())
}

#[test]
fn searching_and_comparing() {
    let main = r#"
proc main() -> i64 {
  loop (k: i64 = 0, x: i64 = 5, h: i64 = 0) -> i64 {
    if k < 2500 {
      let kinds = 1 + i64.and(k, 7);
      let s = t.text(x, 60, kinds); let x = t.next(t.next(x) + k);
      let what = t.text(x, 1 + i64.and(i64.shr_u(k, 3), 15), kinds); let x = t.next(t.next(x) + k);
      let from = t.pick(x, 80) - 10;
      let b = t.byte(t.pick(t.next(x), 8));
      // A string that begins like `s`, so that the comparison goes on for a while.
      let like = Str.concat(text.slice(s, 0, from), what);
      let h = t.mix(h, t.place(text.find(s, what, from)));
      let h = t.mix(h, t.place(text.find_byte(s, b, from)));
      let h = t.mix(h, t.sign(text.compare(s, like)) * 9 + t.sign(text.compare(like, s)) * 3 + t.sign(text.compare(s, s)));
      let h = t.list(h, text.split(s, what));
      let h = t.list(h, text.lines(like));
      if i64.and(k, 255) == 0 { io.print_i64(h) };
      Str.drop(s); Str.drop(what); Str.drop(like);
      continue(k + 1, t.next(x), h)
    } else { io.print_i64(h); break(0) }
  }
}
"#;
    let (mut x, mut h, mut want, mut found) = (5, 0, String::new(), 0);
    for k in 0..2500i64 {
        let kinds = 1 + (k & 7);
        let s = text(x, 60, kinds);
        next(&mut x);
        x = x.wrapping_add(k);
        next(&mut x);
        let what = text(x, 1 + (k >> 3 & 15), kinds);
        next(&mut x);
        x = x.wrapping_add(k);
        next(&mut x);
        let from = pick(x, 80) - 10;
        let mut y = x;
        next(&mut y);
        let b = [97, 96, 0, 1, 128, 129, 255, 98][pick(y, 8) as usize];
        let start = from.clamp(0, s.len() as i64) as usize;
        let find = |from: usize| (from..=s.len()).find(|i| s[*i..].starts_with(&what));
        let place = |i: Option<usize>| i.map_or(-1, |i| i as i64);
        found += usize::from(find(start).is_some_and(|i| i > start));
        let like = [&s[..start], &what].concat();
        h = mix(h, place(find(start)));
        h = mix(h, place(s[start..].iter().position(|c| *c == b).map(|i| start + i)));
        let sign = s.cmp(&like) as i64;
        h = mix(h, sign * 9 - sign * 3);
        let mut at = 0;
        while let Some(i) = if what.is_empty() { None } else { find(at) } {
            h = whole(h, &s[at..i]);
            at = i + what.len();
        }
        h = whole(h, &s[at..]);
        // No byte is a newline.
        if !like.is_empty() {
            h = whole(h, &like);
        }
        if k & 255 == 0 {
            want += &format!("{h}\n");
        }
        next(&mut x);
    }
    want += &format!("{h}\n");
    assert!(found > 150, "{found}");
    assert_eq!(run(main), (want, 0));
}

/// Lists of every small length and of some around powers of two, with many equal strings and
/// ones that begin alike, end with 0 bytes or are empty; in order, in opposite order, and all
/// the same.
#[test]
fn sorting_lists() {
    let main = r#"
proc t.sorted(h: i64, l: text.List) -> i64 { t.list(h, text.sort(l)) }
proc main() -> i64 {
  loop (k: i64 = 0, x: i64 = 9, h: i64 = 0) -> i64 {
    if k < 200 {
      let n = if k < 140 { i64.shr_u(k, 1) } else { t.pick(x, 500) };
      let kinds = 1 + i64.and(k, 7);
      let most = match i64.and(i64.shr_u(k, 3), 3) { 0 => 4, 1 => 9, 2 => 17, _ => 40 };
      let x = t.next(x);
      let same = t.text(x, 30, kinds);
      let l = loop (i: i64 = 0, x: i64 = t.next(x), l: text.List = text.List.nil) -> text.List {
        if i < n {
          let s = t.text(x, most, kinds);
          let s = if i64.and(k, 3) == 3 { let r = Str.concat(Str.clone(same), s); Str.drop(s); r } else { s };
          continue(i + 1, t.next(t.next(x) + i), text.List.cons(s, l))
        } else { break(l) }
      };
      Str.drop(same);
      // Again when they are in order or in the opposite one.
      let l = text.sort(l);
      let h = if i64.and(k, 3) == 1 { t.sorted(h, text.reverse(l)) } else if i64.and(k, 3) == 2 { t.sorted(h, text.sort(l)) } else { t.list(h, l) };
      if i64.and(k, 15) == 0 { io.print_i64(h) };
      continue(k + 1, t.next(x), h)
    } else { io.print_i64(h); break(0) }
  }
}
"#;
    let (mut x, mut h, mut want) = (9, 0, String::new());
    for k in 0..200i64 {
        let n = if k < 140 { k >> 1 } else { pick(x, 500) };
        let kinds = 1 + (k & 7);
        let most = [4, 9, 17, 40][(k >> 3 & 3) as usize];
        next(&mut x);
        let same = text(x, 30, kinds);
        let mut y = x;
        next(&mut y);
        let mut l: Vec<Vec<u8>> = Vec::new();
        for i in 0..n {
            let s = text(y, most, kinds);
            l.push(if k & 3 == 3 { [&same[..], &s].concat() } else { s });
            next(&mut y);
            y = y.wrapping_add(i);
            next(&mut y);
        }
        l.sort();
        h = l.iter().fold(h, |h, s| whole(h, s));
        if k & 15 == 0 {
            want += &format!("{h}\n");
        }
        next(&mut x);
    }
    want += &format!("{h}\n");
    assert_eq!(run(main), (want, 0));
}
