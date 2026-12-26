//! `derive (gen)`: `T.gen(ref t: gen.Tape) -> gen.Of(T)`, which makes a value from the choices of a
//! tape (std/gen.vow).
//!
//! Choices that are all 0 have to make a value, and a small one, because that is what a tape gives
//! at its end. So the constructors are numbered with those first that do not contain the type again.
//! A ghost field that says that a condition is true is tested, and when it is not the whole value is
//! made again from other choices (`gen.again`).

use super::*;

/// The function that makes a value of the type `h`, where it is one that cannot be refused.
pub(super) fn plain(h: &str) -> Option<&'static str> {
    Some(match h {
        "i64" => "gen.int",
        "Bool" => "gen.bool",
        "f64" => "gen.float",
        "Str" => "gen.str",
        _ => return None,
    })
}

/// How a constructor contains the type itself: not at all, only inside something that can be empty,
/// or always.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Inside {
    Never,
    Perhaps,
    Always,
}

const MAY_BE_EMPTY: [&str; 6] = ["vec.Vec", "list.List", "map.Map", "intmap.Map", "option.Option", "option.Owned"];

/// A number for the type `name`, for the parts of a tape that make one.
fn label(name: &str) -> u64 {
    let fnv = name.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    (fnv >> 2) | 1
}

impl Gen<'_> {
    fn inside(&self, c: &Ctor) -> Inside {
        let of = |f: &Field| match head(f.ty) {
            _ if !has_type(&self.ty(f.ty, &Names::new()), self.data) => Inside::Never,
            Some((h, _)) if MAY_BE_EMPTY.contains(&h) => Inside::Perhaps,
            _ => Inside::Always,
        };
        c.fields.iter().filter(|f| !f.ghost && !is_proof(f.ty)).map(of).max().unwrap_or(Inside::Never)
    }

    /// `T.gen`.
    pub(super) fn make(&mut self, ctors: &[Ctor]) -> String {
        let (t, r, whole) = (self.var("t"), self.var("r"), self.whole());
        self.needed(None, "gen.open");
        let mut order: Vec<(Inside, &Ctor)> = ctors.iter().map(|c| (self.inside(c), c)).collect();
        order.sort_by_key(|(i, _)| *i);
        let Some(first) = order.first().map(|o| o.0).filter(|i| *i != Inside::Always) else {
            let why = if ctors.is_empty() { "it has no constructor" } else { "every constructor contains one again" };
            let message = format!("{}: no value of `{}` ever ends, because {why}", self.cannot(), self.data);
            self.error(
                codes::GEN_ENDLESS,
                self.word,
                message,
                "a value is made from the inside out, so there must be one to start with".into(),
            );
            return String::new();
        };
        let simple = order.iter().filter(|o| o.0 == first).count();
        let recursive = order.iter().any(|o| o.0 != Inside::Never);
        let mut arms: Vec<String> = Vec::new();
        for (_, c) in &order {
            arms.push(self.read(c, 0, &mut Vec::new(), &mut Names::new()));
        }
        let text = match arms.as_slice() {
            [one] => one.clone(),
            _ => {
                let last = arms.len() - 1;
                let arm = |(i, a): (usize, &String)| {
                    format!("    {} => {{\n{a}\n    }},\n", if i == last { "_".to_string() } else { i.to_string() })
                };
                format!(
                    "  match gen.variant({t}, {simple}, {}) {{\n{}  }}",
                    arms.len(),
                    arms.iter().enumerate().map(arm).collect::<String>()
                )
            }
        };
        let tested = ctors.iter().flat_map(|c| &c.fields).any(|f| f.ghost || is_proof(f.ty));
        let text = match tested {
            true => format!("  gen.again({whole}, {t}, proc(ref {t}: gen.Tape) => {{\n{text}\n  }})"),
            false => text,
        };
        let text = match recursive {
            true => {
                format!("  gen.open({t}, {});\n  let {r}: gen.Of({whole}) = {{\n{text}\n  }};\n  gen.close({t});\n  {r}", label(self.data))
            }
            false => text,
        };
        self.header("gen", &self.first(), &Op::Gen.result(&whole)) + &format!("{text}\n}}\n")
    }

    /// `if CONDITION`, for a ghost field of the type `ty`, and what to do when it does not hold: `None`
    /// when it is left to `auto`. With `computed` it is the text for a program, else that of the type, for a message.
    pub(super) fn tested(&self, ty: &Expr, names: &Names, computed: bool) -> Option<(String, bool)> {
        let text = |e: &Expr| wraps::written(self.src, e, names, computed, &|rest| self.is_global_path(rest));
        if let ExprKind::Holds(cond) = &ty.kind {
            return Some((text(cond), true));
        }
        let (_, args) = head(ty).filter(|(h, _)| *h == SPECIAL_EQ)?;
        if let Some((cond, value)) = condition(&args) {
            return Some((text(cond), value));
        }
        match args.as_slice() {
            [ty, a, b] if (self.op == Op::Gen || self.refines) && head(ty).is_some_and(|(h, _)| h == "i64") => {
                Some((format!("({}) == ({})", text(a), text(b)), true))
            }
            _ => None,
        }
    }

    /// The statement that makes the field `f` for the variable `var`.
    pub(super) fn make_field(&mut self, f: &Field, var: &str, names: &Names, refused: &str) -> String {
        let t = self.var("t");
        if let Some(h) = head(f.ty).filter(|(h, _)| self.params.iter().all(|p| p.0 != *h)).map(|(h, _)| h) {
            if let Some(make) = plain(h) {
                self.needed(Some(f), make);
                return format!("  let {var} = {make}({t});\n");
            }
        }
        let made = self.apply(Op::Gen, f, f.ty, names, &[t]).map(|p| p.text).unwrap_or_default();
        format!("  let made({var}) = {made} else {{ refused => {refused} }};\n")
    }
}
