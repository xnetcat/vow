//! Which function a short form calls (docs/LANGUAGE.md 3.7): `a[i]`, `for x in a`, `a == b` and `$"{a}"` mean the one of the type of `a`.
//! Where a term calls a function in the place of such a form, it has to be that one. Its parameter says the type, since both checkers have
//! verified the types of the arguments.

use vow_core::builtins::*;
use vow_core::{Decl, FnKind, Mult, Param, Term};

use crate::env::head_of;
use crate::interfaces::Made;
use crate::single::SINGLE;
use crate::statement::{is_global, Look};

/// The function that reads an element, with the number of arguments before the value, and the one that counts the elements, of each type of
/// the library that has no `D.at`. For these types a function of a program with such a name is not meant.
const ELEMENTS: [(&str, &str, usize, &str); 9] = [
    ("Array", "Array.get", 2, "Array.len"),
    ("vec.Vec", "vec.at", 1, "vec.len"),
    ("vec.Part", "vec.part_at", 1, "vec.part_len"),
    ("text.Part", "text.part_at", 0, "text.part_len"),
    ("Str", "Str.byte", 0, "Str.len"),
    ("Bytes", "Bytes.get", 1, "Bytes.len"),
    ("I32s", "I32s.get", 1, "I32s.len"),
    ("I16s", "I16s.get", 1, "I16s.len"),
    ("F32s", "F32s.get", 1, "F32s.len"),
];

/// What a form gives to the function besides the value itself.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Besides {
    Nothing,
    /// Another value of the type.
    Another,
    /// A number, and then facts.
    Number,
    Facts,
}

/// Whether the operators and `$".."` have functions of their own for the type `of`, so that they never mean that of an instance for it. The
/// library has those, too: `i64.std.Add.add` is the `+` of the library, which can do something else than that of the program (5.13).
pub(crate) fn has_operators(of: &str) -> bool {
    [I64, STR, BOOL].contains(&of)
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// The number of parameters before the value of `D.what`, for the type `of`, if a form may call it: it is a `fn` in the file of `D` or in this one,
    /// what comes first is ghost, and then it takes the value. Of a refinement the value is taken, so its own functions are not meant.
    fn of_type(&self, of: &str, what: &str, besides: Besides) -> Option<usize> {
        let name = format!("{of}.{what}");
        let f = (self.declared)(&name)?.fns().find(|f| *f.name == *name && f.kind == FnKind::Total)?;
        let (file, params) = match (self.declared)(of)? {
            Decl::Data(d) if *d.name == *of && self.refinement(of).is_none() => (d.span.file, d.params.len()),
            Decl::TypeConst(t) => (t.span.file, t.params.len()),
            _ => return None,
        };
        let is_near = f.span.file == file || f.span.file == self.file();
        let ghost = |ps: &[Param]| ps.iter().all(|p| p.mult == Mult::Ghost);
        // The type of a parameter can be another name for `of`.
        let is = |i: usize, name: &str| {
            let ty = &f.params[i].ty;
            is_global(head_of(ty), name) || self.computed_behind(&f.params[..i], ty).is_some_and(|ty| is_global(head_of(&ty), name))
        };
        let is_value = |i: usize| f.params[i].mult != Mult::Ghost && is(i, of);
        // In front of the last ones anything may be ghost. In front of facts stand the parameters of the type.
        let first = match besides {
            Besides::Nothing => f.params.len().checked_sub(1)?,
            Besides::Another => f.params.len().checked_sub(2)?,
            Besides::Number | Besides::Facts => params,
        };
        let (before, rest) = f.params.split_at_checked(first)?;
        let takes = match (besides, rest) {
            (Besides::Nothing, [_]) => is_value(first),
            (Besides::Another, [_, _]) => is_value(first) && is_value(first + 1),
            (Besides::Facts, [_, facts @ ..]) => is_value(first) && ghost(facts),
            (Besides::Number, [_, i, facts @ ..]) => is_value(first) && i.mult != Mult::Ghost && is(first + 1, I64) && ghost(facts),
            _ => false,
        };
        (is_near && ghost(before) && takes).then_some(first)
    }

    /// The number of arguments before the value in a call of `name`, if that is the function of `a[i]` for the type of its parameter.
    pub(crate) fn element_of(&self, name: &str) -> Option<usize> {
        match ELEMENTS.iter().find(|(_, at, ..)| *at == name) {
            Some((_, _, first, _)) => Some(*first),
            None => self.of_own_type(name.strip_suffix(".at")?, "at", Besides::Number),
        }
    }

    /// The same for the number of elements of `a` in `for x in a`.
    pub(crate) fn length_of(&self, name: &str) -> Option<usize> {
        match ELEMENTS.iter().find(|(.., len)| *len == name) {
            Some((_, _, first, _)) => Some(*first),
            None => self.of_own_type(name.strip_suffix(".len")?, "len", Besides::Facts),
        }
    }

    /// [`Self::of_type`] for a type that is none of [`ELEMENTS`].
    fn of_own_type(&self, of: &str, what: &str, besides: Besides) -> Option<usize> {
        self.of_type(of, what, besides).filter(|_| ELEMENTS.iter().all(|(t, ..)| *t != of))
    }

    /// Whether `name`, with `n` parameters, is the function `D.eq` that `a == b` is for two values of `D`.
    pub(crate) fn is_equality(&self, name: &str, n: usize) -> bool {
        let of = name.strip_suffix(".eq").filter(|of| ![F64, SINGLE].contains(of));
        of.and_then(|of| self.of_type(of, "eq", Besides::Another)) == n.checked_sub(2)
    }

    /// Whether `a == b` is the function `D.eq` for the type `of`.
    pub(crate) fn has_equality(&self, of: &str) -> bool {
        self.of_type(of, "eq", Besides::Another).is_some()
    }

    /// Whether `head` gives the text of its last argument in `$"{a}"`. The texts of a `Str`, an `i64` and an `f64` are none of it.
    pub(crate) fn is_show(&self, head: &Term) -> bool {
        match head {
            Term::Global { name, .. } if **name == *STD_SHOW_BOOL => true,
            Term::Global { name, .. } => {
                name.strip_suffix(".show")
                    .is_some_and(|of| ![STR, I64, F64, BOOL].contains(&of) && self.of_type(of, "show", Besides::Nothing).is_some())
                    || self.is_of_instance(name, "std.Show.show")
            }
            t => self.is_member_variable(t, "std.Show.show"),
        }
    }

    /// Whether `name` is the function that an instance gives for `member`, of `std.Show` or `std.Equal`, for a type without one of its own.
    pub(crate) fn is_of_instance(&self, name: &str, member: &str) -> bool {
        let Some((Made::Instance(full, i), _)) = self.all.made(name) else { return false };
        let own = match member {
            "std.Show.show" => self.of_type(&i.of, "show", Besides::Nothing),
            _ => self.of_type(&i.of, "eq", Besides::Another),
        };
        full.name == member && own.is_none() && !has_operators(&i.of) && !(member == "std.Show.show" && i.of == F64)
    }
}
