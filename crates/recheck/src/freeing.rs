//! What an `e?` frees when `e` is a failure (docs/LANGUAGE.md 6.9): each owned variable that is alive, the last one first, with the function
//! of its type that `derive (free)` calls, too (5.8). That each is freed once and none is left is what the ownership checkers verify. Here it is
//! that the function is the one of the type, which no type says.

use vow_core::builtins::*;
use vow_core::{Decl, Name, Term, TermRef};

use crate::body::deeper;
use crate::env::{head_of, spine};
use crate::statement::{is_global, Look};

/// The functions that free a value of the type `of`: one that takes `fn`s for what it holds, and one that takes procs. In the library many
/// have another name than `T.free` and `T.free_with`.
fn functions(of: &str) -> [String; 2] {
    let (module, own) = of.split_once('.').unwrap_or((of, ""));
    let one = |name: String| [name.clone(), name];
    let after = |word: &str| one(format!("{module}.{word}_{}", own.to_ascii_lowercase()));
    let two = |a: &str, b: &str| [format!("{module}.{a}"), format!("{module}.{b}")];
    match of {
        "Str" | "Array" | "Bytes" | "I32s" | "I16s" | "F32s" | "fun.Proc" | "x509.Pool" | "shared.Cell" => one(format!("{module}.drop")),
        "fun.Once" | "http.Headers" | "http.Request" | "http.Response" | "tls.Identity" | "tls.Live" | "text.List" | "net.Addresses"
        | "x509.Lists" => after("drop"),
        "csv.Row" | "url.Field" | "args.Spec" | "args.Result" => after("free"),
        "json.Value" | "html.Node" | "site.Site" | "arc.Arc" | "args.Program" | "set.Set" | "intset.Set" | "url.Url" | "bigint.Int"
        | "decimal.Dec" | "semver.Version" | "regex.Regex" => one(format!("{module}.free")),
        "chan.Sender" => one("chan.close".into()),
        "chan.Receiver" => one("chan.finish".into()),
        "box.Box" => two("free", "free_with"),
        "vec.Vec" | "list.List" => two("free_all", "drain"),
        "deque.Deque" | "heap.Heap" | "ordmap.Map" | "map.Map" | "intmap.Map" | "table.Table" => two("free", "drain"),
        _ => [format!("{of}.free"), format!("{of}.free_with")],
    }
}

/// The functions that free a value of the type `of`, for a test that compares them with those that the compiler takes.
pub fn functions_of(of: &str) -> [String; 2] {
    functions(of)
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// The level of the variable that `t` frees, if it does nothing else.
    pub(crate) fn frees(&mut self, t: &TermRef) -> Option<usize> {
        if let Term::Match { scrut, arms, .. } = &**t {
            // A value that could stand before a `?` itself needs no function: what it holds is freed.
            let level = self.level_of(scrut)?;
            let (of, _) = self.owned_type(level)?;
            let has_function = functions(&of).iter().any(|f| (self.declared)(f).is_some() && self.is_before(f));
            let Some(Decl::Data(d)) = (self.declared)(&of) else { return None };
            if has_function || !d.ctors.iter().any(|c| is_success(&c.name)) {
                return None;
            }
            let ty = self.types[level].as_ref().and_then(|ty| deeper(ty, self.depth - level));
            for a in arms {
                let types = self.types_of_fields(ty.as_ref(), &a.ctor);
                (0..a.binders.len()).for_each(|i| self.bind("_", types.get(i).cloned().flatten().as_ref()));
                let same = self.frees_fields(&a.body);
                self.unbind(a.binders.len());
                if !same {
                    return None;
                }
            }
            return Some(level);
        }
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &*head else { return None };
        // The arguments of the type, the variable, and a function for each of those arguments that is an owned type.
        for (i, a) in args.iter().enumerate() {
            let Some(level) = self.level_of(a) else { continue };
            let Some((of, _)) = self.owned_type(level).filter(|(_, n)| *n == i) else { continue };
            let is_it = functions(&of).iter().any(|f| **f == **name);
            // One of `vec` for elements that may be copied, which its type says.
            let is_it = is_it || *of == *VEC && **name == *VEC_DROP;
            return (is_it && args[i + 1..].iter().all(|f| self.is_freeing(f))).then_some(level);
        }
        None
    }

    /// Whether `t` frees fields and is `Unit.unit`.
    fn frees_fields(&mut self, t: &TermRef) -> bool {
        match &**t {
            Term::Let { val, body, .. } => {
                self.frees(val).is_some() && {
                    self.bind("_", None);
                    let same = self.frees_fields(body);
                    self.unbind(1);
                    same
                }
            }
            t => is_global(t, UNIT_UNIT),
        }
    }

    /// Whether `t` is a function that frees what it gets.
    fn is_freeing(&mut self, t: &TermRef) -> bool {
        match &**t {
            Term::Lam { dom, body, .. } => {
                let level = self.depth;
                self.bind("_", Some(dom));
                // For an element that may be copied there is nothing to do.
                let same = match self.owned_type(level) {
                    None => is_global(body, UNIT_UNIT),
                    Some(_) => self.frees(body) == Some(level),
                };
                self.unbind(1);
                same
            }
            Term::Global { name, .. } => {
                let params = match (self.declared)(name) {
                    Some(Decl::Extern(e)) => &e.params,
                    Some(d) => match d.fns().find(|f| f.name == *name) {
                        Some(f) => &f.params,
                        None => return false,
                    },
                    None => return false,
                };
                let [p] = params.as_slice() else { return false };
                matches!(head_of(&p.ty), Term::Global { name: of, .. } if functions(of).iter().any(|f| **f == **name))
            }
            _ => false,
        }
    }

    fn level_of(&self, t: &Term) -> Option<usize> {
        let Term::Var { idx, .. } = t else { return None };
        self.depth.checked_sub(*idx as usize + 1)
    }

    /// The name of the type of the variable at `level`, if its values are owned, and the number of its arguments.
    pub(crate) fn owned_type(&mut self, level: usize) -> Option<(Name, usize)> {
        let declared = self.declared;
        let named = |ty: &TermRef| {
            let (head, args) = spine(ty);
            let Term::Global { name, .. } = &*head else { return None };
            let sort = match declared(name)? {
                Decl::Data(d) if d.name == *name => d.sort,
                Decl::TypeConst(t) => t.sort,
                _ => return None,
            };
            Some((sort == vow_core::Sort::Own).then(|| (name.clone(), args.len())))
        };
        let ty = self.types.get(level)?.clone()?;
        match named(&ty) {
            Some(of) => of,
            // Another name for a type, `fn Row() -> Own { Array(i64, 2) }`.
            None if matches!(head_of(&ty), Term::Global { .. } | Term::Match { .. }) => {
                let ty = deeper(&ty, self.depth - level)?;
                named(&self.computing(&ty, None, |_, m, ctx| m.whnf(ctx, &ty).ok())??)?
            }
            None => None,
        }
    }
}

/// Whether the constructor `name` is a success, whose value `e?` is.
pub(crate) fn is_success(name: &str) -> bool {
    matches!(name, "ok" | "some")
}

/// Whether the constructors `ctors` of a value before a `?` are those of 6.9: one success, and at least one other.
pub(crate) fn is_result<'c>(ctors: impl Iterator<Item = &'c Name>) -> bool {
    let (yes, no): (Vec<_>, Vec<_>) = ctors.partition(|c| is_success(c));
    yes.len() == 1 && !no.is_empty()
}
