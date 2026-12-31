//! What an `e?` frees when `e` is a failure (docs/LANGUAGE.md 6.9): each owned variable that is alive, the last one first, with the function
//! of its type that `derive (free)` calls, too (5.8). That each is freed once and none is left is what the ownership checkers verify. Here it is
//! that the function is the one of the type, and that fields are freed in their order, which no type says.

use vow_core::builtins::*;
use vow_core::{Decl, FnKind, Mult, Name, Run, Term, TermRef};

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

/// How deep types may be nested in each other of which `?` takes the values apart.
const MOST_PARTS: usize = 16;

/// How a value of an owned type is freed, which the type says.
struct Free {
    how: How,
    /// Whether that is or needs a proc.
    by_proc: bool,
}

enum How {
    /// `name(.., x, functions)` with so many arguments of the type before the value, and for each of them that is a type of owned values what frees those.
    /// `None` is for one whose values may be copied.
    Call { name: String, given: usize, functions: Vec<Option<Free>> },
    /// Of each constructor its owned fields, in their order.
    Fields(Vec<(Name, Vec<Option<Free>>)>),
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// The level of the variable that `t` frees as its type says, if it does nothing else.
    pub(crate) fn frees(&mut self, t: &TermRef) -> Option<usize> {
        let level = match &**t {
            Term::Match { scrut, .. } => self.level_of(scrut)?,
            // The arguments of the type come before the variable.
            _ => spine(t).1.iter().enumerate().find_map(|(i, a)| {
                let level = self.level_of(a)?;
                let ty = self.type_at(level)?;
                self.owned(&ty).is_some_and(|(_, given, _)| given.len() == i).then_some(level)
            })?,
        };
        let ty = self.type_at(level)?;
        let free = self.freed(&ty, 0)??;
        self.frees_as(&free, level, t).then_some(level)
    }

    /// How a value of the type `ty` is freed. `Some(None)` if it may be copied, so that nothing is to be done, and `None` if nothing frees it.
    fn freed(&mut self, ty: &TermRef, around: usize) -> Option<Option<Free>> {
        let Some((of, given, ty)) = self.owned(ty) else { return Some(None) };
        // One that holds itself needs a function.
        if around > MOST_PARTS {
            return None;
        }
        if *of == *VEC && self.owned(given.first()?).is_none() {
            // Elements that may be copied are not visited one by one.
            return Some(Some(Free {
                how: How::Call { name: VEC_DROP.into(), given: given.len(), functions: Vec::new() },
                by_proc: false,
            }));
        }
        let [plain, with] = functions(&of);
        let (plain_is, with_is) = (self.freeing_function(&plain), self.freeing_function(&with));
        let (mut name, mut found) = (plain, plain_is);
        let (mut functions, mut by_proc) = (Vec::new(), false);
        if found.map_or(with_is.is_some(), |(n, _)| n != given.len() + 1) {
            for (arg, may_own) in given.iter().zip(self.owned_parameters(&of)) {
                if may_own {
                    let f = self.freed(arg, around + 1)?;
                    by_proc |= f.as_ref().is_some_and(|f| f.by_proc);
                    functions.push(f);
                }
            }
            // A `fn` cannot take a proc.
            if by_proc && (with_is.is_some() || !found.is_some_and(|(_, is_proc)| is_proc)) {
                (name, found) = (with, with_is);
            }
        }
        if let Some((_, is_proc)) = found {
            return Some(Some(Free { how: How::Call { name, given: given.len(), functions }, by_proc: is_proc }));
        }
        // A value that could stand before a `?` itself needs no function: what it holds is freed.
        let Some(Decl::Data(d)) = (self.declared)(&of) else { return None };
        if !is_result(d.ctors.iter().map(|c| &c.name)) {
            return None;
        }
        let (mut ctors, mut by_proc) = (Vec::new(), false);
        for c in &d.ctors {
            let types = self.types_of_fields(Some(&ty), &c.name);
            let mut fields = Vec::new();
            for (i, f) in c.fields.iter().enumerate() {
                let ty = types.get(i).cloned().flatten();
                let free = match &ty {
                    _ if f.mult == Mult::Ghost => Some(None),
                    Some(ty) => self.freed(ty, around + 1),
                    None => None,
                };
                self.bind("_", ty.as_ref());
                fields.push(free);
            }
            self.unbind(c.fields.len());
            let fields: Vec<Option<Free>> = fields.into_iter().collect::<Option<_>>()?;
            by_proc |= fields.iter().flatten().any(|f| f.by_proc);
            ctors.push((c.name.clone(), fields));
        }
        Some(Some(Free { how: How::Fields(ctors), by_proc }))
    }

    /// Whether `t` frees the variable at `level` as `free` says, and does nothing else.
    fn frees_as(&mut self, free: &Free, level: usize, t: &TermRef) -> bool {
        match (&free.how, &**t) {
            (How::Fields(ctors), Term::Match { scrut, arms, .. }) => {
                self.level_of(scrut) == Some(level)
                    && arms.len() == ctors.len()
                    && arms.iter().all(|a| {
                        let Some((_, fields)) = ctors.iter().find(|(c, _)| *c == a.ctor) else { return false };
                        let first = self.depth;
                        a.binders.iter().for_each(|_| self.bind("_", None));
                        let same = fields.len() == a.binders.len() && self.frees_fields(fields, first, &a.body);
                        self.unbind(a.binders.len());
                        same
                    })
            }
            (How::Call { name, given, functions }, _) => {
                let (head, args) = spine(t);
                is_global(&head, name)
                    && args.len() == given + 1 + functions.len()
                    && self.level_of(&args[*given]) == Some(level)
                    && functions.iter().zip(&args[given + 1..]).all(|(f, a)| self.is_freeing(f.as_ref(), a))
            }
            _ => false,
        }
    }

    /// Whether `t` frees the owned ones of the `fields` from the level `first` on, in their order, and is `Unit.unit`.
    fn frees_fields(&mut self, fields: &[Option<Free>], first: usize, t: &TermRef) -> bool {
        let (mut t, mut bound, mut same) = (t.clone(), 0, true);
        for (i, f) in fields.iter().enumerate() {
            let Some(f) = f else { continue };
            let Term::Let { val, body, run: Run::Here, .. } = &*t.clone() else {
                same = false;
                break;
            };
            same = self.frees_as(f, first + i, val);
            if !same {
                break;
            }
            self.bind("_", None);
            bound += 1;
            t = body.clone();
        }
        self.unbind(bound);
        same && is_global(&t, UNIT_UNIT)
    }

    /// Whether `t` is a function that frees what it gets, or does nothing for what may be copied.
    fn is_freeing(&mut self, free: Option<&Free>, t: &TermRef) -> bool {
        match (free, &**t) {
            (Some(Free { how: How::Call { name, given: 0, functions }, .. }), Term::Global { .. }) => {
                functions.is_empty() && is_global(t, name)
            }
            (_, Term::Lam { dom, body, .. }) => {
                let level = self.depth;
                self.bind("_", Some(dom));
                let same = free.map_or_else(|| is_global(body, UNIT_UNIT), |f| self.frees_as(f, level, body));
                self.unbind(1);
                same
            }
            _ => false,
        }
    }

    /// The number of parameters of the function `name` and whether it is a proc, if it is known here (6.9).
    fn freeing_function(&self, name: &str) -> Option<(usize, bool)> {
        let of = match (self.declared)(name) {
            Some(Decl::Extern(e)) => Some((e.params.len(), e.kind == FnKind::Proc)),
            Some(d) => d.fns().find(|f| *f.name == *name).map(|f| (f.params.len(), f.kind == FnKind::Proc)),
            None => None,
        };
        of.filter(|_| self.is_before(name))
    }

    /// Which parameters of the type `of` are types whose values can be owned.
    fn owned_parameters(&self, of: &str) -> Vec<bool> {
        let params = match (self.declared)(of) {
            Some(Decl::Data(d)) => &d.params,
            Some(Decl::TypeConst(t)) => &t.params,
            _ => return Vec::new(),
        };
        params.iter().map(|p| matches!(&*p.ty, Term::Own { .. })).collect()
    }

    fn level_of(&self, t: &Term) -> Option<usize> {
        let Term::Var { idx, .. } = t else { return None };
        self.depth.checked_sub(*idx as usize + 1)
    }

    /// The type of the variable at `level`, in the scope as it is.
    fn type_at(&self, level: usize) -> Option<TermRef> {
        deeper(self.types.get(level)?.as_ref()?, self.depth - level)
    }

    /// The name of the type `ty`, if its values are owned, its arguments, and the type itself without another name for it.
    fn owned(&mut self, ty: &TermRef) -> Option<(Name, Vec<TermRef>, TermRef)> {
        let declared = self.declared;
        let named = |ty: &TermRef| {
            let (head, args) = spine(ty);
            let Term::Global { name, .. } = &*head else { return None };
            let sort = match declared(name)? {
                Decl::Data(d) if d.name == *name => d.sort,
                Decl::TypeConst(t) => t.sort,
                _ => return None,
            };
            Some((sort == vow_core::Sort::Own).then(|| (name.clone(), args, ty.clone())))
        };
        match named(ty) {
            Some(of) => of,
            // Another name for a type, `fn Row() -> Own { Array(i64, 2) }`.
            None if matches!(head_of(ty), Term::Global { .. } | Term::Match { .. }) => {
                named(&self.computing(ty, None, |_, m, ctx| m.whnf(ctx, ty).ok())??)?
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
