//! What is found by its name, though no text has it there: the laws of a function, what `?`, `==` and texts with values call for a type,
//! and what `vow test` calls for the parameters of a test. This is the only list of these forms in the tools. Renaming takes such a
//! name along or says why not, and `vow lint` knows by it that a declaration is used.

use std::collections::{BTreeSet, HashMap, HashSet};

use vow_core::passing::SUCCESSES;

use crate::names::SiteKind;

/// Who finds a declaration that nobody names there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum By {
    /// `auto` finds the law `f_g` for an unknown `f(.., g(..))`: the law, `f` and `g`. And `T.ext` for values of `T`: the law and `T`.
    Auto,
    /// `?` finds `T.free` or `T.free_with` for a `T` that is alive: the function and the type.
    Passing,
    /// `$"..{x}.."` finds `T.show`.
    Text,
    /// `vow test` finds `T.gen` for the parameters of a test, and `T.show` and `T.free`, which others find, too.
    Test,
    /// `a == b` finds `T.eq`.
    Equal,
    /// The message about a call of `f` that is not known to be true finds the words of `f.says`.
    Message,
    /// `?` takes the constructor `ok` or `some` for a success, and passes any other one on as the one of the same
    /// name of the result: the constructor, and one of another type.
    Constructor,
    /// The compiler has names of the library in it.
    Library,
}

/// A declaration and what it is found for.
pub type Link = (By, Vec<String>);

/// What follows the name of a function or a type in that of what is found for it.
pub const BESIDE: [(&str, By); 6] =
    [("_nonneg", By::Auto), ("_lo", By::Auto), ("_hi", By::Auto), ("_is", By::Auto), (".len_nonneg", By::Auto), (".says", By::Message)];

/// What is found for a type `T`, after `T.`.
const OF_A_TYPE: [(&str, By); 6] =
    [("free", By::Passing), ("free_with", By::Passing), ("show", By::Text), ("gen", By::Test), ("eq", By::Equal), ("ext", By::Auto)];

/// The names of what is found for the type `name`, whether it is there or not.
pub fn of_type(name: &str) -> impl Iterator<Item = (String, By)> + '_ {
    OF_A_TYPE.iter().map(move |(f, by)| (format!("{name}.{f}"), *by))
}

/// The names that `vow test` calls when a test has a parameter of the type `name`.
pub fn for_tests(name: &str) -> impl Iterator<Item = String> + '_ {
    let found = |by: &By| matches!(by, By::Test | By::Text | By::Passing);
    of_type(name).filter(move |(_, by)| found(by)).map(|(f, _)| f)
}

/// Which of `names` are laws, and what they are about.
pub fn laws(names: &BTreeSet<&str>) -> BTreeSet<(String, String)> {
    let forms = || BESIDE.iter().filter(|(_, by)| *by == By::Auto);
    let pairs = names.iter().flat_map(|n| forms().filter_map(move |(s, _)| Some((n.to_string(), n.strip_suffix(s)?.to_string()))));
    pairs.filter(|(_, of)| names.contains(&**of)).collect()
}

pub fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

pub fn first(name: &str) -> &str {
    name.split('.').next().unwrap_or(name)
}

/// What a declaration is, for those who find it by its name.
#[derive(Clone, Copy)]
pub struct Form {
    pub kind: SiteKind,
    /// Whether it may prove something, as a law does.
    pub proves: bool,
}

/// What is found by its name among `names`, as far as one of `touched` is part of it.
pub fn links(names: &HashMap<&str, Form>, touched: &HashSet<&str>) -> BTreeSet<Link> {
    let mut out = BTreeSet::new();
    let mut add = |by: By, parts: &[&str]| {
        if parts.iter().any(|p| touched.contains(p)) {
            out.insert((by, parts.iter().map(|p| p.to_string()).collect()));
        }
    };
    let mut by_last: HashMap<&str, Vec<&str>> = HashMap::new();
    for (n, form) in names {
        if !matches!(form.kind, SiteKind::Type | SiteKind::Service | SiteKind::Interface | SiteKind::Operation) {
            by_last.entry(last(n)).or_default().push(n);
        }
    }
    let function = |n: &str| names.get(n).is_some_and(|f| f.kind == SiteKind::Fn);
    let constructor = |n: &str| names.get(n).is_some_and(|f| f.kind == SiteKind::Constructor);
    let successful: HashSet<&str> =
        names.keys().filter(|n| constructor(n) && SUCCESSES.contains(&last(n))).filter_map(|n| Some(n.rsplit_once('.')?.0)).collect();
    for (name, form) in names {
        for (other, by) in BESIDE.iter().filter(|(_, by)| *by != By::Auto).map(|(s, by)| (format!("{name}{s}"), *by)) {
            // The words of a message come from a function, for a function.
            if function(name) && function(&other) {
                add(by, &[&other, name]);
            }
        }
        match form.kind {
            SiteKind::Type => {
                for (function, by) in of_type(name) {
                    if names.contains_key(&*function) {
                        add(by, &[&function, name]);
                    }
                }
                // `vec.ext` is about `vec.Vec`.
                let module = name.rsplit_once('.').map(|(module, _)| format!("{module}.ext"));
                if let Some(law) = module.filter(|l| names.contains_key(&**l)) {
                    add(By::Auto, &[&law, name]);
                }
            }
            SiteKind::Constructor => {
                let (ty, own) = name.rsplit_once('.').unwrap_or(("", name));
                if SUCCESSES.contains(&own) {
                    add(By::Constructor, &[name]);
                } else if successful.contains(ty) {
                    by_last[own].iter().filter(|o| *o != name && constructor(o)).for_each(|o| add(By::Constructor, &[name, o]));
                }
            }
            _ if !form.proves => {}
            _ => {
                let start = name.len() - last(name).len();
                for (i, _) in last(name).match_indices('_') {
                    let (of, inner) = (&name[..start + i], &name[start + i + 1..]);
                    if names.contains_key(of) {
                        by_last.get(inner).into_iter().flatten().for_each(|g| add(By::Auto, &[name, of, g]));
                    }
                }
            }
        }
    }
    out
}

/// What a link says, of the one of `was` and `is` that is there.
pub fn told((by, parts): &Link) -> String {
    let name = &parts[0];
    match by {
        // `f_g` is about `f` and `g`, and `T.ext` about the values of `T`.
        By::Auto => format!("`auto` finds `{name}` as a law of `{}` by its name", parts[1]),
        By::Passing => format!("`?` finds `{name}` by its name"),
        By::Text => format!("a text with values finds `{name}` by its name"),
        By::Test => format!("`vow test` finds `{name}` by its name"),
        By::Constructor => format!("`?` goes by the names of constructors such as `{name}`"),
        By::Equal => format!("`==` finds `{name}` by its name"),
        By::Message => format!("the message for a failed proof of `{}` finds `{name}` by its name", parts[1]),
        By::Library => format!("the compiler knows names such as `{name}` of the library"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words of a message come from a function, for a function. Something else with such a name can have any other.
    #[test]
    fn words_of_a_message() {
        let form = |kind| Form { kind, proves: false };
        for (f, says, linked) in [
            (SiteKind::Fn, SiteKind::Fn, true),
            (SiteKind::Fn, SiteKind::Const, false),
            (SiteKind::Const, SiteKind::Fn, false),
            (SiteKind::Proc, SiteKind::Fn, false),
        ] {
            let names = HashMap::from([("f", form(f)), ("f.says", form(says))]);
            let found = links(&names, &HashSet::from(["f.says"]));
            let message = (By::Message, vec!["f.says".to_string(), "f".to_string()]);
            assert_eq!(found.contains(&message), linked, "{f:?} {says:?}");
        }
    }
}
