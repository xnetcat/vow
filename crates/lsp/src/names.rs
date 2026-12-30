//! What the names in a text mean, as far as the text itself tells: the declarations, the
//! variables with their scopes, and every use of a name.
//!
//! The scopes are those of `vow_syntax`'s parser and resolver, read from the tokens without
//! ever giving up: what is not understood is stepped over, and the names in it still count as
//! uses. So this works in a text that is being typed. A test renames everything in the library
//! and the examples with what is found here and compares the core terms.

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;

use vow_core::builtins::UNIT;
use vow_syntax::{tokens, Tok, Token, DERIVE_WORDS, RETURNED};

use crate::outline::{self, items, range, Item};

/// How deep brackets nest until their insides count as flat.
const MAX_DEPTH: usize = 2000;

/// The word before conditions (LANGUAGE.md 3.7). No keyword: it stands only where no name can.
const WHERE: &str = "where";

/// The words that say whether a proc or a loop ends.
const ENDS: [&str; 2] = ["ends", "forever"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteKind {
    Type,
    Fn,
    Proc,
    Axiom,
    Const,
    Constructor,
    Service,
    /// Of a service or an interface.
    Operation,
    Interface,
    /// What a word of a `derive` clause stands for, declared at that word: the text says no more
    /// than the name. If it is not `certain`, it depends on the type whether there is such a one.
    Derived {
        certain: bool,
    },
}

impl SiteKind {
    /// Whether it is written inside of the declaration of its owner, by the last part of its name.
    pub fn is_member(self) -> bool {
        matches!(self, SiteKind::Constructor | SiteKind::Operation)
    }
}

/// The functions that `word` writes for a type `T`, after `T.`, and whether that is certain
/// (LANGUAGE.md 5.8). Helpers of these are left out: nobody else is to call them.
pub fn derived(word: &str) -> &'static [(&'static str, bool)] {
    match word {
        "free" => &[("free", true), ("free_with", false)],
        "clone" => &[("clone", true), ("clone_with", false)],
        "eq" => &[("eq", true), ("eq_with", false), ("eq_true", false)],
        "cmp" => &[("cmp", true), ("cmp_with", false)],
        "hash" => &[("hash", true), ("hash_with", false)],
        "show" => &[("show", true), ("show_with", false)],
        "json" => &[("to_json", true), ("from_json", true)],
        "gen" => &[("gen", true)],
        "schema" => &[("schema", true)],
        _ => &[],
    }
}

/// `derive (free, eq)` after a type.
#[derive(Clone, Debug)]
pub struct Clause {
    /// The bytes of `derive`.
    pub keyword: Range<usize>,
    /// The bytes between the brackets.
    pub inside: Range<usize>,
    pub words: Vec<(String, Range<usize>)>,
}

impl Clause {
    fn has_made(&self) -> bool {
        self.words.iter().any(|(w, _)| !DERIVE_WORDS.contains(&w.as_str()))
    }
}

/// Where a global name is declared.
#[derive(Clone, Debug)]
pub struct Site {
    /// The full name, `TYPE.NAME` for a constructor and `SERVICE.NAME` for an operation.
    pub name: String,
    pub kind: SiteKind,
    /// The bytes of the name as it is written there.
    pub at: Range<usize>,
    /// Its declaration, by index in [`Names::items`].
    pub item: usize,
    /// The bytes of the declaration, or of the constructor with its fields or the operation with its
    /// type.
    pub whole: Range<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Parameter,
    /// Of a constructor; the index of its site.
    Field(usize),
    /// A parameter of a function of C, by index in [`Names::items`], that comes back with others (docs/FFI.md): also a
    /// field of `NAME.Result`.
    Result(usize),
    Variable,
    /// A variable of a pattern.
    Pattern,
    /// The name of an equation, after `with`.
    Proof,
}

impl Role {
    /// Whether other declarations can name it, as in `x.f`.
    pub fn is_field(self) -> bool {
        matches!(self, Role::Field(_) | Role::Result(_))
    }
}

/// A variable or a field.
#[derive(Clone, Debug)]
pub struct Binder {
    pub name: String,
    pub at: Range<usize>,
    /// The bytes where it is in scope. In a loop's initial values its variables are not.
    pub scope: Range<usize>,
    pub role: Role,
}

/// What a use is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseKind {
    /// `a.b.c`: a global, or the variable with this index in [`Names::binders`] and its fields.
    Path { variable: Option<usize> },
    /// The field after a value that is not a name: `f(x).name`.
    Field,
    /// A constructor in a pattern.
    Constructor,
    /// An operation that a `provide` gives, or a member in its interface or an instance. The path is the full name, the parts are only the last.
    Operation,
    /// The field `f` in `x with { f = e }`: where `x` ends, and where the whole does.
    Changed { value: usize, whole: usize },
    /// The name before an argument, `count` in `f(count = 3)`, and that of the function.
    Argument { of: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    pub kind: UseKind,
    pub path: String,
    /// The bytes of each part of the path.
    pub parts: Vec<Range<usize>>,
}

impl Use {
    pub fn at(&self) -> Range<usize> {
        let (first, last) = (self.parts.first(), self.parts.last());
        first.map_or(0, |r| r.start)..last.map_or(0, |r| r.end)
    }
}

/// A `match`, or a `let` with a constructor, as far as it is there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Match {
    /// The bytes of the keyword and what follows it up to the arms.
    pub head: Range<usize>,
    /// Those of the value that is taken apart.
    pub value: Range<usize>,
    /// Those of the arms, with the braces. Empty behind the value of a `let` without `else`.
    pub arms: Range<usize>,
    /// The constructors that have an arm, and `_` or a number.
    pub covered: Vec<String>,
}

/// A `let` of one variable, or of none (`_`).
#[derive(Clone, Debug)]
pub struct Let {
    /// Its bytes, with `ghost` and the semicolon.
    pub whole: Range<usize>,
    pub ghost: bool,
    /// The bytes of the name.
    pub name: Range<usize>,
    /// The variable, by index in [`Names::binders`].
    pub binder: Option<usize>,
    pub value: Range<usize>,
}

/// `e;`, or the last expression of a block, which is its value.
#[derive(Clone, Debug)]
pub struct Step {
    pub whole: Range<usize>,
    pub value: Range<usize>,
    /// Whether it is the value of the block.
    pub last: bool,
}

/// `if c { .. } else ..`.
#[derive(Clone, Debug)]
pub struct If {
    pub whole: Range<usize>,
    pub condition: Range<usize>,
    /// With the braces.
    pub then: Range<usize>,
    /// A block with its braces, or another `if`.
    pub other: Option<Range<usize>>,
}

/// `loop (..) -> T { .. }`.
#[derive(Clone, Debug)]
pub struct Loop {
    pub whole: Range<usize>,
    /// From the first variable on.
    pub inside: Range<usize>,
    /// With the braces.
    pub body: Range<usize>,
    /// Of `for x in ..` the variable `x`, by index in [`Names::binders`].
    pub each: Option<usize>,
}

/// The names of a text.
pub struct Names {
    pub text: Rc<str>,
    pub tokens: Vec<Token>,
    pub items: Vec<Item>,
    pub sites: Vec<Site>,
    pub binders: Vec<Binder>,
    /// In the order of the text.
    pub uses: Vec<Use>,
    pub matches: Vec<Match>,
    /// What blocks consist of, but for a `let` with a pattern, `par let` and `spawn`.
    pub lets: Vec<Let>,
    pub steps: Vec<Step>,
    pub ifs: Vec<If>,
    pub loops: Vec<Loop>,
    pub clauses: Vec<Clause>,
    /// The bytes of each `where`.
    pub wheres: Vec<Range<usize>>,
    /// The bytes of words that are no names there: `needs`, `provide`, `for`, `in`, `law`, `by`, `derive` after it, and `self` in a refinement.
    pub words: Vec<Range<usize>>,
    /// The bytes of the names of services after these.
    pub services: Vec<Range<usize>>,
    /// The bytes between the braces of what a `provide` gives.
    pub given: Vec<Range<usize>>,
    /// The service and the module of each `provide S = m`: its operations are `m.op`.
    pub provided: Vec<(String, String)>,
    /// The interface and the type of each `instance I(D)`: its members are `D.I.m`.
    pub instances: Vec<(String, String)>,
    /// The paths of the imports and their bytes, with the quotes.
    pub imports: Vec<(String, Range<usize>)>,
    /// The names that a last arm gives to the whole value, and the paths that begin with one there.
    pub wholes: Vec<String>,
    /// The full names of the members that short names in an instance can mean, if its interface has them.
    pub shorts: Vec<String>,
    declared: HashMap<String, usize>,
}

impl Names {
    pub fn of(text: Rc<str>) -> Names {
        Names::beside(text, &HashSet::new())
    }

    /// These names in a program where other files declare the names for which `global` holds, and the members of interfaces
    /// for which `member` does. A name alone as the last arm of a match is the value or a constructor, and which one can
    /// depend on them; so can what a short name in an instance is.
    pub fn among(self: Rc<Names>, global: impl Fn(&str) -> bool, member: impl Fn(&str) -> bool) -> Rc<Names> {
        let wholes = self.wholes.iter().filter(|n| global(n));
        let globals: HashSet<String> = wholes.chain(self.shorts.iter().filter(|n| member(n))).cloned().collect();
        if globals.is_empty() {
            return self;
        }
        Rc::new(Names::beside(self.text.clone(), &globals))
    }

    fn beside(text: Rc<str>, globals: &HashSet<String>) -> Names {
        let tokens = tokens(&text);
        let items = items(&tokens);
        let mut out = Names {
            text,
            items: items.clone(),
            sites: Vec::new(),
            binders: Vec::new(),
            uses: Vec::new(),
            matches: Vec::new(),
            lets: Vec::new(),
            steps: Vec::new(),
            ifs: Vec::new(),
            loops: Vec::new(),
            clauses: Vec::new(),
            wheres: Vec::new(),
            words: Vec::new(),
            wholes: Vec::new(),
            shorts: Vec::new(),
            services: Vec::new(),
            given: Vec::new(),
            provided: Vec::new(),
            instances: Vec::new(),
            imports: Vec::new(),
            declared: HashMap::new(),
            tokens: Vec::new(),
        };
        for (i, item) in items.iter().enumerate() {
            let kind = match item.kind {
                outline::Kind::Type => SiteKind::Type,
                outline::Kind::Fn => SiteKind::Fn,
                outline::Kind::Proc => SiteKind::Proc,
                outline::Kind::Axiom => SiteKind::Axiom,
                outline::Kind::Service => SiteKind::Service,
                outline::Kind::Interface | outline::Kind::Instance => SiteKind::Interface,
                outline::Kind::Bench => SiteKind::Proc,
                outline::Kind::Const => SiteKind::Const,
            };
            if let Some((name, at)) = &item.name {
                out.site(Site { name: name.clone(), kind, at: at.clone(), item: i, whole: item.span.clone() });
            }
            let same = |o: &&Item| item.group.is_some() && o.group == item.group;
            let mut scan = Scan {
                tokens: &tokens,
                i: item.rest,
                end: item.tokens.end,
                item: i,
                visible: Vec::new(),
                loops: Vec::new(),
                depth: 0,
                own: Vec::new(),
                instance: None,
                globals,
                group: items.iter().filter(same).filter_map(|o| o.name.as_ref()).map(|n| n.0.clone()).collect(),
                out: &mut out,
            };
            scan.item(item);
        }
        let first = items.first().map_or(tokens.len(), |i| i.tokens.start);
        for pair in tokens[..first].windows(2) {
            if let (Tok::Import, Tok::Str(path)) = (&pair[0].tok, &pair[1].tok) {
                out.imports.push((String::from_utf8_lossy(path).into_owned(), range(&pair[1])));
            }
        }
        out.uses.sort_by_key(|u| u.at().start);
        out.tokens = tokens;
        out
    }

    fn site(&mut self, site: Site) {
        let index = self.sites.len();
        let first = *self.declared.entry(site.name.clone()).or_insert(index);
        // What is written there counts more than what `derive` may write.
        if self.sites.get(first).is_some_and(|s| s.kind == SiteKind::Derived { certain: false }) {
            self.declared.insert(site.name.clone(), index);
        }
        self.sites.push(site);
    }

    /// The index of the site that declares `name`. If there are several, the first is what the
    /// compiler goes on with.
    pub fn declared_index(&self, name: &str) -> Option<usize> {
        self.declared.get(name).copied()
    }

    /// Whether a word of a `derive` here is a function of the program, so that this text does not say what it writes.
    pub fn has_made(&self) -> bool {
        self.clauses.iter().any(Clause::has_made)
    }

    /// The type `data` with `word` in its `derive`: its declaration, by index in [`Names::items`], and the bytes of the word.
    pub fn word_of(&self, data: &str, word: &str) -> Option<(usize, Range<usize>)> {
        let site = &self.sites[self.declared_index(data).filter(|s| self.sites[*s].kind == SiteKind::Type)?];
        let own = &self.items[site.item].span;
        let clause = self.clauses.iter().find(|c| own.start <= c.keyword.start && c.keyword.end <= own.end)?;
        Some((site.item, clause.words.iter().find(|w| w.0 == word)?.1.clone()))
    }

    /// Whether functions of the program may write something for the type at the site with this index.
    pub fn is_made_for(&self, site: usize) -> bool {
        let s = &self.sites[site];
        let own = &self.items[s.item].span;
        s.kind == SiteKind::Type && self.clauses.iter().any(|c| own.start <= c.keyword.start && c.keyword.end <= own.end && c.has_made())
    }

    /// The use at byte `at`, and the index of the part. One past its end counts.
    pub fn use_at(&self, at: usize) -> Option<(&Use, usize)> {
        let end = self.uses.partition_point(|u| u.at().start <= at);
        self.uses[..end].iter().rev().take(2).find_map(|u| Some((u, u.parts.iter().position(|p| p.start <= at && at <= p.end)?)))
    }

    /// The declaration around byte `at`.
    pub fn item_at(&self, at: usize) -> Option<usize> {
        let end = self.items.partition_point(|i| i.span.start <= at);
        let i = end.checked_sub(1)?;
        (at <= self.items[i].span.end).then_some(i)
    }

    /// Whether nothing at byte `at` can mean `site`, because it is declared later, or by the declaration around `at` (LANGUAGE.md 3.5):
    /// that can mention only itself, a type everywhere and a function in its body.
    pub fn is_later(&self, site: usize, at: usize) -> bool {
        let (site, Some(here)) = (&self.sites[site], self.item_at(at)) else { return false };
        match site.kind {
            _ if site.item != here => site.item > here,
            SiteKind::Fn | SiteKind::Proc => at < self.items[here].span.start + self.signature(here).len(),
            SiteKind::Constructor | SiteKind::Axiom | SiteKind::Derived { .. } => true,
            SiteKind::Type | SiteKind::Const | SiteKind::Service | SiteKind::Operation | SiteKind::Interface => false,
        }
    }

    /// Whether the declaration `item` is one of `extern "C"`.
    pub fn is_c(&self, item: usize) -> bool {
        of_c(&self.tokens, &self.items[item])
    }

    /// The fields of `NAME.Result` for the function of C `item`, each with its type as the declaration has it: `result`,
    /// which no parameter declares, and the parameters that come back. None if it gives one thing or nothing.
    pub fn results(&self, item: usize) -> Vec<(&str, String)> {
        let own = |b: &&Binder| b.role == Role::Result(item);
        let mut out = Vec::new();
        for b in self.binders.iter().filter(own) {
            out.push((b.name.as_str(), self.typed(b.at.end)));
        }
        let end = self.items[item].tokens.end;
        let returned = after_params(&self.tokens[..end], self.items[item].rest).filter(|_| !out.is_empty());
        if let Some(i) = returned.filter(|i| returns(&self.tokens[..end], *i)) {
            out.insert(0, (RETURNED, self.typed(range(&self.tokens[i]).end)));
        }
        out
    }

    /// The word `self` at `at` in the condition of a type, and the type.
    pub fn itself(&self, at: usize) -> Option<(Range<usize>, &Site)> {
        let word = self.words.iter().find(|w| w.start <= at && at <= w.end && self.text[(*w).clone()] == *"self")?;
        let around = |s: &&Site| s.kind == SiteKind::Type && self.items[s.item].span.contains(&word.start);
        Some((word.clone(), self.sites.iter().find(around)?))
    }

    /// `T` of the declaration `type NAME = T where ..`, by its index in [`Names::items`].
    pub(crate) fn refined(&self, item: usize) -> Option<String> {
        let own = &self.tokens[self.items[item].tokens.clone()];
        own.iter().find(|t| t.tok == Tok::Assign).map(|t| self.typed(range(t).end))
    }

    /// The type that follows the `:` or `->` at or behind byte `at`, on one line.
    pub(crate) fn typed(&self, at: usize) -> String {
        let first = self.tokens.partition_point(|t| range(t).start < at);
        let first = first + usize::from(self.tokens[first].tok == Tok::Colon);
        let mut depth = 0usize;
        let ends = |t: &Token| {
            match t.tok {
                Tok::LParen => depth += 1,
                Tok::RParen if depth > 0 => depth -= 1,
                Tok::RParen | Tok::Eof | Tok::Semi => return true,
                Tok::Comma | Tok::Assign => return depth == 0,
                Tok::Ident(ref w) => return depth == 0 && w == WHERE,
                _ => {}
            }
            false
        };
        let last = first + self.tokens[first..].iter().position(ends).unwrap_or(0);
        if last == first {
            return String::new();
        }
        let text = &self.text[range(&self.tokens[first]).start..range(&self.tokens[last - 1]).end];
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// What `u` says if it is one of the words that only `extern "C"` knows, such as `c.int`.
    pub fn c_word(&self, u: &Use) -> Option<&'static str> {
        if u.kind != (UseKind::Path { variable: None }) {
            return None;
        }
        let word = vow_syntax::C_WORDS.iter().find(|w| w.0 == u.path)?;
        self.item_at(u.at().start).is_some_and(|i| self.is_c(i)).then_some(word.1)
    }

    /// The variables in scope at byte `at`, the innermost first, each name once. In a constructor
    /// those are also the fields before the place.
    pub fn variables_at(&self, at: usize) -> Vec<&Binder> {
        let mut out: Vec<&Binder> = Vec::new();
        for b in self.binders.iter().rev() {
            if b.scope.start <= at && at <= b.scope.end && out.iter().all(|o| o.name != b.name) {
                out.push(b);
            }
        }
        out
    }

    /// The parameter `name` of what the site with this index declares, or the field of a constructor, in
    /// [`Names::binders`]: what `name` means in `f(name = 1)`.
    pub fn parameter(&self, site: usize, name: &str) -> Option<usize> {
        let s = self.sites.get(site)?;
        let whole = if s.kind == SiteKind::Constructor { &self.items.get(s.item)?.span } else { &s.whole };
        let named = |roles: [Role; 2]| {
            let of = move |b: &Binder| roles.contains(&b.role) && b.name == name && whole.start <= b.at.start && b.at.end <= whole.end;
            self.binders.iter().enumerate().filter(move |(_, b)| of(b))
        };
        if let Some((i, _)) = named([Role::Field(site); 2]).next() {
            return Some(i);
        }
        // One of C that comes back is a parameter, too.
        let own = [Role::Parameter, Role::Result(s.item)];
        // Those of a function in it end before its own do.
        let end = named(own).map(|(_, b)| b.scope.end).max()?;
        named(own).find(|(_, b)| b.scope.end == end).map(|(i, _)| i)
    }

    /// The comment lines directly above byte `at`, where a declaration starts.
    pub fn comment_above(&self, at: usize) -> String {
        let mut lines = Vec::new();
        let start = self.text[..at].rfind('\n').map_or(0, |i| i + 1);
        for line in self.text[..start].lines().rev() {
            let Some(comment) = line.trim_start().strip_prefix("//") else { break };
            lines.push(comment.strip_prefix(' ').unwrap_or(comment).trim_end());
        }
        lines.reverse();
        lines.join("\n")
    }

    /// How `site` is declared, on its own: a member without the rest of its owner.
    pub fn declaration(&self, site: &Site) -> String {
        let own = &self.text[site.whole.clone()];
        match site.kind {
            SiteKind::Constructor => own.to_string(),
            SiteKind::Operation => format!("{}{own}", site.name.strip_suffix(&self.text[site.at.clone()]).unwrap_or_default()),
            _ => self.signature(site.item).to_string(),
        }
    }

    /// The result of the function `item` where that is a name with or without arguments, such as
    /// `i64` or `list.List(T)`: that name.
    pub fn plain_result(&self, item: usize) -> Option<String> {
        let item = &self.items[item];
        let tok = |i: usize| self.tokens[..item.tokens.end].get(i).map(|t| &t.tok);
        // The token after what is in the brackets at `i`.
        let after = |mut i: usize| {
            let mut depth = 0usize;
            loop {
                match tok(i)? {
                    Tok::LParen => depth += 1,
                    Tok::RParen => depth = depth.checked_sub(1)?,
                    _ => {}
                }
                i += 1;
                if depth == 0 {
                    return Some(i);
                }
            }
        };
        let mut i = item.rest;
        while tok(i)? != &Tok::Arrow {
            i = after(i)?;
        }
        i += 1;
        if tok(i) == Some(&Tok::Ref) {
            i += 1;
            if tok(i) == Some(&Tok::LParen) {
                i = after(i)?;
            }
        }
        let (name, _, mut i) = outline::path(&self.tokens, i)?;
        if tok(i) == Some(&Tok::LParen) {
            i = after(i)?;
        }
        let ends = match tok(i)? {
            Tok::LBrace | Tok::Semi | Tok::Decreases => true,
            Tok::Ident(w) => w == WHERE || w == "needs" || ENDS.contains(&&**w),
            _ => false,
        };
        ends.then_some(name)
    }

    /// The declaration `item` without its body, and a type or a service with what it has.
    pub fn signature(&self, item: usize) -> &str {
        let item = &self.items[item];
        let tokens = &self.tokens[item.rest..item.tokens.end];
        let function = matches!(item.kind, outline::Kind::Fn | outline::Kind::Proc | outline::Kind::Bench);
        if let Some(body) = outline::body(tokens).filter(|_| function) {
            return self.text[item.span.start..range(&tokens[body]).start].trim_end();
        }
        let mut end = item.span.end;
        let mut depth = 0usize;
        // What follows can be of a form that the server does not know.
        for t in tokens {
            match t.tok {
                Tok::Semi if depth == 0 => {
                    end = range(t).start;
                    break;
                }
                Tok::Assign if depth == 0 && item.kind == outline::Kind::Const => {
                    end = range(t).start;
                    break;
                }
                Tok::LParen | Tok::LBrace => depth += 1,
                Tok::RParen | Tok::RBrace => depth = depth.saturating_sub(1),
                _ => {}
            }
            if t.tok == Tok::RBrace && depth == 0 && !function {
                end = range(t).end;
                break;
            }
        }
        self.text[item.span.start..end].trim_end()
    }
}

/// Whether `item` is a declaration of `extern "C"`.
fn of_c(tokens: &[Token], item: &Item) -> bool {
    let first = item.tokens.start;
    tokens[first].tok == Tok::Extern && matches!(tokens.get(first + 1).map(|t| &t.tok), Some(Tok::Str(_)))
}

/// The token after the parameters that start with the `(` at `i`.
fn after_params(tokens: &[Token], i: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (n, t) in tokens.iter().enumerate().skip(i) {
        match t.tok {
            Tok::LParen => depth += 1,
            Tok::RParen => depth = depth.checked_sub(1)?,
            _ => {}
        }
        if depth == 0 {
            return Some(n + 1);
        }
    }
    None
}

/// Whether the `->` of a function of C with something that comes back is at `i`.
fn returns(tokens: &[Token], i: usize) -> bool {
    tokens.get(i).is_some_and(|t| t.tok == Tok::Arrow) && !outline::path(tokens, i + 1).is_some_and(|(ty, ..)| ty == UNIT)
}

struct Scan<'t> {
    /// What other files declare, as far as it matters, and the procs of the group `rec { .. }` around this one.
    globals: &'t HashSet<String>,
    group: Vec<String>,
    tokens: &'t [Token],
    i: usize,
    end: usize,
    item: usize,
    /// The variables in scope, by index in `out.binders`.
    visible: Vec<usize>,
    /// Those of the loops around this place that `continue` gives values, innermost last.
    loops: Vec<Vec<usize>>,
    depth: usize,
    /// The full names of the members that their last part alone means here.
    own: Vec<String>,
    /// The interface of the instance around this place.
    instance: Option<String>,
    out: &'t mut Names,
}

/// The place before the result type of a function, whose conditions come after it but are in scope in it: how many uses
/// and binders there are, and its first byte.
#[derive(Clone, Copy)]
struct Before {
    uses: usize,
    binders: usize,
    at: usize,
}

impl Scan<'_> {
    fn tok(&self) -> &Tok {
        self.ahead(0)
    }

    fn ahead(&self, n: usize) -> &Tok {
        if self.i + n < self.end {
            &self.tokens[self.i + n].tok
        } else {
            &Tok::Eof
        }
    }

    fn eat(&mut self, tok: &Tok) -> bool {
        let found = self.tok() == tok;
        self.i += usize::from(found);
        found
    }

    fn word(&self, n: usize, word: &str) -> bool {
        matches!(self.ahead(n), Tok::Ident(w) if w == word)
    }

    /// Where the last token ends.
    fn before(&self) -> usize {
        range(&self.tokens[self.i - 1]).end
    }

    /// Where the next token starts, or the declaration ends.
    fn here(&self) -> usize {
        if self.i < self.end {
            range(&self.tokens[self.i]).start
        } else {
            range(&self.tokens[self.end - 1]).end
        }
    }

    /// Brings the variable whose name is token `at` into scope. `_` is none.
    fn bind(&mut self, at: usize, role: Role) {
        if let Tok::Ident(name) = &self.tokens[at].tok {
            let binder = Binder { name: name.clone(), at: range(&self.tokens[at]), scope: self.before()..usize::MAX, role };
            if name != "_" {
                self.visible.push(self.out.binders.len());
                self.out.binders.push(binder);
            }
        }
    }

    /// Ends the scopes of the variables after the first `mark`.
    fn leave(&mut self, mark: usize) {
        let end = self.here();
        for i in self.visible.drain(mark..) {
            self.out.binders[i].scope.end = end;
        }
    }

    fn result(&self) -> Before {
        Before { uses: self.out.uses.len(), binders: self.out.binders.len(), at: self.here() }
    }

    fn item(&mut self, item: &Item) {
        if let outline::Kind::Interface | outline::Kind::Instance = item.kind {
            return self.members(item.kind == outline::Kind::Instance);
        }
        if self.tok() == &Tok::LParen {
            self.params(Role::Parameter, false);
            if item.kind == outline::Kind::Proc && of_c(self.tokens, item) {
                self.come_back();
            }
        }
        let result = self.result();
        if item.kind == outline::Kind::Service && self.tok() == &Tok::LBrace {
            self.operations();
        }
        let mut constructors = item.kind == outline::Kind::Type;
        while self.i < self.end {
            let start = self.i;
            match self.tok() {
                Tok::LBrace if constructors => {
                    constructors = false;
                    self.constructors();
                    self.options();
                    if self.word(0, "derive") && self.ahead(1) == &Tok::LParen {
                        self.derives();
                    }
                }
                Tok::Assign if constructors => {
                    constructors = false;
                    self.refinement();
                }
                Tok::LBrace => self.block(),
                _ if self.word(0, WHERE) => self.conditions(Role::Parameter, true, Some(result)),
                Tok::Ident(_) if item.kind == outline::Kind::Proc && self.at_needs() => self.needs(),
                Tok::Ident(_) if item.kind == outline::Kind::Proc && self.at_end() => self.end_(),
                _ => self.expr(true),
            }
            self.i += usize::from(self.i == start);
        }
        self.leave(0);
    }

    /// An interface behind its name, or an instance behind its word.
    fn members(&mut self, instance: bool) {
        let owner = if instance {
            let owner = self.unhidden_name();
            // `(D(T: Own))`.
            self.eat(&Tok::LParen);
            let before = self.out.uses.len();
            self.path(UseKind::Path { variable: None });
            if let Some(of) = self.out.uses.get(before) {
                self.out.instances.push((owner.clone(), of.path.clone()));
            }
            if self.tok() == &Tok::LParen {
                self.params(Role::Parameter, false);
            }
            self.eat(&Tok::RParen);
            let members =
                self.out.sites.iter().filter(|s| s.kind == SiteKind::Operation && s.name.rsplit_once('.').is_some_and(|(o, _)| o == owner));
            self.own = members.map(|s| s.name.clone()).collect();
            self.instance = Some(owner.clone());
            owner
        } else {
            if self.tok() == &Tok::LParen {
                self.params(Role::Parameter, false);
            }
            self.out.items[self.item].name.clone().map(|n| n.0).unwrap_or_default()
        };
        if self.word(0, WHERE) {
            self.conditions(Role::Parameter, true, None);
        }
        if self.word(0, "by") {
            self.contextual();
            if self.word(0, "derive") {
                self.contextual();
            }
            self.eat(&Tok::Semi);
        }
        self.eat(&Tok::LBrace);
        while self.i < self.end && self.tok() != &Tok::RBrace {
            let start = self.i;
            if self.word(0, "law") {
                self.contextual();
            } else {
                self.eat(&Tok::Fn);
            }
            let Tok::Ident(name) = self.tok() else {
                self.i = self.i.max(start + 1);
                continue;
            };
            let (name, at) = (format!("{owner}.{name}"), range(&self.tokens[self.i]));
            self.i += 1;
            let index = self.out.sites.len();
            if instance {
                self.out.uses.push(Use { kind: UseKind::Operation, path: name.clone(), parts: vec![at] });
            } else {
                self.out.site(Site { name: name.clone(), kind: SiteKind::Operation, at: at.clone(), item: self.item, whole: at });
            }
            let mark = self.visible.len();
            if self.tok() == &Tok::LParen {
                self.params(Role::Parameter, instance);
            }
            let result = self.result();
            if self.eat(&Tok::Arrow) {
                self.expr(true);
            }
            if self.word(0, WHERE) {
                self.conditions(Role::Parameter, true, Some(result));
            }
            if let Some(site) = self.out.sites.get_mut(index) {
                site.whole.end = range(&self.tokens[self.i - 1]).end;
            }
            if !self.own.contains(&name) {
                self.own.push(name);
            }
            if self.eat(&Tok::Decreases) {
                self.expr(true);
            }
            if self.tok() == &Tok::LBrace {
                self.block();
            }
            self.leave(mark);
            self.eat(&Tok::Semi);
        }
        self.eat(&Tok::RBrace);
        self.leave(0);
    }

    /// After the parameters of a function of C: which of them are fields of its `Result`.
    fn come_back(&mut self) {
        let comes_back = |b: &&usize| {
            let at = self.out.binders[**b].at.start;
            let name = self.tokens.partition_point(|t| range(t).start < at);
            outline::path(&self.tokens[..self.end], name + 2).is_some_and(|(ty, ..)| matches!(&*ty, "c.out" | "c.inout"))
        };
        let found: Vec<usize> = self.visible.iter().filter(comes_back).copied().collect();
        if found.len() + usize::from(returns(&self.tokens[..self.end], self.i)) > 1 {
            for b in found {
                self.out.binders[b].role = Role::Result(self.item);
            }
        }
    }

    /// `= T where c derive (..)` of a type.
    fn refinement(&mut self) {
        self.i += 1;
        self.expr(true);
        if self.word(0, WHERE) {
            let uses = self.out.uses.len();
            self.conditions(Role::Parameter, false, None);
            let is_self = |u: &Use| matches!(u.kind, UseKind::Path { variable: None }) && u.path.split('.').next() == Some("self");
            for u in self.out.uses[uses..].iter().filter(|u| is_self(u)) {
                self.out.words.push(u.parts[0].clone());
            }
        }
        self.eat(&Tok::Semi);
        self.options();
        if self.word(0, "derive") && self.ahead(1) == &Tok::LParen {
            self.derives();
        }
    }

    /// `where c, name: c`, at the word. Without `list` there is one condition. They are in scope in `result`, too, if
    /// it is that of a function.
    fn conditions(&mut self, role: Role, list: bool, result: Option<Before>) {
        let (uses, binders) = (self.out.uses.len(), self.out.binders.len());
        self.out.wheres.push(range(&self.tokens[self.i]));
        self.i += 1;
        loop {
            let name = self.i;
            let named = matches!(self.tok(), Tok::Ident(_)) && self.ahead(1) == &Tok::Colon;
            // `where T: Ord` is about the parameter `T` and gives nothing a name.
            let bound = named && matches!(self.tok(), Tok::Ident(n) if self.is_type_parameter(n));
            if bound {
                self.path(UseKind::Path { variable: None });
                self.i += 1;
            }
            let named = named && !bound;
            self.i += if named { 2 } else { 0 };
            self.expr(true);
            if named {
                let new = self.out.binders.len();
                self.bind(name, role);
                if let (Some(result), Some(binder)) = (result, self.out.binders.get_mut(new)) {
                    binder.scope.start = result.at;
                    // A variable of the result type itself is nearer.
                    let outside = |v: usize| v < result.binders || v >= binders;
                    for u in &mut self.out.uses[result.uses..uses] {
                        if let UseKind::Path { variable } = &mut u.kind {
                            if u.path.split('.').next() == Some(&*binder.name) && variable.is_none_or(outside) {
                                *variable = Some(new);
                            }
                        }
                    }
                }
            }
            if !list || !self.eat(&Tok::Comma) || self.at_needs() {
                return;
            }
        }
    }

    fn at_needs(&self) -> bool {
        self.word(0, "needs") && matches!(self.ahead(1), Tok::Ident(_))
    }

    /// `needs S, T(A)`.
    fn needs(&mut self) {
        self.contextual();
        while matches!(self.tok(), Tok::Ident(_)) {
            self.service();
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
    }

    fn at_end(&self) -> bool {
        ENDS.iter().any(|w| self.word(0, w))
    }

    /// `ends`, `ends by m` or `forever`, before the body of a proc or of a loop.
    fn end_(&mut self) {
        let by = self.word(0, "ends");
        self.contextual();
        if by && self.word(0, "by") {
            self.contextual();
            self.expr(true);
        }
    }

    /// A word that is no name here.
    fn contextual(&mut self) {
        self.out.words.push(range(&self.tokens[self.i]));
        self.i += 1;
    }

    /// The name of a service and its arguments. Returns the name.
    fn service(&mut self) -> String {
        let count = self.out.uses.len();
        let name = self.unhidden();
        self.out.services.extend(self.out.uses.get(count).map(Use::at));
        name
    }

    /// A name that no variable hides, and arguments. Returns the name.
    fn unhidden(&mut self) -> String {
        let name = self.unhidden_name();
        if self.eat(&Tok::LParen) {
            self.list(None);
        }
        name
    }

    fn unhidden_name(&mut self) -> String {
        let count = self.out.uses.len();
        self.path(UseKind::Path { variable: None });
        let mut name = String::new();
        if let Some(u) = self.out.uses[count..].first_mut() {
            u.kind = UseKind::Path { variable: None };
            name.clone_from(&u.path);
        }
        name
    }

    /// The `{ op(x: A) -> R = p, .. }` of a service.
    fn operations(&mut self) {
        self.i += 1;
        let owner = self.out.items[self.item].name.clone().map(|n| n.0).unwrap_or_default();
        while !matches!(self.tok(), Tok::RBrace | Tok::Eof) {
            let Tok::Ident(name) = self.tok() else {
                self.i += 1;
                continue;
            };
            let (name, at) = (format!("{owner}.{name}"), range(&self.tokens[self.i]));
            self.i += 1;
            let index = self.out.sites.len();
            self.out.site(Site { name, kind: SiteKind::Operation, at: at.clone(), item: self.item, whole: at });
            let mark = self.visible.len();
            if self.tok() == &Tok::LParen {
                self.params(Role::Parameter, false);
            }
            let result = self.result();
            if self.eat(&Tok::Arrow) {
                self.expr(false);
            }
            if self.word(0, WHERE) {
                self.conditions(Role::Parameter, false, Some(result));
            }
            self.leave(mark);
            if self.eat(&Tok::Assign) && matches!(self.tok(), Tok::Ident(_)) {
                self.path(UseKind::Path { variable: None });
            }
            self.out.sites[index].whole.end = self.before();
        }
        self.eat(&Tok::RBrace);
    }

    /// `provide S { op(x) => e, .. }, T = m(a) { .. }`, as far as it is there.
    fn provide(&mut self) {
        self.contextual();
        while matches!(self.tok(), Tok::Ident(_)) {
            let service = self.service();
            if self.eat(&Tok::Assign) {
                if matches!(self.tok(), Tok::Ident(_)) {
                    let module = self.unhidden();
                    self.out.provided.push((service, module));
                }
            } else if self.tok() == &Tok::LBrace {
                self.given(&service);
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        if self.tok() == &Tok::LBrace {
            self.block();
        }
    }

    /// `{ op(x) => e, .. }` for `service`.
    fn given(&mut self, service: &str) {
        self.depth += 1;
        self.i += 1;
        let from = self.before();
        while !matches!(self.tok(), Tok::RBrace | Tok::Eof) && self.depth < MAX_DEPTH {
            let start = self.i;
            if let Tok::Ident(name) = self.tok() {
                let (path, parts) = (format!("{service}.{name}"), vec![range(&self.tokens[start])]);
                self.out.uses.push(Use { kind: UseKind::Operation, path, parts });
                self.i += 1;
                let mark = self.visible.len();
                let mut names = Vec::new();
                if self.eat(&Tok::LParen) {
                    while matches!(self.tok(), Tok::Ident(_) | Tok::Comma) {
                        if self.tok() != &Tok::Comma {
                            names.push(self.i);
                        }
                        self.i += 1;
                    }
                    self.eat(&Tok::RParen);
                }
                if self.eat(&Tok::FatArrow) {
                    for n in names {
                        self.bind(n, Role::Parameter);
                    }
                    self.expr(false);
                }
                self.leave(mark);
            }
            self.i += usize::from(self.i == start);
        }
        self.out.given.push(from..self.here());
        self.eat(&Tok::RBrace);
        self.depth -= 1;
    }

    /// `(mult x: T, ..)`, whose variables stay in scope; in a lambda, `x` alone. Something else in
    /// the brackets is an expression.
    fn params(&mut self, role: Role, lambda: bool) {
        self.i += 1;
        loop {
            match self.tok() {
                Tok::RParen => {
                    self.i += 1;
                    return;
                }
                Tok::Eof | Tok::RBrace => return,
                Tok::Ghost | Tok::Ref | Tok::Comma => self.i += 1,
                Tok::At => self.options(),
                Tok::Ident(_) if self.ahead(1) == &Tok::Colon => {
                    let name = self.i;
                    self.i += 2;
                    self.expr(false);
                    self.bind(name, role);
                }
                Tok::Ident(_) if lambda && matches!(self.ahead(1), Tok::Comma | Tok::RParen) => {
                    self.i += 1;
                    self.bind(self.i - 1, role);
                }
                Tok::Ident(_) if !lambda && self.word(0, "by") && matches!(self.ahead(1), Tok::Ident(_)) => {
                    self.contextual();
                    // A parameter of that name is something else.
                    self.unhidden_name();
                }
                _ => {
                    let start = self.i;
                    self.expr(false);
                    self.i += usize::from(self.i == start);
                }
            }
        }
    }

    fn constructors(&mut self) {
        self.i += 1;
        let owner = self.out.items[self.item].name.clone().map(|n| n.0);
        loop {
            match self.tok() {
                Tok::RBrace => {
                    self.i += 1;
                    return;
                }
                Tok::Eof => return,
                Tok::Ident(name) => {
                    let at = range(&self.tokens[self.i]);
                    let name = format!("{}.{name}", owner.as_deref().unwrap_or_default());
                    self.i += 1;
                    let index = self.out.sites.len();
                    self.out.site(Site { name, kind: SiteKind::Constructor, at: at.clone(), item: self.item, whole: at.clone() });
                    let mark = self.visible.len();
                    if self.tok() == &Tok::LParen {
                        self.params(Role::Field(index), false);
                    }
                    self.options();
                    if self.word(0, WHERE) {
                        self.conditions(Role::Field(index), false, None);
                    }
                    self.leave(mark);
                    self.out.sites[index].whole.end = self.before();
                }
                _ => self.i += 1,
            }
        }
    }

    /// `@name @word.name(e, ..)`, as far as it is there. What is in the brackets can go into what a `derive` makes, so its
    /// names count.
    fn options(&mut self) {
        while self.eat(&Tok::At) {
            while matches!(self.tok(), Tok::Ident(_) | Tok::Dot) {
                self.i += 1;
            }
            if self.eat(&Tok::LParen) {
                while !matches!(self.tok(), Tok::RParen | Tok::RBrace | Tok::Eof) {
                    let start = self.i;
                    self.expr(false);
                    self.eat(&Tok::Comma);
                    self.i += usize::from(self.i == start);
                }
                self.eat(&Tok::RParen);
            }
        }
    }

    /// `derive (free, eq)`, as far as it is there.
    fn derives(&mut self) {
        let keyword = range(&self.tokens[self.i]);
        self.i += 2;
        let from = self.before();
        let owner = self.out.items[self.item].name.clone().map(|n| n.0);
        let mut words = Vec::new();
        while let Tok::Ident(_) | Tok::Comma = self.tok() {
            if let Tok::Ident(word) = self.tok().clone() {
                let at = range(&self.tokens[self.i]);
                if self.ahead(1) == &Tok::Dot {
                    // The name of a function, as elsewhere.
                    let from = self.i;
                    self.path(UseKind::Path { variable: None });
                    self.i += usize::from(self.i == from);
                    words.push((self.out.text[at.start..self.before()].trim_end().to_string(), at.start..self.before()));
                    continue;
                }
                for (function, certain) in derived(&word) {
                    let name = format!("{}.{function}", owner.as_deref().unwrap_or_default());
                    self.out.site(Site {
                        name,
                        kind: SiteKind::Derived { certain: *certain },
                        at: at.clone(),
                        item: self.item,
                        whole: at.clone(),
                    });
                }
                // `w` is the function `w.derive` of the program.
                if !DERIVE_WORDS.contains(&word.as_str()) {
                    let kind = UseKind::Path { variable: None };
                    self.out.uses.push(Use { kind, path: format!("{word}.derive"), parts: vec![at.clone()] });
                }
                words.push((word, at));
            }
            self.i += 1;
        }
        self.out.clauses.push(Clause { keyword, inside: from..self.here(), words });
        self.eat(&Tok::RParen);
    }

    /// An expression, up to something that cannot belong to it. With `head`, a `{` after a
    /// complete operand ends it too: it starts a body or arms.
    fn expr(&mut self, head: bool) {
        self.depth += 1;
        let mark = self.visible.len();
        // Whether an operand comes next, and whether it is a `proc(..) -> T`, which can have a
        // condition.
        let (mut expect, mut proc_type) = (true, None);
        while self.depth < MAX_DEPTH {
            match self.tok() {
                Tok::RParen | Tok::RBrace | Tok::Comma | Tok::Semi | Tok::Eof | Tok::Assign | Tok::FatArrow | Tok::Decreases => break,
                // Behind the type of a field.
                Tok::At => break,
                Tok::RBracket | Tok::TextNext(_) | Tok::TextClose(_) => break,
                _ if proc_type.is_some() && self.word(0, WHERE) => {
                    self.conditions(Role::Parameter, false, proc_type);
                    (expect, proc_type) = (false, None);
                }
                Tok::With if !expect && self.ahead(1) == &Tok::LBrace => self.changed(),
                Tok::Ident(_) if !expect && self.word(0, "in") => {
                    self.contextual();
                    expect = true;
                }
                Tok::With | Tok::As | Tok::Returns | Tok::Else | Tok::Let | Tok::Colon => break,
                Tok::LBrace if head && !expect => break,
                Tok::Question if !expect && vow_syntax::passes_on(self.tokens, self.i) => self.i += 1,
                // A second operand starts the next statement or arm.
                Tok::Ident(_) | Tok::Int(_) | Tok::Str(_) | Tok::Float(_) | Tok::True | Tok::False if !expect => break,
                Tok::Universe | Tok::Own | Tok::Auto | Tok::Question | Tok::LBrace | Tok::Match | Tok::If | Tok::Loop if !expect => break,
                Tok::Continue | Tok::Break | Tok::Fn | Tok::Proc if !expect => break,
                Tok::LBrace => {
                    self.block();
                    expect = false;
                }
                Tok::LParen => {
                    let marked = usize::from(matches!(self.ahead(1), Tok::Ghost | Tok::Ref));
                    if expect && matches!(self.ahead(1 + marked), Tok::Ident(_)) && self.ahead(2 + marked) == &Tok::Colon {
                        // A function type; the variable is in scope in all that follows.
                        self.params(Role::Parameter, false);
                    } else {
                        // `-> ref(a, b) T`: the type comes after it.
                        let lends = self.i > 1 && self.tokens[self.i - 1].tok == Tok::Ref && self.tokens[self.i - 2].tok == Tok::Arrow;
                        let before = self.i.checked_sub(1).map(|i| range(&self.tokens[i]).end);
                        let of = self.out.uses.last().filter(|u| !expect && Some(u.at().end) == before);
                        let of = of.filter(|u| matches!(&u.kind, UseKind::Path { variable } if variable.is_none() || u.parts.len() > 1));
                        let kind = of.map(|u| UseKind::Argument { of: u.path.clone() });
                        self.i += 1;
                        self.list(kind);
                        if lends && matches!(self.tok(), Tok::Ident(_) | Tok::LParen) && !self.word(0, WHERE) && !self.at_needs() {
                            expect = true;
                            continue;
                        }
                    }
                    expect = false;
                }
                Tok::Continue if self.ahead(1) == &Tok::LParen => {
                    self.i += 2;
                    self.list(Some(UseKind::Path { variable: None }));
                    expect = false;
                }
                Tok::Fn | Tok::Proc if self.ahead(1) == &Tok::LParen => {
                    let proc = self.tok() == &Tok::Proc;
                    self.i += 1;
                    self.params(Role::Parameter, true);
                    proc_type = (proc && self.tok() != &Tok::FatArrow).then(|| self.result());
                    self.i += usize::from(matches!(self.tok(), Tok::FatArrow | Tok::Arrow));
                    expect = true;
                }
                Tok::Match => {
                    self.match_();
                    expect = false;
                }
                Tok::If => {
                    self.if_();
                    expect = false;
                }
                Tok::Loop => {
                    self.loop_();
                    expect = false;
                }
                Tok::Ident(_) if self.word(0, "provide") && matches!(self.ahead(1), Tok::Ident(_)) => {
                    self.provide();
                    expect = false;
                }
                Tok::Ident(_) if self.word(0, "for") && matches!(self.ahead(1), Tok::Ident(_)) => {
                    self.for_();
                    expect = false;
                }
                Tok::Ident(_) => {
                    self.path(UseKind::Path { variable: None });
                    expect = false;
                }
                Tok::Dot => {
                    self.i += 1;
                    if matches!(self.tok(), Tok::Ident(_)) {
                        self.field();
                    }
                    expect = false;
                }
                Tok::TextOpen(_) if !expect => break,
                Tok::TextOpen(_) => {
                    self.text();
                    expect = false;
                }
                Tok::LBracket => {
                    self.i += 1;
                    self.list(None);
                    expect = false;
                }
                Tok::Int(_)
                | Tok::Str(_)
                | Tok::Float(_)
                | Tok::True
                | Tok::False
                | Tok::Universe
                | Tok::Own
                | Tok::Auto
                | Tok::Question => {
                    self.i += 1;
                    expect = false;
                }
                // `continue` and `break`, operators, and what does not belong here.
                _ => {
                    self.i += 1;
                    expect = true;
                }
            }
        }
        self.leave(mark);
        self.depth -= 1;
    }

    /// `with { field = e, .. }`, at the `with`.
    fn changed(&mut self) {
        let (value, from) = (self.before(), self.out.uses.len());
        self.i += 2;
        loop {
            let start = self.i;
            match self.tok() {
                Tok::RBrace | Tok::Eof => break,
                Tok::Comma => self.i += 1,
                Tok::Ident(name) => {
                    let (path, parts) = (name.clone(), vec![range(&self.tokens[start])]);
                    self.out.uses.push(Use { kind: UseKind::Changed { value, whole: 0 }, path, parts });
                    self.i += 1;
                    if self.eat(&Tok::Assign) {
                        self.expr(false);
                    }
                }
                _ => self.expr(false),
            }
            self.i += usize::from(self.i == start);
        }
        self.eat(&Tok::RBrace);
        let end = self.before();
        for u in &mut self.out.uses[from..] {
            if let UseKind::Changed { value: of, whole } = &mut u.kind {
                if *of == value {
                    *whole = end;
                }
            }
        }
    }

    /// `$"a {x} b"`, at its first part.
    fn text(&mut self) {
        while let Tok::TextOpen(_) | Tok::TextNext(_) = self.tok() {
            self.i += 1;
            self.expr(false);
        }
        self.i += usize::from(matches!(self.tok(), Tok::TextClose(_)));
    }

    /// What is left of a list of expressions, with its `)` or `]`. `named` is what a name before one of them is:
    /// that of a parameter, or a variable of the loop.
    fn list(&mut self, named: Option<UseKind>) {
        loop {
            let start = self.i;
            if let (Tok::Ident(name), Tok::Assign, Some(kind)) = (self.tok(), self.ahead(1), &named) {
                let kind = match kind {
                    UseKind::Path { .. } => {
                        let own = self.loops.last().into_iter().flatten().copied();
                        UseKind::Path { variable: own.into_iter().find(|b| self.out.binders[*b].name == *name) }
                    }
                    k => k.clone(),
                };
                if name != "_" && kind != (UseKind::Path { variable: None }) {
                    let (path, parts) = (name.clone(), vec![range(&self.tokens[start])]);
                    self.out.uses.push(Use { kind, path, parts });
                }
                self.i += 2;
            }
            self.expr(false);
            match self.tok() {
                Tok::RParen | Tok::RBracket => {
                    self.i += 1;
                    return;
                }
                Tok::Eof | Tok::RBrace => return,
                Tok::Comma => self.i += 1,
                _ => self.i += usize::from(self.i == start),
            }
        }
    }

    fn path(&mut self, kind: UseKind) {
        let start = self.i;
        let Some((path, _, next)) = outline::path(&self.tokens[..self.end], self.i) else { return };
        self.i = next;
        let parts: Vec<_> = (start..next).step_by(2).map(|i| range(&self.tokens[i])).collect();
        let kind = match kind {
            UseKind::Path { .. } => {
                let first = path.split('.').next().unwrap_or_default();
                let variable = self.visible.iter().rev().copied().find(|b| self.out.binders[*b].name == first);
                UseKind::Path { variable: variable.filter(|_| !self.is_type_of_c(&path)) }
            }
            k => k,
        };
        if kind == (UseKind::Path { variable: None }) && !path.contains('.') {
            if let Some(path) = self.member(&path) {
                self.out.uses.push(Use { kind: UseKind::Operation, path, parts });
                return;
            }
        }
        if path != "_" {
            self.out.uses.push(Use { kind, path, parts });
        }
    }

    /// The full name of the member that `name` alone means here.
    fn member(&mut self, name: &str) -> Option<String> {
        if let Some(own) = self.own.iter().find(|o| o.rsplit_once('.').is_some_and(|(_, n)| n == name)) {
            return Some(own.clone());
        }
        let full = format!("{}.{name}", self.instance.as_ref()?);
        if self.globals.contains(&full) {
            return Some(full);
        }
        self.out.shorts.push(full);
        None
    }

    /// Whether `name` is a parameter that stands for a type.
    fn is_type_parameter(&self, name: &str) -> bool {
        let sort = |at: usize| {
            let i = self.tokens.partition_point(|t| range(t).start < at);
            let after = |n: usize| self.tokens.get(i + n).map(|t| &t.tok);
            after(1) == Some(&Tok::Colon) && matches!(after(2), Some(Tok::Own | Tok::Universe))
        };
        self.visible.iter().map(|b| &self.out.binders[*b]).any(|b| b.name == name && sort(b.at.start))
    }

    /// Whether `path` is a word such as `c.int` in the types of an `extern "C"` declaration, where no variable called `c` hides it.
    fn is_type_of_c(&self, path: &str) -> bool {
        let item = &self.out.items[self.item];
        vow_syntax::C_WORDS.iter().any(|w| w.0 == path)
            && of_c(self.tokens, item)
            && self.out.wheres.last().is_none_or(|w| w.start < item.span.start)
    }

    fn field(&mut self) {
        if let Tok::Ident(name) = &self.tokens[self.i].tok {
            let parts = vec![range(&self.tokens[self.i])];
            self.out.uses.push(Use { kind: UseKind::Field, path: name.clone(), parts });
        }
        self.i += 1;
    }

    fn block(&mut self) {
        self.depth += 1;
        self.i += 1;
        let mark = self.visible.len();
        loop {
            let start = self.i;
            match self.tok() {
                Tok::RBrace | Tok::Eof => break,
                Tok::Let => self.let_(),
                Tok::Ident(_) if self.word(0, "par") && self.ahead(1) == &Tok::Let => self.par(),
                Tok::Ident(_) if self.word(0, "spawn") && matches!(self.ahead(1), Tok::Ident(_)) => self.i += 1,
                Tok::Ghost | Tok::Semi => self.i += 1,
                _ => {
                    let from = self.here();
                    self.expr(false);
                    if self.i > start {
                        let value = from..self.before();
                        let last = self.tok() == &Tok::RBrace;
                        let end = if self.tok() == &Tok::Semi { range(&self.tokens[self.i]).end } else { value.end };
                        self.out.steps.push(Step { whole: from..end, value, last });
                    }
                }
            }
            self.i += usize::from(self.i == start);
        }
        self.leave(mark);
        self.eat(&Tok::RBrace);
        self.depth -= 1;
    }

    /// `: T = e`, both optional. Returns the bytes of `e`.
    fn value(&mut self) -> Range<usize> {
        if self.eat(&Tok::Colon) {
            self.expr(false);
        }
        let start = if self.eat(&Tok::Assign) { self.here() } else { self.before() };
        self.expr(false);
        start..self.before().max(start)
    }

    fn word_at(&self, i: usize) -> Option<String> {
        self.tokens.get(i).map(|t| self.out.text[range(t)].to_string())
    }

    fn let_(&mut self) {
        let (first, start) = (self.i, self.here());
        self.i += 1;
        let mut names = Vec::new();
        let mut role = Role::Variable;
        // The constructors with an arm, if it is a pattern.
        let mut covered = Vec::new();
        if matches!(self.tok(), Tok::Ident(_)) && matches!(self.ahead(1), Tok::LParen | Tok::Dot) {
            covered.extend(self.word_at(self.i));
            self.pattern(true, &mut names);
            role = Role::Pattern;
        } else if matches!(self.tok(), Tok::Ident(_)) {
            names.push(self.i);
            self.i += 1;
        }
        let head = start..self.before();
        let value = self.value();
        let mut arms = value.end..value.end;
        if self.eat(&Tok::Else) && self.tok() == &Tok::LBrace {
            let open = self.here();
            self.arms(&mut covered);
            arms = open..self.before();
        }
        let single = if role == Role::Variable { names.first().copied() } else { None };
        let of = value.clone();
        if role == Role::Pattern {
            self.out.matches.push(Match { head, value, arms, covered });
        }
        self.eat(&Tok::Semi);
        if let Some(name) = single {
            let ghost = first.checked_sub(1).map(|i| &self.tokens[i]).filter(|t| t.tok == Tok::Ghost);
            let named = !matches!(&self.tokens[name].tok, Tok::Ident(n) if n == "_");
            self.out.lets.push(Let {
                whole: ghost.map_or(start, |t| range(t).start)..self.before(),
                ghost: ghost.is_some(),
                name: range(&self.tokens[name]),
                binder: named.then_some(self.out.binders.len()),
                value: of,
            });
        }
        for n in names {
            self.bind(n, role);
        }
    }

    fn par(&mut self) {
        self.i += 2;
        let mut names = Vec::new();
        while matches!(self.tok(), Tok::Ident(_)) {
            names.push(self.i);
            self.i += 1;
            self.value();
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.eat(&Tok::Semi);
        for n in names {
            self.bind(n, Role::Variable);
        }
    }

    /// A pattern, whose variables go to `names` as tokens. A name alone is a constructor when it
    /// is the whole pattern (`outer`).
    fn pattern(&mut self, outer: bool, names: &mut Vec<usize>) {
        self.depth += 1;
        match self.tok() {
            Tok::Ident(n) if matches!(self.ahead(1), Tok::LParen | Tok::Dot) || (outer && n != "_") => {
                self.path(UseKind::Constructor);
                if self.eat(&Tok::LParen) {
                    while self.depth < MAX_DEPTH {
                        let start = self.i;
                        match self.tok() {
                            Tok::RParen => break,
                            Tok::Eof | Tok::RBrace | Tok::FatArrow | Tok::Assign => break,
                            Tok::Comma => self.i += 1,
                            _ => self.pattern(false, names),
                        }
                        self.i += usize::from(self.i == start);
                    }
                    self.eat(&Tok::RParen);
                }
            }
            Tok::Ident(_) => {
                names.push(self.i);
                self.i += 1;
            }
            Tok::True | Tok::False | Tok::Str(_) | Tok::Int(_) | Tok::Minus => self.i += 1,
            _ => {}
        }
        self.depth -= 1;
    }

    /// `with NAME`.
    fn proof(&mut self) {
        if self.eat(&Tok::With) && matches!(self.tok(), Tok::Ident(_)) {
            self.i += 1;
            self.bind(self.i - 1, Role::Proof);
        }
    }

    fn match_(&mut self) {
        let start = self.here();
        self.i += 1;
        self.eat(&Tok::Ref);
        let value = self.here();
        self.expr(true);
        let value = value..self.before().max(value);
        let mark = self.visible.len();
        if self.eat(&Tok::As) && matches!(self.tok(), Tok::Ident(_)) {
            self.i += 1;
        }
        let as_name = (self.tokens[self.i - 2].tok == Tok::As).then_some(self.i - 1);
        // Both names are in scope only behind the other parts.
        let with = self.tok() == &Tok::With;
        if with {
            self.i += 1 + usize::from(matches!(self.ahead(1), Tok::Ident(_)));
        }
        let proof = (with && self.tokens[self.i - 2].tok == Tok::With).then_some(self.i - 1);
        if self.eat(&Tok::Returns) {
            if let Some(n) = as_name {
                self.bind(n, Role::Variable);
            }
            self.expr(true);
            self.leave(mark);
        }
        if let Some(n) = proof {
            self.bind(n, Role::Proof);
        }
        if self.tok() == &Tok::LBrace {
            let (head, open) = (start..self.before(), self.here());
            let mut covered = Vec::new();
            self.arms(&mut covered);
            self.out.matches.push(Match { head, value, arms: open..self.before(), covered });
        }
        self.leave(mark);
    }

    fn arms(&mut self, covered: &mut Vec<String>) {
        self.depth += 1;
        self.i += 1;
        loop {
            let start = self.i;
            match self.tok() {
                Tok::RBrace | Tok::Eof => break,
                Tok::Comma => self.i += 1,
                _ => {
                    let mut names = Vec::new();
                    self.pattern(true, &mut names);
                    covered.extend(self.word_at(start));
                    // Without the arrow it is no arm yet.
                    let mark = self.visible.len();
                    let alone = self.i == start + 1;
                    if self.eat(&Tok::FatArrow) {
                        for n in names {
                            self.bind(n, Role::Pattern);
                        }
                    }
                    let (scope, uses) = (self.before(), self.out.uses.len());
                    self.expr(false);
                    self.leave(mark);
                    let last = self.tok() == &Tok::RBrace || (self.tok() == &Tok::Comma && self.ahead(1) == &Tok::RBrace);
                    if alone && last {
                        self.whole_value(start, scope, uses);
                    }
                }
            }
            self.i += usize::from(self.i == start);
        }
        self.eat(&Tok::RBrace);
        self.depth -= 1;
    }

    /// Makes the pattern of the last arm, token `at` alone, a variable when the arm uses the name and nothing else has it.
    /// The uses from `uses` on are those in the arm.
    fn whole_value(&mut self, at: usize, scope: usize, uses: usize) {
        let Tok::Ident(name) = &self.tokens[at].tok else { return };
        // `name.f` is what is declared with this name, as far as there is such a thing. A constant is not: it does not
        // hide the field of a variable.
        let declared = |path: &str| {
            let is = |s: &Site| s.name == path && !(s.kind == SiteKind::Const && path.contains('.'));
            let here = self.out.sites.iter().any(is) || self.group.iter().any(|n| n == path);
            here || self.globals.contains(path)
        };
        let found = self.out.uses.iter().enumerate().skip(uses);
        let found = found.filter(|(_, u)| u.kind == (UseKind::Path { variable: None }) && u.path.split('.').next() == Some(name));
        let found: Vec<usize> = found.filter(|(_, u)| !declared(&u.path)).map(|(i, _)| i).collect();
        if name == "_" || declared(name) || found.is_empty() {
            return;
        }
        let new = self.out.binders.len();
        for i in found {
            self.out.uses[i].kind = UseKind::Path { variable: Some(new) };
            self.out.wholes.push(self.out.uses[i].path.clone());
        }
        let place = range(&self.tokens[at]);
        let arm = self.out.uses.iter().rposition(|u| u.kind == UseKind::Constructor && u.at() == place);
        arm.into_iter().for_each(|i| drop(self.out.uses.remove(i)));
        self.out.binders.push(Binder { name: name.clone(), at: place, scope: scope..self.here(), role: Role::Pattern });
        self.out.wholes.push(name.clone());
    }

    fn if_(&mut self) {
        self.depth += 1;
        let start = self.here();
        self.i += 1;
        let condition = self.here();
        self.expr(true);
        let condition = condition..self.before().max(condition);
        let mark = self.visible.len();
        self.proof();
        let then = self.here();
        let whole = self.tok() == &Tok::LBrace;
        if whole {
            self.block();
        }
        let then = then..self.before().max(then);
        let mut other = None;
        if self.eat(&Tok::Else) && self.depth < MAX_DEPTH {
            let from = self.here();
            match self.tok() {
                Tok::If => self.if_(),
                Tok::LBrace => self.block(),
                _ => {}
            }
            other = Some(from..self.before().max(from));
        }
        if whole {
            self.out.ifs.push(If { whole: start..self.before(), condition, then, other });
        }
        self.leave(mark);
        self.depth -= 1;
    }

    fn loop_(&mut self) {
        let start = self.here();
        self.i += 1;
        let inside = self.before();
        let mark = self.visible.len();
        if self.eat(&Tok::LParen) {
            loop {
                let start = self.i;
                match self.tok() {
                    Tok::RParen | Tok::Eof | Tok::RBrace => break,
                    Tok::Ghost | Tok::Ref | Tok::Comma => self.i += 1,
                    Tok::Ident(_) if self.ahead(1) == &Tok::Colon => {
                        self.i += 2;
                        self.expr(false);
                        if self.eat(&Tok::Assign) {
                            // An initial value is outside the loop.
                            let own = self.visible.split_off(mark);
                            self.expr(false);
                            self.visible.extend(own);
                        }
                        self.bind(start, Role::Variable);
                    }
                    _ => self.expr(false),
                }
                self.i += usize::from(self.i == start);
            }
            self.eat(&Tok::RParen);
        }
        let own = self.visible.split_off(mark);
        if self.eat(&Tok::Arrow) {
            self.expr(true);
        }
        self.visible.extend(own);
        if self.word(0, WHERE) {
            self.conditions(Role::Variable, true, None);
        }
        if self.at_end() {
            self.end_();
        }
        if self.tok() == &Tok::LBrace {
            let open = self.here();
            self.loops.push(self.visible[mark..].to_vec());
            self.block();
            self.loops.pop();
            let end = self.before();
            self.out.loops.push(Loop { whole: start..end, inside: inside..end, body: open..end, each: None });
        }
        self.leave(mark);
    }

    /// `for x in a..b with s: T = e where c { .. }`, at the `for`.
    fn for_(&mut self) {
        let start = self.here();
        self.contextual();
        let mark = self.visible.len();
        let name = self.i;
        self.i += 1;
        if self.word(0, "in") {
            self.contextual();
            self.expr(true);
        }
        let mut carried = None;
        if self.eat(&Tok::With) && matches!(self.tok(), Tok::Ident(_)) {
            carried = Some(self.i);
            self.i += 1;
            if self.eat(&Tok::Colon) {
                self.expr(false);
            }
            if self.eat(&Tok::Assign) {
                self.expr(true);
            }
        }
        // The bounds and the first value are outside.
        let each = self.out.binders.len();
        self.bind(name, Role::Variable);
        let first = self.visible.len();
        if let Some(n) = carried {
            self.bind(n, Role::Variable);
        }
        // `continue` gives only what goes from one round to the next.
        let own = self.visible[first..].to_vec();
        if self.word(0, WHERE) {
            self.conditions(Role::Variable, true, None);
        }
        if self.tok() == &Tok::LBrace {
            let open = self.here();
            self.loops.push(own);
            self.block();
            self.loops.pop();
            let (end, inside) = (self.before(), range(&self.tokens[name]).start);
            let each = Some(each).filter(|i| self.out.binders.get(*i).is_some_and(|b| b.at.start == inside));
            self.out.loops.push(Loop { whole: start..end, inside: inside..end, body: open..end, each });
        }
        self.leave(mark);
    }
}
