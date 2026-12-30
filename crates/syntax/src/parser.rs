//! Recursive-descent parser for the grammar of `docs/LANGUAGE.md` section 3.
//!
//! The imports at the top of a file are parsed first. Each declaration is parsed on its
//! own. On the first error the declaration is abandoned and parsing resumes at the next
//! top-level `type`, `proc`, `axiom`, `extern`, `export`, `builtin`, `import STRING` or
//! `fn NAME`. A few errors that do not disturb the structure (`ref` where it is not
//! allowed, `decreases` on a proc, a string that is not UTF-8) are reported without
//! abandoning the declaration.

use crate::ast::*;
use crate::codes;
use crate::foreign::Declared;
use crate::habits;
use crate::lexer::{Tok, Token};
use crate::patterns::{self, Case, Pattern, Spent};
use crate::Import;
use std::rc::Rc;
use vow_core::builtins::{BOOL, I64, PROC, REFINED, REFINED_VALUE, UNIT, UNIT_UNIT, USE, WITHOUT};
use vow_core::{Diag, Ends, FnKind, Link, Mult, Sort, Span};

/// The deepest the parser recurses (parentheses, blocks, arms, `->`, unary `-`, ...).
/// Operator chains, argument lists and block statements are parsed with loops into flat
/// vectors, so they do not count here; `depth::MAX_CORE_DEPTH` bounds the core terms
/// they turn into.
pub const MAX_NESTING: u32 = 256;

/// The error for an expression with more levels.
pub fn too_deep(span: Span) -> Diag {
    let message = format!("expression nested too deeply: expected at most {MAX_NESTING} nested levels, found more");
    Diag::new(codes::NESTING_TOO_DEEP, span, message)
}
/// The largest universe level that can be written. `Type(n)` has type `Type(n + 1)`, which
/// must also be representable.
pub const MAX_LEVEL: u32 = u32::MAX - 1;

/// What is known about a declaration whose parse failed, so that it can still be added
/// to the globals and later references to it do not cascade.
#[derive(Debug)]
pub struct Header {
    pub name: String,
    pub kind: HeaderKind,
}

#[derive(Debug)]
pub enum HeaderKind {
    Data {
        params: u32,
        ctors: Vec<(String, u32)>,
    },
    /// A `fn`, `proc`, `extern proc` or `builtin fn`/`proc`.
    Fn {
        kind: FnKind,
        params: u32,
        /// Whether a `decreases` measure was seen, which also declares `NAME.unfold`.
        decreases: bool,
    },
    Axiom,
    /// A `const`; whether it is a table.
    Const {
        table: bool,
    },
    TypeConst {
        params: u32,
    },
    Service,
    Interface,
}

/// The word before conditions. Not a keyword: it stands only where no name can.
const WHERE: &str = "where";

const ONE_CONDITION: &str =
    "hint: a constructor has one condition after `where`; join several with `&&`, or write them as fields `ghost h: c`";
const OPTIONS_FIRST: &str = "hint: the options of a constructor stand before its `where`: `add(n: i64) @name(\"x\") where 0 < n`";
/// The same for the operation of a service.
const ONE_CONDITION_OF_OPERATION: &str =
    "hint: an operation has one condition after `where`; join several with `&&`, or write them as parameters `ghost h: c`";
/// Starts the services of a proc. Not a keyword.
const NEEDS: &str = "needs";
/// These start a declaration where a name follows. None is a keyword.
const SERVICE: &str = "service";
const INTERFACE: &str = "interface";
const INSTANCE: &str = "instance";
/// A member of an interface that is proved. Not a keyword.
const LAW: &str = "law";
/// `ends` and `ends by m`, of a proc; the second one of a loop too.
const ENDS: &str = "ends";
const BY: &str = "by";
const FOREVER: &str = "forever";
const COMPILE: &str = "compile";

/// `let pattern = value else { others };`.
struct LetPattern {
    pattern: Pattern,
    value: Expr,
    others: Vec<Case>,
    span: Span,
}

#[derive(Debug)]
pub enum Item {
    Decl(Box<Decl>),
    /// `rec { .. }`: at least one [`Decl::Fn`], each a proc.
    Group(Vec<Decl>, Span),
    Failed(Option<Header>),
}

/// A name alone in a pattern: a new variable, or as a whole arm a constructor.
#[derive(Debug)]
pub struct PatternName {
    /// The name with the dots that it should not have.
    pub name: Ident,
    /// Whether it can be a constructor: it is a whole arm, and no other one is a number or a string.
    pub constructor: bool,
    /// The match or `let` that it belongs to.
    pub whole: Span,
}

type P<T> = Result<T, ()>;

struct Parser<'a> {
    toks: &'a [Token],
    pos: usize,
    prev_end: u32,
    /// Where the last `if`, `match`, `loop` or block that was read starts and ends.
    closed: (usize, usize),
    /// The number of `e?` in the innermost block so far. The rest of the block is nested in each.
    passed: u32,
    diags: &'a mut Vec<Diag>,
    nesting: u32,
    header: Option<Header>,
    /// The options behind the parts of the type being parsed, and the constructor whose fields these are.
    attrs: Vec<Attr>,
    field_of: Option<usize>,
    /// Whether the parameters that are read next can have a `by`: those of a function or a type, and not those of a
    /// function type in them.
    takes_by: bool,
    /// The names alone in the patterns so far.
    names: Vec<PatternName>,
    /// What the patterns of the declaration being parsed have used up.
    spent: Spent,
    /// Whether the next block is the body of `proc main() { .. }`.
    exit: bool,
    /// In the value of a constant: whether there is a list in it.
    lists: Option<bool>,
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// The value of a block without a final expression and of an `else` that is left out:
/// `Unit.unit`, at the empty place where the `}` at `end` starts.
pub(crate) fn nothing(end: Span) -> Expr {
    Expr { kind: ExprKind::Name(UNIT_UNIT.to_string()), span: Span::new(end.file, end.start, end.start) }
}

/// The end of a block of `proc main() { .. }`, which has the exit code 0: the last expression
/// `tail` becomes a statement of the type `Unit`, and then the number. `end` is the empty place
/// where the block ends.
fn exit_code(stmts: &mut Vec<Stmt>, tail: Expr, end: Span) -> Expr {
    if tail.span.start < tail.span.end {
        let (at, name) = (tail.span, Ident { name: "_".into(), span: tail.span });
        let ty = Some(Expr { kind: ExprKind::Global(UNIT), span: at });
        stmts.push(Stmt::Let { ghost: false, name, ty, val: tail, span: at });
    }
    Expr { kind: ExprKind::Int(0), span: end }
}

/// The value `body` of an arm after `else` in a block of `proc main() { .. }`: see [`exit_code`].
fn exit_arm(body: Expr) -> Expr {
    let span = body.span;
    let (mut stmts, tail, end) = match body.kind {
        ExprKind::Block(b) => (b.stmts, *b.tail, span.end.saturating_sub(1)),
        kind => (Vec::new(), Expr { kind, span }, span.end),
    };
    let tail = Box::new(exit_code(&mut stmts, tail, Span::new(span.file, end, end)));
    Expr { kind: ExprKind::Block(Block { stmts, tail }), span }
}

/// How the names of the procs begin that `bench` blocks are. No other declaration can have such a name.
pub const BENCH: &str = "bench \"";
/// The longest name of a measurement, in bytes.
const MAX_BENCH_NAME: usize = 100;

fn is_decl_start(t: &Tok) -> bool {
    matches!(t, Tok::Type | Tok::Fn | Tok::Proc | Tok::Axiom | Tok::Extern | Tok::Export | Tok::Builtin)
}

/// The types of a list in a `const`. Functions of `std/vec.vow` make a value of it.
const TABLE: &str = "vec.Table";
const VECTOR: &str = "vec.Vec";
const ARRAY: &str = "Array";

/// An element of a list in a `const`: a list again, or another expression.
enum Listed {
    List(Vec<Listed>, Span),
    One(Expr),
}

/// `TYPE(..)` with one of the three types above: which one, and its arguments.
fn type_of_list(ty: &mut Expr) -> Option<(&'static str, &mut [Expr])> {
    let ExprKind::Call { callee, groups } = &mut ty.kind else { return None };
    let ExprKind::Name(name) = &callee.kind else { return None };
    let (of, n) = [(TABLE, 2), (VECTOR, 1), (ARRAY, 2)].into_iter().find(|(t, _)| t == name)?;
    match groups.as_mut_slice() {
        [g] if g.args.len() == n => Some((of, &mut g.args)),
        _ => None,
    }
}

fn not_counted(at: Span, text: String) -> Diag {
    Diag::new(codes::CONST_VALUE, at, text).note("hint: `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`")
}

/// A `_` in `ty`, the type of the list `items`, or in the type of its elements, is the number of elements of the first list that is
/// written there. The second checker reads it the same way (`counted` in `read.rs` there), and LANGUAGE.md 3.7 says it.
fn counted(ty: &mut Expr, items: &[Listed], at: Span) {
    let Some((_, args)) = type_of_list(ty) else { return };
    if let Some(count) = args.get_mut(1).filter(|c| matches!(&c.kind, ExprKind::Name(w) if w == "_")) {
        count.kind = length(items.len(), at).kind;
    }
    let Some(of) = args.first_mut() else { return };
    for item in items {
        if let Listed::List(items, at) = item {
            counted(of, items, *at);
        }
    }
}

/// `vec.table_F(args)`.
fn make(f: &str, args: Vec<Expr>, span: Span) -> Expr {
    let callee = Box::new(Expr { kind: ExprKind::Name(format!("vec.table_{f}")), span });
    Expr { kind: ExprKind::Call { callee, groups: vec![ArgGroup::new(args, span)] }, span }
}

fn length(n: usize, span: Span) -> Expr {
    Expr { kind: ExprKind::Int(i64::try_from(n).unwrap_or(i64::MAX)), span }
}

/// How many elements the functions of `std/vec.vow` take that make a table at once.
const AT_ONCE: [usize; 5] = [64, 8, 4, 3, 2];

/// The table of `elements`, all of the type `ty`: as many at once as there is a function for, and those put together in
/// halves, so that the term is neither large nor deep.
fn list(ty: &Expr, elements: Vec<Expr>, span: Span) -> Expr {
    if elements.is_empty() {
        return make("none", vec![ty.clone()], span);
    }
    let (mut parts, mut left) = (Vec::new(), elements.len());
    let mut elements = elements.into_iter();
    while left > 0 {
        let n = AT_ONCE.into_iter().find(|n| *n <= left).unwrap_or(1);
        let some: Vec<Expr> = elements.by_ref().take(n).collect();
        let at = some.first().map_or(span, |first| some.last().map_or(first.span, |last| first.span.to(last.span)));
        let name = if n == 1 { "one".to_string() } else { n.to_string() };
        parts.push((n, make(&name, [ty.clone()].into_iter().chain(some).collect(), at)));
        left -= n;
    }
    while parts.len() > 1 {
        let mut halves = Vec::with_capacity(parts.len().div_ceil(2));
        let mut rest = parts.into_iter();
        while let Some((a, v)) = rest.next() {
            halves.push(match rest.next() {
                Some((b, w)) => (a + b, make("join", vec![ty.clone(), length(a, span), length(b, span), v, w], span)),
                None => (a, v),
            });
        }
        parts = halves;
    }
    parts.pop().map_or_else(|| make("none", vec![ty.clone()], span), |(_, all)| all)
}

/// What stays known of a declaration that is given up after it was parsed.
pub(crate) fn header_of(d: &Decl) -> Header {
    let (name, kind) = match d {
        Decl::Fn { name, constant: true, decreases, .. } => (name, HeaderKind::Const { table: decreases.is_some() }),
        Decl::Fn { name, kind, params, decreases, .. } => {
            let decreases = decreases.is_some() && *kind == FnKind::Total;
            (name, HeaderKind::Fn { kind: *kind, params: count(params.len()), decreases })
        }
        Decl::Extern { name, kind, params, .. } => (name, HeaderKind::Fn { kind: *kind, params: count(params.len()), decreases: false }),
        Decl::Data { name, params, ctors, .. } => {
            let ctors = ctors.iter().map(|c| (c.name.name.clone(), count(c.fields.len()))).collect();
            (name, HeaderKind::Data { params: count(params.len()), ctors })
        }
        Decl::TypeConst { name, params, .. } => (name, HeaderKind::TypeConst { params: count(params.len()) }),
        Decl::Axiom { name, .. } => (name, HeaderKind::Axiom),
        Decl::Service { name, .. } => (name, HeaderKind::Service),
        Decl::Interface { name, .. } => (name, HeaderKind::Interface),
        // Never in a group, which is the only place that asks.
        Decl::Instance(i) => (&i.of, HeaderKind::Interface),
        Decl::Foreign { name, what, .. } => (name, foreign_header(what)),
    };
    Header { name: name.name.clone(), kind }
}

fn foreign_header(d: &Declared) -> HeaderKind {
    match d {
        Declared::Opaque => HeaderKind::TypeConst { params: 0 },
        Declared::Struct(c) => HeaderKind::Data { params: 0, ctors: vec![(c.name.name.clone(), count(c.fields.len()))] },
        Declared::Proc { params, .. } => HeaderKind::Fn { kind: FnKind::Proc, params: count(params.len()), decreases: false },
    }
}

/// Parses the imports at the top of the file and stops at the first other token. Returns
/// the imports and the position of that token.
pub fn imports(toks: &[Token], diags: &mut Vec<Diag>) -> (Vec<Import>, u32) {
    let mut p = Parser::new(toks, diags);
    let imports = p.imports();
    let end = p.span().start;
    (imports, end)
}

/// Parses a whole file. The imports are checked but not returned; see [`imports`].
pub fn parse(toks: &[Token], diags: &mut Vec<Diag>) -> Vec<Item> {
    parse_noting(toks, diags).0
}

/// [`parse`], and the names alone in all patterns.
pub fn parse_noting(toks: &[Token], diags: &mut Vec<Diag>) -> (Vec<Item>, Vec<PatternName>) {
    let mut p = Parser::new(toks, diags);
    p.imports();
    let mut items = Vec::new();
    while !p.at(&Tok::Eof) {
        let start = p.pos;
        if p.at(&Tok::Import) {
            let span = p.span();
            p.diags.push(Diag::new(
                codes::IMPORT_AFTER_DECL,
                span,
                "import not at the top of the file: expected every import before the first \
                 declaration, found `import` after it",
            ));
            if p.import().is_err() {
                p.pos = start + 1;
                p.recover_import();
            }
        } else if is_decl_start(p.cur()) || p.at_named() || p.at_bench() || p.at_const() || p.at_compile() {
            match p.whole_decl() {
                Ok(d) => items.push(Item::Decl(Box::new(d))),
                Err(header) => items.push(Item::Failed(header)),
            }
        } else if p.at_word("rec") {
            p.group(&mut items);
        } else {
            p.error_expected(
                "a declaration (`type`, `fn`, `proc`, `rec`, `service`, `interface`, `instance`, `const`, `bench`, `axiom`, `extern`, `export` or `builtin`)",
            );
            p.pos = start + 1;
            p.recover();
        }
    }
    (items, p.names)
}

impl<'a> Parser<'a> {
    fn new(toks: &'a [Token], diags: &'a mut Vec<Diag>) -> Parser<'a> {
        Parser {
            toks,
            pos: 0,
            prev_end: 0,
            closed: (0, 0),
            passed: 0,
            diags,
            nesting: 0,
            header: None,
            attrs: Vec::new(),
            field_of: None,
            takes_by: false,
            names: Vec::new(),
            spent: Spent::default(),
            exit: false,
            lists: None,
        }
    }

    // ---- imports ----

    /// `import*` at the current position.
    fn imports(&mut self) -> Vec<Import> {
        let mut out = Vec::new();
        while self.at(&Tok::Import) {
            let start = self.pos;
            match self.import() {
                Ok(i) => out.push(i),
                Err(()) => {
                    self.pos = start + 1;
                    self.recover_import();
                }
            }
        }
        out
    }

    /// `"import" STRING ";"`. The import's span is that of the string.
    fn import(&mut self) -> P<Import> {
        self.bump();
        let (path, span) = self.utf8_string("the imported file's path (a string literal)", "an import path")?;
        self.expect(Tok::Semi, "`;`")?;
        Ok(Import { path, span })
    }

    /// Skips to just after the next `;`, or to the next `import` or declaration.
    fn recover_import(&mut self) {
        while !self.at(&Tok::Eof)
            && !self.at(&Tok::Import)
            && !is_decl_start(self.cur())
            && !self.at_group()
            && !self.at_named()
            && !self.at_bench()
            && !self.at_const()
            && !self.at_compile()
        {
            let semi = self.at(&Tok::Semi);
            self.bump();
            if semi {
                return;
            }
        }
    }

    /// A string literal that must be valid UTF-8. Invalid UTF-8 is reported as `E0108`
    /// without abandoning the declaration.
    fn utf8_string(&mut self, expected: &str, what: &str) -> P<(String, Span)> {
        let Tok::Str(bytes) = self.cur() else {
            return self.fail(expected);
        };
        let text = String::from_utf8(bytes.clone());
        let span = self.bump();
        match text {
            Ok(t) => Ok((t, span)),
            Err(e) => {
                self.diags.push(Diag::new(
                    codes::NOT_UTF8,
                    span,
                    format!("{what} must be valid UTF-8: expected UTF-8 text, found an invalid byte sequence"),
                ));
                Ok((String::from_utf8_lossy(e.as_bytes()).into_owned(), span))
            }
        }
    }

    // ---- token helpers ----

    fn tok_at(&self, i: usize) -> &Token {
        // The stream always ends with `Eof`, so the last token is a safe fallback.
        &self.toks[i.min(self.toks.len() - 1)]
    }

    fn cur(&self) -> &Tok {
        &self.tok_at(self.pos).tok
    }

    fn peek(&self, n: usize) -> &Tok {
        &self.tok_at(self.pos + n).tok
    }

    fn span(&self) -> Span {
        self.tok_at(self.pos).span
    }

    fn at(&self, t: &Tok) -> bool {
        self.cur() == t
    }

    fn bump(&mut self) -> Span {
        let span = self.span();
        if !self.at(&Tok::Eof) {
            self.pos += 1;
            self.prev_end = span.end;
        }
        span
    }

    fn eat(&mut self, t: Tok) -> bool {
        if self.at(&t) {
            self.bump();
            true
        } else {
            false
        }
    }

    /// The span from the start of `start` to the end of the last consumed token.
    fn since(&self, start: Span) -> Span {
        Span::new(start.file, start.start, self.prev_end.max(start.start))
    }

    fn error_expected(&mut self, expected: &str) {
        if self.at(&Tok::Error) {
            // Already reported by the lexer.
            return;
        }
        let found = self.cur().describe();
        let span = self.span();
        let mut d = Diag::new(codes::UNEXPECTED_TOKEN, span, format!("expected {expected}, found {found}"));
        d.notes.extend(habits::instead(self.toks, self.pos, expected).map(str::to_string));
        let after_value = self.pos.checked_sub(1).is_some_and(|i| matches!(self.toks[i].tok, Tok::Ident(_) | Tok::RParen | Tok::RBrace));
        if self.at(&Tok::Question) && after_value && self.prev_end < span.start {
            d = d.note("hint: a `?` that passes an error on stands directly behind the value: `f(x)?`");
        }
        self.diags.push(d);
    }

    fn fail<T>(&mut self, expected: &str) -> P<T> {
        self.error_expected(expected);
        Err(())
    }

    fn expect(&mut self, t: Tok, expected: &str) -> P<Span> {
        if self.at(&t) {
            Ok(self.bump())
        } else {
            self.fail(expected)
        }
    }

    fn ident(&mut self, expected: &str) -> P<Ident> {
        if let Tok::Ident(name) = self.cur() {
            let name = name.clone();
            let span = self.bump();
            Ok(Ident { name, span })
        } else {
            self.fail(expected)
        }
    }

    fn recover(&mut self) {
        // `const x: T` in a body is a mistake there, not the next declaration.
        let mut open = 0usize;
        while !self.at(&Tok::Eof) {
            match self.cur() {
                Tok::Ident(_)
                    if self.at_group() || self.at_named() || self.at_bench() || (open == 0 && (self.at_const() || self.at_compile())) =>
                {
                    return
                }
                Tok::LBrace => {
                    open += 1;
                    self.pos += 1;
                }
                Tok::RBrace => {
                    open = open.saturating_sub(1);
                    self.pos += 1;
                }
                Tok::Type | Tok::Axiom | Tok::Extern | Tok::Export | Tok::Builtin => return,
                Tok::Fn | Tok::Proc if matches!(self.peek(1), Tok::Ident(_)) => return,
                Tok::Import if matches!(self.peek(1), Tok::Str(_)) => return,
                _ => self.pos += 1,
            }
        }
    }

    /// Whether a group `rec { proc NAME ..` or `rec { fn NAME ..` starts here. `rec` alone may be a variable, as in
    /// `match rec { .. }`.
    fn at_group(&self) -> bool {
        let member = matches!((self.peek(2), self.peek(3)), (Tok::Export, _) | (Tok::Proc | Tok::Fn, Tok::Ident(_)));
        self.at_word("rec") && *self.peek(1) == Tok::LBrace && member
    }

    /// Whether `service NAME`, `interface NAME` or `instance NAME` starts here. Elsewhere these
    /// words are names, which no other name follows.
    fn at_named(&self) -> bool {
        [SERVICE, INTERFACE, INSTANCE].iter().any(|w| self.at_word(w)) && matches!(self.peek(1), Tok::Ident(_))
    }

    /// Whether `bench "name"` starts here. Elsewhere `bench` is a name, which no text follows.
    fn at_bench(&self) -> bool {
        self.at_word("bench") && matches!(self.peek(1), Tok::Str(_))
    }

    /// Whether `compile fn` starts here. Elsewhere `compile` is a name, which no `fn` follows.
    fn at_compile(&self) -> bool {
        self.at_word(COMPILE) && *self.peek(1) == Tok::Fn
    }

    /// Whether `const NAME :` starts here. Elsewhere `const` is a name.
    fn at_const(&self) -> bool {
        let mut i = 1;
        while matches!(self.peek(i), Tok::Ident(_)) && *self.peek(i + 1) == Tok::Dot {
            i += 2;
        }
        self.at_word("const") && matches!(self.peek(i), Tok::Ident(_)) && *self.peek(i + 1) == Tok::Colon
    }

    // ---- depth limits ----

    fn too_deep(&mut self) -> P<()> {
        self.diags.push(too_deep(self.span()));
        Err(())
    }

    fn enter(&mut self) -> P<()> {
        self.nesting += 1;
        if self.nesting > MAX_NESTING {
            return self.too_deep();
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.nesting = self.nesting.saturating_sub(1);
    }

    // ---- declarations ----

    /// A declaration. After an error what is known about it, and the parser is at the start of
    /// the next one.
    fn whole_decl(&mut self) -> Result<Decl, Option<Header>> {
        let start = self.pos;
        self.nesting = 0;
        self.passed = 0;
        self.header = None;
        self.spent = Spent::default();
        let members = self.at_word(INTERFACE) || self.at_word(INSTANCE);
        self.decl().map_err(|()| {
            if members {
                self.pos = start + 1;
                self.over_members();
                return self.header.take();
            }
            // Step over the declaration's keywords so that recovery does not stop at the `fn`
            // of the same `export fn NAME`, or at the `proc` of `extern "C" proc NAME`.
            let keyword = match (&self.tok_at(start).tok, &self.tok_at(start + 1).tok) {
                (Tok::Extern, Tok::Str(_)) => start + 2,
                (Tok::Export | Tok::Extern | Tok::Builtin, _) => start + 1,
                (Tok::Ident(w), Tok::Fn) if w == COMPILE => start + 1,
                _ => start,
            };
            let there = keyword > start && matches!(self.tok_at(keyword).tok, Tok::Fn | Tok::Proc | Tok::Type);
            self.pos = if there { keyword + 1 } else { start + 1 };
            self.recover();
            self.header.take()
        })
    }

    /// Steps over the rest of an interface or an instance: its members start like declarations.
    fn over_members(&mut self) {
        let next = |p: &Self| is_decl_start(p.cur()) || p.at_named() || p.at_bench() || p.at_const() || p.at_compile() || p.at_group();
        while !matches!(self.cur(), Tok::Eof | Tok::LBrace) && !next(self) {
            self.bump();
        }
        if self.eat(Tok::LBrace) {
            self.pos = self.closing_brace();
            self.eat(Tok::RBrace);
        }
        self.recover();
    }

    /// `"rec" "{" ((export? proc)+ | (export? fn)+) "}"`, at `rec`. If something in it is wrong, each member is a
    /// failed declaration: no body can be checked without the signatures of all.
    fn group(&mut self, items: &mut Vec<Item>) {
        let start = self.bump();
        if self.expect(Tok::LBrace, "`{` to start the group").is_err() {
            return self.recover();
        }
        // An error in a member must not reach the declarations after the group.
        let end = self.closing_brace();
        let (mut members, mut failed, mut stray) = (Vec::new(), false, false);
        let mut first = None;
        while self.pos < end {
            let export = self.at(&Tok::Export);
            let kind = if export { self.peek(1) } else { self.cur() };
            if !is_decl_start(kind) {
                let expected = if export { "`proc` or `fn` after `export`" } else { "a proc, a `fn` or `}`" };
                // Once: what follows is most likely more of the same.
                if !stray {
                    self.error_expected(expected);
                }
                (failed, stray) = (true, true);
                // Over this token, at which recovery could stop again without end.
                self.bump();
                self.recover();
            } else {
                let wanted = first.get_or_insert_with(|| if *kind == Tok::Fn { Tok::Fn } else { Tok::Proc }).clone();
                if *kind != wanted {
                    let (one, all) = if wanted == Tok::Fn { ("fn", "`fn`s") } else { ("proc", "procs") };
                    let msg = format!("a `rec` group of {all}: expected `{one}` or `export {one}`, found {}", kind.describe());
                    let note =
                        "a group holds procs that call each other, or `fn`s with a measure that do; declare everything else before it";
                    self.diags.push(Diag::new(codes::GROUP_MEMBER, self.span(), msg).note(note));
                    failed = true;
                }
                match self.whole_decl() {
                    Ok(d) => members.push(Ok(d)),
                    Err(header) => {
                        members.push(Err(header));
                        failed = true;
                    }
                }
            }
            self.pos = self.pos.min(end);
        }
        if self.expect(Tok::RBrace, "a proc, a `fn` or `}`").is_err() {
            failed = true;
        } else if members.is_empty() && !failed {
            let message = "an empty `rec` group: expected at least one proc or `fn`, found `}`";
            self.diags.push(Diag::new(codes::GROUP_MEMBER, self.since(start), message));
            failed = true;
        }
        if failed {
            items.extend(members.into_iter().map(|m| Item::Failed(m.map_or_else(|h| h, |d| Some(header_of(&d))))));
        } else {
            items.push(Item::Group(members.into_iter().flatten().collect(), self.since(start)));
        }
    }

    /// The position of the `}` that closes the `{` just read, or of the end of the file.
    fn closing_brace(&self) -> usize {
        let mut open = 1;
        let mut at = self.pos;
        loop {
            match self.tok_at(at).tok {
                Tok::LBrace => open += 1,
                Tok::RBrace => open -= 1,
                Tok::Eof => return at,
                _ => {}
            }
            if open == 0 {
                return at;
            }
            at += 1;
        }
    }

    fn decl(&mut self) -> P<Decl> {
        match self.cur() {
            Tok::Type => self.type_decl(),
            Tok::Fn | Tok::Proc => {
                let start = self.span();
                self.fn_decl(start, false)
            }
            Tok::Export => {
                let start = self.bump();
                if !matches!(self.cur(), Tok::Fn | Tok::Proc) {
                    return self.fail("`fn` or `proc` after `export`");
                }
                self.fn_decl(start, true)
            }
            Tok::Axiom => self.axiom_decl(),
            Tok::Extern => self.extern_decl(),
            Tok::Builtin => self.builtin_decl(),
            _ if self.at_named() && self.at_word(SERVICE) => self.service_decl(),
            _ if self.at_named() && self.at_word(INTERFACE) => self.interface_decl(),
            _ if self.at_named() => self.instance_decl(),
            _ if self.at_bench() => self.bench_decl(),
            _ if self.at_const() => self.const_decl(),
            _ if self.at_compile() => {
                let start = self.bump();
                let mut d = self.fn_decl(start, false)?;
                if let Decl::Fn { compile, .. } = &mut d {
                    *compile = true;
                }
                Ok(d)
            }
            _ => self.fail("a declaration"),
        }
    }

    /// `"Type" ("(" INT ")")? | "Own"`.
    fn sort(&mut self) -> P<Sort> {
        if self.eat(Tok::Own) {
            return Ok(Sort::Own);
        }
        if !self.at(&Tok::Universe) {
            return self.fail("a sort (`Type` or `Own`)");
        }
        Ok(Sort::Type(self.universe()?.0))
    }

    fn path(&mut self, expected: &str) -> P<Ident> {
        let first = self.ident(expected)?;
        let mut name = first.name;
        while self.at(&Tok::Dot) {
            self.bump();
            let seg = self.ident("an identifier after `.`")?;
            name.push('.');
            name.push_str(&seg.name);
        }
        Ok(Ident { name, span: self.since(first.span) })
    }

    fn type_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        self.attrs.clear();
        let name = self.path("a type name")?;
        self.takes_by = self.at(&Tok::LParen);
        let params = if self.takes_by { self.param_list(false, true, Some("a data type parameter"))? } else { Vec::new() };
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Data { params: count(params.len()), ctors: Vec::new() } });
        let sort = if self.eat(Tok::Colon) { self.sort()? } else { Sort::Type(0) };
        if self.eat(Tok::Assign) {
            return self.refinement(start, name, params, sort);
        }
        self.expect(Tok::LBrace, if params.is_empty() { "`(`, `:`, `=` or `{`" } else { "`:`, `=` or `{`" })?;
        let mut ctors = Vec::new();
        loop {
            if self.at(&Tok::RBrace) {
                break;
            }
            let at = self.span();
            let c = match self.ctor(ctors.last(), ctors.len()) {
                // It has no name.
                Err(()) if self.span() == at => return self.one_condition(ctors.last().into_iter()),
                c => c?,
            };
            if let Some(Header { kind: HeaderKind::Data { ctors: known, .. }, .. }) = &mut self.header {
                known.push((c.name.name.clone(), count(c.fields.len())));
            }
            ctors.push(c);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        if !self.at(&Tok::RBrace) {
            self.error_expected("`,` or `}`");
            return self.one_condition(ctors.iter().rev().take(2));
        }
        self.bump();
        let span = self.since(start);
        // Not a keyword: nothing but a declaration can stand here, and none starts with a name.
        self.attributes(Place::Type)?;
        let derives = if self.at_word("derive") { self.derives()? } else { Vec::new() };
        let attrs = std::mem::take(&mut self.attrs);
        Ok(Decl::Data { name, params, sort, ctors, refines: false, derives, attrs, span })
    }

    /// `base where condition` after `type T =`: the type with the constructor `of(self: base) where condition`.
    fn refinement(&mut self, start: Span, name: Ident, params: Vec<Param>, sort: Sort) -> P<Decl> {
        let at = self.span();
        let base = self.expr()?;
        let of = self.since(at);
        if !self.at_word(WHERE) {
            let found = self.cur().describe();
            let message =
                format!("a type that is another type with a condition: expected `where` after `type {} = ..`, found {found}", name.name);
            let hint = "hint: `type Port = i64 where 0 < self && self < 65536`; a new type without a condition is `type Port { port(number: i64) }`";
            self.diags.push(Diag::new(codes::NO_BOUND, self.span(), message).note(hint));
            return Err(());
        }
        self.bump();
        let value = Param { mult: Mult::Many, name: Ident { name: REFINED_VALUE.into(), span: at }, ty: base, by: None, span: of };
        let fields = vec![value, self.condition()?];
        let span = self.since(at);
        let ctors = vec![Ctor { name: Ident { name: REFINED.into(), span: at }, fields, span }];
        let span = self.since(start);
        self.eat(Tok::Semi);
        self.attributes(Place::Type)?;
        let derives = if self.at_word("derive") { self.derives()? } else { Vec::new() };
        let attrs = std::mem::take(&mut self.attrs);
        Ok(Decl::Data { name, params, sort, ctors, refines: true, derives, attrs, span })
    }

    /// Fails, and says that a constructor has one condition when one of `ctors`, those before the
    /// error, has one.
    fn one_condition<'c, T>(&mut self, mut ctors: impl Iterator<Item = &'c Ctor>) -> P<T> {
        let option = self.at(&Tok::At);
        if let (Some(d), true) = (self.diags.last_mut(), ctors.any(|c| condition(&c.fields).is_some())) {
            d.notes.push(if option { OPTIONS_FIRST } else { ONE_CONDITION }.into());
        }
        Err(())
    }

    /// `("@" path ("(" (expr ("," expr)* ","?)? ")")?)*`, behind `on`.
    fn attributes(&mut self, on: Place) -> P<()> {
        while self.at(&Tok::At) {
            let start = self.bump();
            let name = self.path("the name of an option, such as `default`")?;
            let mut args = Vec::new();
            if self.eat(Tok::LParen) {
                while !self.at(&Tok::RParen) {
                    args.push(self.expr()?);
                    if !self.eat(Tok::Comma) {
                        break;
                    }
                }
                self.expect(Tok::RParen, "`,` or `)`")?;
            }
            self.attrs.push(Attr { on, name, args, span: self.since(start) });
        }
        Ok(())
    }

    /// `"derive" "(" path ("," path)* ","? ")"`.
    fn derives(&mut self) -> P<Vec<Ident>> {
        self.bump();
        self.expect(Tok::LParen, "`(`")?;
        let mut words: Vec<Ident> = Vec::new();
        while !(self.at(&Tok::RParen) && !words.is_empty()) {
            let word = self.path("a word such as `free` or `eq`")?;
            if words.iter().any(|w| w.name == word.name) {
                let message = format!("cannot derive this: expected each of the words once, found `{}` again", word.name);
                self.diags.push(Diag::new(codes::DERIVE_WORD, word.span, message).note(crate::made::words_note()));
            }
            words.push(word);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen, "`,` or `)`")?;
        Ok(words)
    }

    /// `IDENT ("(" (param attribute*),+ ")")? attribute* ("where" condition)?`, constructor number `at`, after the constructor `before`.
    fn ctor(&mut self, before: Option<&Ctor>, at: usize) -> P<Ctor> {
        let name = self.ident("a constructor name or `}`")?;
        self.field_of = Some(at);
        let fields = if self.at(&Tok::LParen) { self.param_list(false, true, Some("a constructor field")) } else { Ok(Vec::new()) };
        self.field_of = None;
        let mut fields = fields?;
        self.attributes(Place::Ctor(at))?;
        // `at(x: i64, ok: Bool) where 0 <= x, ok`: this would silently be a constructor `ok`.
        let field = before.filter(|b| condition(&b.fields).is_some() && b.fields.iter().any(|f| f.name.name == name.name));
        if let (Some(b), true) = (field, fields.is_empty()) {
            let message = format!("expected a constructor, found `{}`, a field of `{}`", name.name, b.name.name);
            self.diags.push(Diag::new(codes::WHERE_LIST, name.span, message).note(ONE_CONDITION));
            return Err(());
        }
        if self.at_word(WHERE) {
            self.bump();
            fields.push(self.condition()?);
        }
        let span = self.since(name.span);
        Ok(Ctor { name, fields, span })
    }

    /// `(IDENT ":")? expr`, a condition of a `where`, as the ghost parameter that it is.
    fn condition(&mut self) -> P<Param> {
        let start = self.span();
        let name = match self.cur() {
            Tok::Ident(n) if self.peek(1) == &Tok::Colon => {
                let name = Ident { name: n.clone(), span: start };
                self.bump();
                self.bump();
                name
            }
            _ => Ident { name: "_".into(), span: Span::new(start.file, start.start, start.start) },
        };
        // Never a block: this is the start of the body.
        if self.at(&Tok::LBrace) {
            return self.fail("a condition");
        }
        let cond = self.expr()?;
        let ty = Expr { span: cond.span, kind: ExprKind::Condition(Box::new(cond)) };
        Ok(Param { mult: Mult::Ghost, name, ty, by: None, span: self.since(start) })
    }

    /// `("where" condition,+)?`, before `{` or a word that ends it.
    fn conditions(&mut self) -> P<Vec<Param>> {
        let mut out = Vec::new();
        if !self.at_word(WHERE) {
            return Ok(out);
        }
        self.bump();
        loop {
            out.push(self.condition()?);
            if !self.eat(Tok::Comma) || self.after_conditions() {
                return Ok(out);
            }
        }
    }

    /// Whether what stands here follows on conditions that end with a comma. `ends` and `forever` can be the names of variables.
    fn after_conditions(&self) -> bool {
        let body = matches!(self.peek(1), Tok::LBrace);
        matches!(self.cur(), Tok::LBrace | Tok::Decreases | Tok::Semi | Tok::Assign)
            || self.at_word(NEEDS)
            || self.at_word(ENDS) && (body || matches!(self.peek(1), Tok::Ident(n) if n == BY))
            || self.at_word(FOREVER) && body
            || self.at_by()
    }

    /// `("->" expr)?` after the parameters of a function. A proc without it gives a `Unit`; the
    /// parser is then at the empty place where the type is.
    fn result(&mut self, kind: FnKind) -> P<(Option<Lends>, Expr)> {
        if kind == FnKind::Proc && !self.at(&Tok::Arrow) {
            return Ok((None, self.unit()));
        }
        self.expect(Tok::Arrow, "`->`")?;
        let lends = self.lends()?;
        Ok((lends, self.expr()?))
    }

    /// The result of what cannot lend one.
    fn owned_result(&mut self, kind: FnKind, what: &str) -> P<Expr> {
        let (lends, ret) = self.result(kind)?;
        if let Some(l) = lends {
            let msg = format!("{what} cannot lend its result: expected a type, found keyword `ref`");
            self.diags.push(
                Diag::new(codes::LENDS, l.span, msg).note("hint: only a `fn` or a `proc` that Vow programs call has a result `-> ref T`"),
            );
        }
        Ok(ret)
    }

    /// `("ref" ("(" IDENT ("," IDENT)* ")")?)?` before the type of a result. The parentheses are those of the
    /// type when nothing follows them.
    fn lends(&mut self) -> P<Option<Lends>> {
        if !self.at(&Tok::Ref) {
            return Ok(None);
        }
        let start = self.bump();
        let mut n = 1;
        while matches!((self.peek(n), self.peek(n + 1)), (Tok::Ident(_), Tok::Comma)) {
            n += 2;
        }
        let named = self.at(&Tok::LParen)
            && matches!((self.peek(n), self.peek(n + 1)), (Tok::Ident(_), Tok::RParen))
            && match self.peek(n + 2) {
                Tok::Ident(w) => w != WHERE && w != NEEDS,
                Tok::LParen => true,
                _ => false,
            };
        let mut of = Vec::new();
        if named {
            self.bump();
            loop {
                of.push(self.ident("a parameter")?);
                if !self.eat(Tok::Comma) {
                    break;
                }
            }
            self.expect(Tok::RParen, "`,` or `)`")?;
        }
        Ok(Some(Lends { of, span: self.since(start) }))
    }

    fn unit(&self) -> Expr {
        Expr { kind: ExprKind::Global(UNIT), span: Span::new(self.span().file, self.prev_end, self.prev_end) }
    }

    /// Whether `by derive` stands here. Elsewhere `by` is a name, which no other name follows.
    fn at_by(&self) -> bool {
        self.at_word(BY) && matches!(self.peek(1), Tok::Ident(w) if w == "derive")
    }

    /// `"interface" path params where? "{" member* "}"`,
    /// `member ::= ("fn" | "law") IDENT params "->" expr where? (";" | block)`.
    fn interface_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let name = self.path("the name of the interface")?;
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Interface });
        let params = self.param_list(true, true, Some("a parameter of an interface"))?;
        let bounds = self.conditions()?;
        self.expect(Tok::LBrace, if bounds.is_empty() { "`where` or `{`" } else { "`{`" })?;
        let mut members = Vec::new();
        while !self.at(&Tok::RBrace) {
            let from = self.span();
            let law = self.member_word()?;
            let name = self.ident("the name of the member")?;
            let mut params = self.param_list(true, true, None)?;
            let ret = self.owned_result(FnKind::Total, "a member of an interface")?;
            params.extend(self.conditions()?);
            let body = match self.cur() {
                Tok::LBrace => Some(self.block()?),
                Tok::Semi => {
                    self.bump();
                    None
                }
                _ => return self.fail("`where`, `;`, or `{` to start what an instance without it gets"),
            };
            members.push(Member { law, name, params, ret, body, span: self.since(from) });
        }
        self.bump();
        Ok(Decl::Interface { name, params, bounds, members, span: self.since(start) })
    }

    /// `"fn"` or `"law"` before a member. Whether it is a law.
    fn member_word(&mut self) -> P<bool> {
        let law = self.at_word(LAW);
        if !law && !self.at(&Tok::Fn) {
            return self.fail("a member (`fn` or `law`) or `}`");
        }
        self.bump();
        Ok(law)
    }

    /// `"instance" path "(" path params? ","? ")" where? ("by" "derive" ";"? | "{" written* "}")`,
    /// `written ::= ("fn" | "law") IDENT "(" (IDENT ("," IDENT)* ","?)? ")" ("decreases" expr)? block`.
    fn instance_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let interface = self.path("the name of an interface")?;
        self.expect(Tok::LParen, "`(` and the type")?;
        let of = self.path("a type")?;
        let params = if self.at(&Tok::LParen) { self.param_list(false, true, Some("a parameter of an instance"))? } else { Vec::new() };
        self.eat(Tok::Comma);
        self.expect(Tok::RParen, if params.is_empty() { "`(` or `)`" } else { "`)`" })?;
        let bounds = self.conditions()?;
        let mut out = Instance { interface, of, params, bounds, derive: None, members: Vec::new(), span: start };
        if self.at_by() {
            self.bump();
            if !self.at_word("derive") {
                return self.fail("`derive`");
            }
            out.derive = Some(self.ident("`derive`")?);
            out.span = self.since(start);
            self.eat(Tok::Semi);
            return Ok(Decl::Instance(Box::new(out)));
        }
        self.expect(Tok::LBrace, if out.bounds.is_empty() { "`where`, `by derive` or `{`" } else { "`by derive` or `{`" })?;
        while !self.at(&Tok::RBrace) {
            let from = self.span();
            let law = self.member_word()?;
            let name = self.ident("the name of the member")?;
            self.expect(Tok::LParen, "`(`")?;
            let mut params = Vec::new();
            while !self.at(&Tok::RParen) {
                params.push(self.ident("the name of a parameter")?);
                if self.at(&Tok::Colon) {
                    return self.fail("`,` or `)` (the interface says the types)");
                }
                if !self.eat(Tok::Comma) {
                    break;
                }
            }
            self.expect(Tok::RParen, "`,` or `)`")?;
            let mut decreases = None;
            if self.eat(Tok::Decreases) {
                decreases = Some(self.expr()?);
            }
            if !self.at(&Tok::LBrace) {
                return self.fail("`decreases` or `{` to start the body (the interface says the result)");
            }
            let body = self.block()?;
            out.members.push(Written { law, name, params, decreases, body, span: self.since(from) });
        }
        self.bump();
        out.span = self.since(start);
        Ok(Decl::Instance(Box::new(out)))
    }

    /// `"service" path params? "{" op ("," op)* ","? "}"`,
    /// `op ::= IDENT params ("->" expr)? ("where" condition)? ("=" path)?`.
    fn service_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let name = self.path("the name of the service")?;
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Service });
        let params = if self.at(&Tok::LParen) { self.param_list(false, true, Some("a parameter of a service"))? } else { Vec::new() };
        self.expect(Tok::LBrace, if params.is_empty() { "`(` or `{`" } else { "`{`" })?;
        let mut ops: Vec<Op> = Vec::new();
        while ops.is_empty() || !self.at(&Tok::RBrace) {
            let from = self.pos;
            match self.operation(ops.is_empty()) {
                Ok(op) => ops.push(op),
                // `read(i: i64) -> i64 where 0 <= i, i < 9`: no operation is here.
                Err(()) => {
                    let after = ops.last().is_some_and(|o| condition(&o.params).is_some());
                    if let (Some(d), true) = (self.diags.last_mut(), after && self.pos <= from + 1) {
                        d.notes.push(ONE_CONDITION_OF_OPERATION.into());
                    }
                    return Err(());
                }
            }
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        let expected = match ops.last() {
            Some(Op { real: Some(_), .. }) | None => "`,` or `}`",
            Some(o) if condition(&o.params).is_some() => "`=`, `,` or `}`",
            Some(o) if o.ret.span.start == o.ret.span.end => "`->`, `where`, `=`, `,` or `}`",
            Some(_) => "`where`, `=`, `,` or `}`",
        };
        self.expect(Tok::RBrace, expected)?;
        Ok(Decl::Service { name, params, ops, span: self.since(start) })
    }

    fn operation(&mut self, first: bool) -> P<Op> {
        let name = self.ident(if first { "an operation, such as `now() -> i64`" } else { "an operation or `}`" })?;
        let mut params = self.param_list(true, true, None)?;
        let ret = self.owned_result(FnKind::Proc, "an operation of a service")?;
        if self.at_word(WHERE) {
            self.bump();
            params.push(self.condition()?);
        }
        let real = if self.eat(Tok::Assign) { Some(self.path("the name of the proc that does it")?) } else { None };
        let span = self.since(name.span);
        Ok(Op { name, params, ret, real, span })
    }

    /// `path ("(" expr ("," expr)* ","? ")")?`: a service with its type arguments.
    fn need(&mut self) -> P<Need> {
        let name = self.path("the name of a service")?;
        let args = self.given_arguments()?;
        let span = self.since(name.span);
        Ok(Need { name, args, span })
    }

    /// An argument list that may be left out, but is not empty.
    fn given_arguments(&mut self) -> P<Vec<Expr>> {
        let mut args = Vec::new();
        if self.eat(Tok::LParen) {
            while args.is_empty() || !self.at(&Tok::RParen) {
                args.push(self.expr()?);
                if !self.eat(Tok::Comma) {
                    break;
                }
            }
            self.expect(Tok::RParen, "`,` or `)`")?;
        }
        Ok(args)
    }

    /// `"needs" need ("," need)*`, if it is there.
    fn needs(&mut self, kind: FnKind) -> P<Vec<Need>> {
        let mut needs = Vec::new();
        if !self.at_word(NEEDS) {
            return Ok(needs);
        }
        let word = self.bump();
        loop {
            needs.push(self.need()?);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        if kind == FnKind::Total {
            self.diags.push(
                Diag::new(codes::SERVICE_IN_FN, word, "`needs` on a `fn`: expected `{` to start the body, found `needs`").note(
                    "the operations of a service are procs, and a `fn` calls none; make it a `proc`, or give it the value as an argument",
                ),
            );
            needs.clear();
        }
        Ok(needs)
    }

    /// `"ends" ("by" expr)? | "forever"`.
    fn end(&mut self) -> P<(Ends, Option<Expr>)> {
        if self.at_word(FOREVER) {
            self.bump();
            return Ok((Ends::Forever, None));
        }
        self.bump();
        if !self.at_word(BY) {
            return Ok((Ends::Always, None));
        }
        self.bump();
        Ok((Ends::Always, Some(self.expr()?)))
    }

    /// `"provide" given ("," given)* block`,
    /// `given ::= need ("{" given_op ("," given_op)* ","? "}" | "=" path arguments?)`.
    fn provide(&mut self) -> P<Expr> {
        let start = self.bump();
        let mut given = Vec::new();
        loop {
            let service = self.need()?;
            let by = if self.eat(Tok::Assign) {
                let module = self.path("the name before those of the procs, as `fake.clock` for `fake.clock.now`")?;
                By::Named(module, self.given_arguments()?)
            } else {
                By::Ops(self.given_ops()?)
            };
            given.push(Given { service, by });
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        if !self.at(&Tok::LBrace) {
            return self.fail("`,` and another service, or `{` to start what they are given to");
        }
        let body = self.block()?;
        Ok(Expr { kind: ExprKind::Provide(Box::new(Provide { given, body })), span: self.since(start) })
    }

    /// `"{" IDENT "(" (IDENT ("," IDENT)* ","?)? ")" "=>" expr, .. "}"`, separated like the arms
    /// of a match.
    fn given_ops(&mut self) -> P<Vec<GivenOp>> {
        self.expect(Tok::LBrace, "`{` and the operations, or `=` and a name")?;
        let mut ops: Vec<GivenOp> = Vec::new();
        while !self.at(&Tok::RBrace) {
            let name = self.ident("an operation of the service or `}`")?;
            self.expect(Tok::LParen, "`(`")?;
            let mut params = Vec::new();
            while !self.at(&Tok::RParen) {
                params.push(self.ident("the name of a parameter")?);
                if self.at(&Tok::Colon) {
                    return self.fail("`,` or `)` (the service says the types)");
                }
                if !self.eat(Tok::Comma) {
                    break;
                }
            }
            self.expect(Tok::RParen, "`,` or `)`")?;
            self.expect(Tok::FatArrow, "`=>`")?;
            let from = self.pos;
            let body = self.expr()?;
            let span = self.since(name.span);
            ops.push(GivenOp { name, params, body, span });
            if !self.eat(Tok::Comma) && self.closed != (from, self.pos) {
                break;
            }
        }
        self.expect(Tok::RBrace, "`,` or `}`")?;
        Ok(ops)
    }

    /// `"fn" path params "->" expr where? ("decreases" expr)? block` or
    /// `"proc" path params ("->" expr)? where? needs? block`, at `fn` or `proc`; `start` is the span
    /// of `export` when there is one. `proc main() { .. }` gives the exit code 0.
    fn fn_decl(&mut self, start: Span, export: bool) -> P<Decl> {
        let kind = if self.at(&Tok::Fn) { FnKind::Total } else { FnKind::Proc };
        self.bump();
        let name = self.path("a function name")?;
        self.takes_by = true;
        let mut params = self.param_list(true, true, None)?;
        self.header =
            Some(Header { name: name.name.clone(), kind: HeaderKind::Fn { kind, params: count(params.len()), decreases: false } });
        let main = kind == FnKind::Proc && !self.at(&Tok::Arrow) && name.name == "main";
        let (lends, ret) = match self.result(kind)? {
            (_, Expr { span, .. }) if main => (None, Expr { kind: ExprKind::Global(I64), span }),
            result => result,
        };
        params.extend(self.conditions()?);
        if let Some(Header { kind: HeaderKind::Fn { params: n, .. }, .. }) = &mut self.header {
            *n = count(params.len());
        }
        let needs = self.needs(kind)?;
        let mut decreases = None;
        if self.at(&Tok::Decreases) {
            let kw = self.bump();
            let measure = self.expr()?;
            if kind == FnKind::Proc {
                self.diags.push(
                    Diag::new(
                        codes::DECREASES_ON_PROC,
                        kw,
                        "`decreases` on a proc: expected `{` to start the body (only a `fn` says `decreases`), found keyword `decreases`",
                    )
                    .note("hint: a proc that ends says `ends by` with the same measure"),
                );
            } else {
                decreases = Some(measure);
                if let Some(Header { kind: HeaderKind::Fn { decreases: d, .. }, .. }) = &mut self.header {
                    *d = true;
                }
            }
        }
        let mut ends = Ends::Unsaid;
        if self.at_word(ENDS) || self.at_word(FOREVER) {
            let (word, found) = (self.span(), if self.at_word(ENDS) { ENDS } else { FOREVER });
            let (says, measure) = self.end()?;
            if kind == FnKind::Total {
                let message = format!("a `fn` that says whether it ends: expected `{{` to start the body, found `{found}`");
                let d = Diag::new(codes::ENDS_ON_FN, word, message);
                self.diags.push(d.note("hint: every `fn` ends; one that calls itself may need `decreases` with a measure"));
            } else {
                (ends, decreases) = (says, measure);
            }
        }
        if !self.at(&Tok::LBrace) {
            let whole = ret.span.start == ret.span.end;
            return self.fail(match kind {
                _ if self.at_word(WHERE) && !needs.is_empty() => "`{` to start the body (`where` comes before `needs`)",
                FnKind::Total if decreases.is_none() => "`where`, `decreases` or `{` to start the body",
                FnKind::Proc if ends != Ends::Unsaid => "`{` to start the body",
                FnKind::Proc if !needs.is_empty() => "`ends`, `forever` or `{` to start the body",
                FnKind::Proc if whole => "`->`, `where`, `needs`, `ends`, `forever` or `{` to start the body",
                FnKind::Proc => "`where`, `needs`, `ends`, `forever` or `{` to start the body",
                FnKind::Total => "`{` to start the body",
            });
        }
        self.exit = main;
        let body = self.block()?;
        Ok(Decl::Fn {
            kind,
            name,
            params,
            ret,
            lends,
            decreases,
            ends,
            body,
            export,
            compile: false,
            needs,
            constant: false,
            span: self.since(start),
        })
    }

    /// `"const" path ":" expr "=" (expr | list) ";"`, `list = "[" (expr ",")* "]"`, at `const`.
    fn const_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let name = self.path("a name for the constant")?;
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Const { table: false } });
        self.expect(Tok::Colon, "`:` and the type of the constant")?;
        let mut ret = self.expr()?;
        self.expect(Tok::Assign, "`=`")?;
        self.lists = Some(false);
        let value = if self.at_list() {
            self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Const { table: true } });
            self.table(&mut ret)
        } else {
            self.expr()
        };
        // A value with a list in it does not unfold: that could be long.
        let listed = self.lists.take() == Some(true);
        let (body, decreases) = (value?, listed.then_some(Expr { kind: ExprKind::Int(0), span: start }));
        self.expect(Tok::Semi, "`;`")?;
        let (kind, params, span) = (FnKind::Total, Vec::new(), self.since(start));
        Ok(Decl::Fn {
            kind,
            name,
            params,
            ret,
            lends: None,
            decreases,
            ends: Ends::Unsaid,
            body,
            export: false,
            compile: false,
            needs: Vec::new(),
            constant: true,
            span,
        })
    }

    /// `[a, b, c]`, the value of a constant of the type `ty`: `vec.Table(T, n)` or `Array(T, n)`. An `n` that is `_`
    /// is replaced by the number of elements, in the types of the lists in it, too.
    fn table(&mut self, ty: &mut Expr) -> P<Expr> {
        let of = ty.span;
        let (items, at) = self.items()?;
        if !matches!(type_of_list(ty), Some((TABLE | ARRAY, _))) {
            let n = items.len();
            let found = format!("expected the type `{TABLE}(T, {n})` or `{ARRAY}(T, {n})` for a list of {n} elements, found another type");
            self.diags.push(not_counted(of, found));
            return Err(());
        }
        counted(ty, &items, at);
        self.listed(items, Some(ty), at)
    }

    /// Whether a list is next, which may be in parentheses.
    fn at_list(&self) -> bool {
        let inner = (0..).find(|n| *self.peek(*n) != Tok::LParen);
        inner.is_some_and(|n| *self.peek(n) == Tok::LBracket)
    }

    /// `[a, b]` with its place, also in parentheses. A list that is an element by itself stays one.
    fn items(&mut self) -> P<(Vec<Listed>, Span)> {
        self.lists = Some(true);
        let start = self.span();
        let mut around = 0;
        while self.eat(Tok::LParen) {
            self.enter()?;
            around += 1;
        }
        self.bump();
        let mut items = Vec::new();
        while !self.at(&Tok::RBracket) {
            items.push(if self.at_list() {
                self.enter()?;
                let (items, at) = self.items()?;
                self.leave();
                Listed::List(items, at)
            } else {
                Listed::One(self.expr()?)
            });
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RBracket, "`,` or `]`")?;
        for _ in 0..around {
            self.expect(Tok::RParen, "`)`")?;
            self.leave();
        }
        Ok((items, self.since(start)))
    }

    /// The value of a list of the type `ty`. Where that is not written, the kernel finds the type of the elements.
    fn listed(&mut self, items: Vec<Listed>, ty: Option<&mut Expr>, at: Span) -> P<Expr> {
        let (n, mut of) = (items.len(), ty.and_then(type_of_list));
        if let Some((_, [_, count])) = &of {
            match count.kind {
                ExprKind::Int(want) if i64::try_from(n) != Ok(want) => {
                    let s = if want == 1 { "" } else { "s" };
                    let text = format!("expected {want} element{s} in the list, as its type says, found {n}");
                    self.diags.push(not_counted(at, text).note(format!(
                        "lists of different lengths in a list are of the type `{VECTOR}(T)`; a `_` for their length is that of the first list"
                    )));
                    return Err(());
                }
                _ => {}
            }
        }
        if n == 0 && matches!(of, Some((ARRAY, _))) {
            self.diags.push(not_counted(at, format!("expected at least one element for an `{ARRAY}`, found an empty list")));
            return Err(());
        }
        let mut elements = Vec::with_capacity(n);
        for item in items {
            elements.push(match item {
                Listed::One(e) => e,
                Listed::List(items, at) => {
                    let ty = of.as_mut().and_then(|(_, args)| args.first_mut());
                    let made = self.listed(items, ty, at)?;
                    Expr { kind: ExprKind::List(Box::new(made)), span: at }
                }
            });
        }
        Ok(match of {
            Some((ARRAY, [element, count])) => make("array", vec![element.clone(), count.clone(), list(element, elements, at)], at),
            Some((_, [element, ..])) => list(element, elements, at),
            _ => list(&Expr { kind: ExprKind::LeftOut, span: at }, elements, at),
        })
    }

    /// `"bench" STRING block`: a proc with the name `bench "STRING"`, without parameters and with the result `Bool`, which `vow bench` runs. It does what the block does, if that calls
    /// `bench.each` or `bench.fresh` of std/bench.vow. Otherwise the block is one round, and the proc calls `bench.each` with it.
    fn bench_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let (text, at) = self.utf8_string("the name of the measurement (a string literal)", "the name of a measurement")?;
        if text.trim().is_empty() || text.len() > MAX_BENCH_NAME || text.contains(|c: char| c.is_control() || "`\"\\".contains(c)) {
            let found = match text.len() {
                0 => "an empty one".to_string(),
                n if n > MAX_BENCH_NAME => format!("one of {n} bytes"),
                _ => format!("{text:?}"),
            };
            let message = format!("expected the name of a measurement, of at most {MAX_BENCH_NAME} bytes, found {found}");
            let note = "it is not only spaces, and has no control characters, quotes, backslashes and backquotes";
            self.diags.push(Diag::new(codes::BENCH_NAME, at, message).note(note));
        }
        let name = Ident { name: format!("{BENCH}{text}\""), span: at };
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Fn { kind: FnKind::Proc, params: 0, decreases: false } });
        let open = self.pos;
        let block = self.block()?;
        let calls = |w: &[Token]| match [&w[0].tok, &w[1].tok, &w[2].tok] {
            [Tok::Ident(module), Tok::Dot, Tok::Ident(f)] => module == "bench" && (f == "each" || f == "fresh"),
            _ => false,
        };
        let measures = self.toks[open..self.pos].windows(3).any(calls);
        let span = block.span;
        let does = if measures {
            block
        } else {
            let name = Ident { name: "_".into(), span: start };
            let ty = Expr { kind: ExprKind::LeftOut, span: start };
            let params = vec![Param { mult: Mult::Many, name, ty, by: None, span: start }];
            let round = Expr { kind: ExprKind::Lam { params, body: Box::new(block), is_proc: true }, span };
            let callee = Box::new(Expr { kind: ExprKind::Name("bench.each".into()), span: start });
            Expr { kind: ExprKind::Call { callee, groups: vec![ArgGroup::new(vec![round], span)] }, span }
        };
        let end = Span::new(span.file, span.end.saturating_sub(1), span.end.saturating_sub(1));
        let tail = Box::new(Expr { kind: ExprKind::Bool(true), span: end });
        let body = Expr { kind: ExprKind::Block(Block { stmts: vec![Stmt::Expr { expr: does, span }], tail }), span };
        Ok(Decl::Fn {
            kind: FnKind::Proc,
            name,
            params: Vec::new(),
            ret: Expr { kind: ExprKind::Global(BOOL), span: at },
            lends: None,
            decreases: None,
            ends: Ends::Unsaid,
            body,
            export: false,
            compile: false,
            needs: Vec::new(),
            constant: false,
            span: self.since(start),
        })
    }

    /// `"extern" "proc" path params ("->" expr)? "=" STRING STRING ";"`.
    fn extern_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        if matches!(self.cur(), Tok::Str(_)) {
            return self.foreign_decl(start);
        }
        if !self.at(&Tok::Proc) {
            return self.fail(if self.at(&Tok::Fn) {
                "`proc` after `extern` (an extern is always a proc)"
            } else {
                "`proc` after `extern`"
            });
        }
        self.bump();
        let name = self.path("a procedure name")?;
        let params = self.param_list(true, true, None)?;
        self.header = Some(Header {
            name: name.name.clone(),
            kind: HeaderKind::Fn { kind: FnKind::Proc, params: count(params.len()), decreases: false },
        });
        let ret = self.owned_result(FnKind::Proc, "a function of the host")?;
        self.expect(
            Tok::Assign,
            if ret.span.start == ret.span.end { "`->`, or `=` and the host module and name" } else { "`=` and the host module and name" },
        )?;
        let (module, _) = self.utf8_string("the host module (a string literal)", "an extern module name")?;
        let (item, _) = self.utf8_string("the host name (a string literal)", "an extern name")?;
        self.expect(Tok::Semi, "`;`")?;
        Ok(Decl::Extern {
            kind: FnKind::Proc,
            name,
            params,
            ret,
            lends: None,
            link: Link::Import { module: Rc::from(module), name: Rc::from(item) },
            span: self.since(start),
        })
    }

    /// After `extern`: `"C"` and then `"type" path ";"`, `"type" path "{" ctor "}"`, or
    /// `"proc" path params ("->" expr)? where? "=" STRING STRING ";"`.
    fn foreign_decl(&mut self, start: Span) -> P<Decl> {
        if !matches!(self.cur(), Tok::Str(s) if s == b"C") {
            return self.fail("`\"C\"`, `type` or `proc` after `extern`");
        }
        self.bump();
        if self.at(&Tok::Type) {
            let end = (1..).find(|n| !matches!(self.peek(*n), Tok::Ident(_) | Tok::Dot)).unwrap_or(1);
            if self.peek(end) == &Tok::Semi {
                self.bump();
                let name = self.path("a type name")?;
                self.bump();
                return Ok(Decl::Foreign { name, what: Declared::Opaque, span: self.since(start) });
            }
            let from = self.span();
            let Decl::Data { name, params, sort, mut ctors, derives, attrs, .. } = self.type_decl()? else { return Err(()) };
            let span = self.since(start);
            if ctors.len() != 1 || !params.is_empty() || !derives.is_empty() || sort != Sort::Type(0) {
                let d = Diag::new(codes::FOREIGN_TYPE, from.to(span), format!("`{}` is no struct of C", name.name));
                self.diags.push(d.note("a struct is `extern \"C\" type NAME { ctor(field: c.int, ..) }`: one constructor, no parameters, no sort and no `derive`"));
                return Err(());
            }
            for a in attrs {
                let message = format!("expected no option in a struct of C, which has no `derive` to read it, found `@{}`", a.name.name);
                self.diags.push(Diag::new(codes::DERIVE_OPTION, a.span, message));
            }
            return Ok(Decl::Foreign { name, what: Declared::Struct(ctors.remove(0)), span });
        }
        if !self.at(&Tok::Proc) {
            return self.fail("`proc` or `type` after `extern \"C\"`");
        }
        self.bump();
        let name = self.path("a procedure name")?;
        let mut params = self.param_list(true, true, None)?;
        self.header = Some(Header {
            name: name.name.clone(),
            kind: HeaderKind::Fn { kind: FnKind::Proc, params: count(params.len()), decreases: false },
        });
        let ret = self.owned_result(FnKind::Proc, "a function of C")?;
        params.extend(self.conditions()?);
        self.expect(Tok::Assign, "`=`, the library and the name in C (two string literals)")?;
        let library = self.utf8_string("the library (a string literal)", "the name of a library")?;
        let symbol = self.utf8_string("the name in C (a string literal)", "a name in C")?;
        self.expect(Tok::Semi, "`;`")?;
        Ok(Decl::Foreign { name, what: Declared::Proc { params, ret, library, symbol }, span: self.since(start) })
    }

    /// `"builtin" "fn" path params "->" expr where? ";"`, the same with `proc`, or
    /// `"builtin" "type" path params? ":" sort ";"`.
    fn builtin_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let kind = match self.cur() {
            Tok::Fn => FnKind::Total,
            Tok::Proc => FnKind::Proc,
            Tok::Type => {
                self.bump();
                let name = self.path("a type name")?;
                let params = if self.at(&Tok::LParen) { self.param_list(false, true, Some("a type parameter"))? } else { Vec::new() };
                self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::TypeConst { params: count(params.len()) } });
                self.expect(Tok::Colon, if params.is_empty() { "`(` or `:`" } else { "`:`" })?;
                let sort = self.sort()?;
                self.expect(Tok::Semi, "`;`")?;
                return Ok(Decl::TypeConst { name, params, sort, span: self.since(start) });
            }
            _ => return self.fail("`fn`, `proc` or `type` after `builtin`"),
        };
        self.bump();
        let name = self.path("a function name")?;
        let mut params = self.param_list(true, true, None)?;
        self.header =
            Some(Header { name: name.name.clone(), kind: HeaderKind::Fn { kind, params: count(params.len()), decreases: false } });
        let (lends, ret) = self.result(kind)?;
        params.extend(self.conditions()?);
        self.expect(Tok::Semi, "`;` (a builtin has no body)")?;
        Ok(Decl::Extern { kind, name, params, ret, lends, link: Link::Builtin, span: self.since(start) })
    }

    fn axiom_decl(&mut self) -> P<Decl> {
        let start = self.bump();
        let name = self.path("an axiom name")?;
        self.header = Some(Header { name: name.name.clone(), kind: HeaderKind::Axiom });
        self.expect(Tok::Colon, "`:`")?;
        let ty = self.expr()?;
        self.expect(Tok::Semi, "`;`")?;
        Ok(Decl::Axiom { name, ty, span: self.since(start) })
    }

    /// `"(" param ("," param)* ","? ")"`, optionally empty, optionally with a trailing comma.
    /// `no_ref` names what the parameters are when `ref` is not allowed on them.
    fn param_list(&mut self, allow_empty: bool, allow_trailing: bool, no_ref: Option<&str>) -> P<Vec<Param>> {
        self.params_of(allow_empty, allow_trailing, no_ref, false)
    }

    /// `param_list`, where with `untyped` a parameter may be a name without a type: one of a
    /// lambda.
    fn params_of(&mut self, allow_empty: bool, allow_trailing: bool, no_ref: Option<&str>, untyped: bool) -> P<Vec<Param>> {
        self.expect(Tok::LParen, "`(`")?;
        let mut params = Vec::new();
        loop {
            if self.at(&Tok::RParen) && ((params.is_empty() && allow_empty) || (!params.is_empty() && allow_trailing)) {
                break;
            }
            // Only those of the constructor itself have options, not those of a function type in it.
            let field_of = self.field_of.take();
            let takes_by = std::mem::take(&mut self.takes_by);
            let mut param = self.param(no_ref, untyped)?;
            if takes_by && self.at_word(BY) {
                self.bump();
                param.by = Some(self.path("the function of an interface")?);
                param.span = param.span.to(self.since(param.span));
            }
            self.takes_by = takes_by;
            params.push(param);
            if let Some(ctor) = field_of {
                self.attributes(Place::Field(ctor, params.len() - 1))?;
                self.field_of = field_of;
            }
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.takes_by = false;
        self.expect(Tok::RParen, "`,` or `)`")?;
        Ok(params)
    }

    /// Reports `ref` at the current token, which is on `what`, and steps over it.
    fn ref_not_allowed(&mut self, what: &str) {
        let span = self.bump();
        self.diags.push(Diag::new(
            codes::REF_NOT_ALLOWED,
            span,
            format!(
                "`ref` is not allowed on {what}: expected `ghost` or a name (only a parameter of \
                 a `fn`, `proc`, `extern` or `builtin` declaration is borrowed), found keyword `ref`"
            ),
        ));
    }

    fn param(&mut self, no_ref: Option<&str>, untyped: bool) -> P<Param> {
        let start = self.span();
        let mult = if self.eat(Tok::Ghost) {
            Mult::Ghost
        } else if self.at(&Tok::Ref) {
            match no_ref {
                Some(what) => {
                    self.ref_not_allowed(what);
                    Mult::Many
                }
                None => {
                    self.bump();
                    Mult::Ref
                }
            }
        } else {
            Mult::Many
        };
        let ghost = mult != Mult::Many;
        let name = self.ident(if ghost { "a parameter name" } else { "a parameter" })?;
        let ty = if untyped && matches!(self.cur(), Tok::Comma | Tok::RParen) {
            Expr { kind: ExprKind::LeftOut, span: name.span }
        } else {
            self.expect(Tok::Colon, "`:`")?;
            self.expr()?
        };
        Ok(Param { mult, name, ty, by: None, span: self.since(start) })
    }

    fn universe(&mut self) -> P<(u32, Span)> {
        let start = self.expect(Tok::Universe, "`Type`")?;
        let mut level = 0;
        if self.eat(Tok::LParen) {
            let Tok::Int(value) = *self.cur() else {
                return self.fail("a universe level (an integer literal)");
            };
            let span = self.bump();
            level = match value {
                Some(v) if v <= u64::from(MAX_LEVEL) => v as u32,
                _ => {
                    self.diags.push(Diag::new(
                        codes::LEVEL_OUT_OF_RANGE,
                        span,
                        format!("universe level out of range: expected at most {MAX_LEVEL}, found a larger literal"),
                    ));
                    return Err(());
                }
            };
            self.expect(Tok::RParen, "`)`")?;
        }
        Ok((level, self.since(start)))
    }

    // ---- expressions ----

    fn expr(&mut self) -> P<Expr> {
        self.enter()?;
        let e = self.expr_inner()?;
        self.leave();
        Ok(e)
    }

    /// `(` starts a dependent function type exactly when followed by `ghost IDENT :` or
    /// `IDENT :`.
    fn dependent_ahead(&self) -> bool {
        matches!(
            (self.peek(1), self.peek(2), self.peek(3)),
            (Tok::Ghost | Tok::Ref, Tok::Ident(_), Tok::Colon) | (Tok::Ident(_), Tok::Colon, _)
        )
    }

    fn expr_inner(&mut self) -> P<Expr> {
        let start = self.span();
        if self.at(&Tok::LParen) && self.dependent_ahead() {
            let params = self.param_list(false, true, None)?;
            self.expect(Tok::Arrow, "`->` after the parameters of a function type `(x: A)`")?;
            let cod = self.expr()?;
            return Ok(self.function_type(params, cod, start));
        }
        let lhs = self.binary()?;
        if self.eat(Tok::Arrow) {
            let cod = self.expr()?;
            return Ok(Expr { kind: ExprKind::Pi { binder: None, dom: Box::new(lhs), cod: Box::new(cod) }, span: self.since(start) });
        }
        Ok(lhs)
    }

    /// `(params) -> cod`: one function type per parameter.
    fn function_type(&self, params: Vec<Param>, cod: Expr, start: Span) -> Expr {
        let span = self.since(start);
        params.into_iter().rev().fold(cod, |cod, p| Expr {
            kind: ExprKind::Pi { binder: Some((p.mult, p.name)), dom: Box::new(p.ty), cod: Box::new(cod) },
            span,
        })
    }

    /// `proc(params) ("->" R)? ("where" condition)?`, a type, or `proc(params) => body`.
    fn proc_expr(&mut self) -> P<Expr> {
        let start = self.bump();
        let mut params = self.params_of(false, true, None, true)?;
        if self.eat(Tok::FatArrow) {
            let body = Box::new(self.expr()?);
            return Ok(Expr { kind: ExprKind::Lam { params, body, is_proc: true }, span: self.since(start) });
        }
        if params.iter().any(|p| matches!(p.ty.kind, ExprKind::LeftOut)) {
            // Only a lambda leaves out a type.
            return self.fail("`=>` and a body (in a type each parameter is written `x: T`)");
        }
        let ret = self.owned_result(FnKind::Proc, "a `proc` type")?;
        if self.at_word(WHERE) {
            self.bump();
            params.push(self.condition()?);
        }
        let span = ret.span;
        let callee = Box::new(Expr { kind: ExprKind::Name(PROC.into()), span });
        let kind = ExprKind::Call { callee, groups: vec![ArgGroup::new(vec![ret], span)] };
        Ok(self.function_type(params, Expr { kind, span }, start))
    }

    fn bin_op(&self) -> Option<BinOp> {
        Some(match self.cur() {
            Tok::Plus => BinOp::Add,
            Tok::Minus => BinOp::Sub,
            Tok::Star => BinOp::Mul,
            Tok::EqEq => BinOp::Eq,
            Tok::Lt => BinOp::Lt,
            Tok::Le => BinOp::Le,
            Tok::Gt => BinOp::Gt,
            Tok::Ge => BinOp::Ge,
            Tok::PlusWraps => BinOp::AddWraps,
            Tok::MinusWraps => BinOp::SubWraps,
            Tok::StarWraps => BinOp::MulWraps,
            Tok::PlusDot => BinOp::AddF,
            Tok::MinusDot => BinOp::SubF,
            Tok::StarDot => BinOp::MulF,
            Tok::SlashDot => BinOp::DivF,
            Tok::EqEqDot => BinOp::EqF,
            Tok::LtDot => BinOp::LtF,
            Tok::LeDot => BinOp::LeF,
            Tok::GtDot => BinOp::GtF,
            Tok::GeDot => BinOp::GeF,
            Tok::NotEq => BinOp::Ne,
            Tok::NotEqDot => BinOp::NeF,
            _ => return None,
        })
    }

    /// The operators of LANGUAGE.md 3.3, from the loosest: `||`,
    /// `&&`, one comparison, `+` and `-`, `*`. Sums and products associate to the left, `&&` and
    /// `||` to the right.
    fn binary(&mut self) -> P<Expr> {
        self.logic(false)
    }

    /// `a || b || ..`, or `a && b && ..` when `and`, or a single operand.
    fn logic(&mut self, and: bool) -> P<Expr> {
        let op = if and { Tok::AndAnd } else { Tok::OrOr };
        let operand = |p: &mut Self| if and { p.comparison() } else { p.logic(true) };
        let first = operand(self)?;
        if !self.at(&op) {
            return Ok(first);
        }
        let start = first.span;
        let (mut ops, mut operands) = (Vec::new(), vec![first]);
        while self.at(&op) {
            ops.push(self.bump());
            operands.push(operand(self)?);
        }
        Ok(Expr { kind: ExprKind::Logic { and, ops, operands }, span: self.since(start) })
    }

    /// `sum` or `sum CMP sum`. Comparisons do not chain.
    fn comparison(&mut self) -> P<Expr> {
        let lhs = self.chain(Level::Sum)?;
        // A chain stops only at a looser operator or at the end of the expression.
        let Some(cmp) = self.bin_op() else {
            return if self.at_word("in") { self.is_in(lhs) } else { Ok(lhs) };
        };
        let start = lhs.span;
        let cmp_span = self.bump();
        let rhs = self.chain(Level::Sum)?;
        if let Some(op) = self.bin_op() {
            let (code, what) = if op == cmp {
                (
                    codes::CHAINED_COMPARISON,
                    format!("comparisons do not chain: expected the end of the comparison, found a second `{}`", op.text()),
                )
            } else {
                let what = format!(
                    "cannot mix `{}` and `{}` without parentheses: expected the end of the comparison, found `{}`",
                    cmp.text(),
                    op.text(),
                    op.text()
                );
                (codes::MIXED_OPERATORS, what)
            };
            let hint = format!("; for both comparisons write `a {} b && b {} c`", cmp.text(), op.text());
            self.diags.push(Diag::new(code, self.span(), what + &hint));
            return Err(());
        }
        Ok(Expr { kind: ExprKind::Binary { ops: vec![(cmp, cmp_span)], operands: vec![lhs, rhs] }, span: self.since(start) })
    }

    /// `value in lo..hi`, `value in lo..=hi` or `value in STRING`, at the `in`. A name is never
    /// directly behind a value, so `in` stays one.
    fn is_in(&mut self, value: Expr) -> P<Expr> {
        let at = self.bump();
        let within = if let Tok::Str(bytes) = self.cur() {
            let bytes: Rc<[u8]> = Rc::from(bytes.as_slice());
            Within::Bytes(bytes, self.bump())
        } else {
            let (lo, hi, closed) = self.range()?;
            Within::Range { lo, hi, closed }
        };
        let span = self.since(value.span);
        if self.bin_op().is_some() || self.at_word("in") {
            return self.fail("`&&`, `||` or the end of the condition after the range of an `in`");
        }
        Ok(Expr { kind: ExprKind::Short(Box::new(Short::In { value, at, within })), span })
    }

    /// `lo..hi` or `lo..=hi`, which is `true`.
    fn range(&mut self) -> P<(Expr, Expr, bool)> {
        let lo = self.chain(Level::Sum)?;
        let closed = self.at(&Tok::DotDotEq);
        if !closed && !self.at(&Tok::DotDot) {
            return self.fail("`..` or `..=`, a range, or a string of bytes, after `in`");
        }
        self.bump();
        let hi = self.chain(Level::Sum)?;
        Ok((lo, hi, closed))
    }

    /// Operands joined by operators of one arithmetic level, or a single operand.
    fn chain(&mut self, level: Level) -> P<Expr> {
        let operand = |p: &mut Self| if level == Level::Sum { p.chain(Level::Product) } else { p.unary() };
        let first = operand(self)?;
        let start = first.span;
        let (mut ops, mut operands) = (Vec::new(), vec![first]);
        while let Some(op) = self.bin_op().filter(|op| op.level() == level) {
            ops.push((op, self.bump()));
            operands.push(operand(self)?);
        }
        if ops.is_empty() {
            return operands.pop().ok_or(());
        }
        Ok(Expr { kind: ExprKind::Binary { ops, operands }, span: self.since(start) })
    }

    /// `-a`, `!a`, or an operand with its calls and field accesses.
    fn unary(&mut self) -> P<Expr> {
        if self.at(&Tok::Bang) {
            let op_span = self.bump();
            self.enter()?;
            let operand = Box::new(self.unary()?);
            self.leave();
            return Ok(Expr { kind: ExprKind::Not { op_span, operand }, span: self.since(op_span) });
        }
        if !self.at(&Tok::Minus) {
            return self.postfix();
        }
        let op_span = self.bump();
        if let Tok::Int(value) = *self.cur() {
            if self.peek(1) != &Tok::LParen {
                let lit = self.bump();
                let span = op_span.to(lit);
                const MIN_MAGNITUDE: u64 = 1 << 63;
                let value = match value {
                    Some(MIN_MAGNITUDE) => i64::MIN,
                    Some(v) if v < MIN_MAGNITUDE => -(v as i64),
                    _ => {
                        self.diags.push(
                            Diag::new(
                                codes::INT_OUT_OF_RANGE,
                                span,
                                format!("integer literal out of range: expected at least {}, found a smaller literal", i64::MIN),
                            )
                            .note("for an `i128`, `i128.parse(\"-..\")` reads such a number from a text"),
                        );
                        return Err(());
                    }
                };
                return Ok(Expr { kind: ExprKind::Int(value), span });
            }
        }
        if let Tok::Float(bits) = *self.cur() {
            if self.peek(1) != &Tok::LParen {
                let lit = self.bump();
                return Ok(Expr { kind: ExprKind::Float(bits ^ 1 << 63), span: op_span.to(lit) });
            }
        }
        self.enter()?;
        let operand = self.unary()?;
        self.leave();
        Ok(Expr { kind: ExprKind::Neg { op_span, operand: Box::new(operand) }, span: self.since(op_span) })
    }

    fn postfix(&mut self) -> P<Expr> {
        let mut e = self.primary()?;
        let start = e.span;
        loop {
            if self.at(&Tok::LParen) {
                e = self.arguments(e, start)?;
            } else if self.eat(Tok::Dot) {
                let field = self.ident("a field name after `.`")?;
                let kind = ExprKind::Field { scrut: Box::new(e), field };
                e = Expr { kind, span: self.since(start) };
            } else if self.eat(Tok::LBracket) {
                let index = Box::new(self.expr()?);
                self.expect(Tok::RBracket, "`]`")?;
                e = Expr { kind: ExprKind::At { base: Box::new(e), index }, span: self.since(start) };
            } else if self.at(&Tok::With) && matches!(self.peek(1), Tok::LBrace) {
                self.bump();
                let fields = self.new_fields()?;
                e = Expr { kind: ExprKind::Short(Box::new(Short::With { value: e, fields })), span: self.since(start) };
            } else if self.at(&Tok::Question) && self.span().start == self.prev_end {
                // Directly behind the expression: alone it is a hole. What follows is nested in it.
                self.enter()?;
                self.passed += 1;
                let at = self.bump();
                e = Expr { kind: ExprKind::Try { value: Box::new(e), at }, span: self.since(start) };
            } else {
                return Ok(e);
            }
        }
    }

    /// `{ field = e, .. }` after `with`.
    fn new_fields(&mut self) -> P<Vec<(Ident, Expr)>> {
        self.bump();
        let mut fields: Vec<(Ident, Expr)> = Vec::new();
        loop {
            let name = self.ident("the name of a field")?;
            self.expect(Tok::Assign, "`=`")?;
            let twice = fields.iter().any(|(f, _)| f.name == name.name);
            if twice {
                let message = format!("a field after `with`: expected each at most once, found `{}` twice", name.name);
                self.diags.push(Diag::new(codes::FIELD_TWICE, name.span, message));
            }
            let new = self.expr()?;
            if !twice {
                fields.push((name, new));
            }
            if !self.eat(Tok::Comma) || self.at(&Tok::RBrace) {
                break;
            }
        }
        self.expect(Tok::RBrace, "`,` or `}`")?;
        Ok(fields)
    }

    /// The argument lists after `callee`, which starts at `start`.
    fn arguments(&mut self, callee: Expr, start: Span) -> P<Expr> {
        let mut groups = Vec::new();
        while self.at(&Tok::LParen) {
            self.bump();
            let (args, names) = self.named_arguments()?;
            groups.push(ArgGroup { args, names, span: self.since(start) });
        }
        Ok(Expr { kind: ExprKind::Call { callee: Box::new(callee), groups }, span: self.since(start) })
    }

    /// `(name "=")? expr ("," ..)* ","? ")"`, behind the `(`.
    fn named_arguments(&mut self) -> P<(Vec<Expr>, Vec<ArgName>)> {
        let (mut args, mut names) = (Vec::new(), Vec::new());
        while !self.at(&Tok::RParen) {
            if matches!(self.cur(), Tok::Ident(_)) && self.peek(1) == &Tok::Assign {
                let name = self.ident("the name of a parameter")?;
                self.bump();
                names.push(ArgName { at: args.len(), name });
            }
            args.push(self.expr()?);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen, "`,` or `)`")?;
        Ok((args, names))
    }

    /// A text with values, at its first part.
    fn text(&mut self) -> P<Expr> {
        let start = self.span();
        let mut parts = Vec::new();
        loop {
            let (bytes, last) = match self.cur() {
                Tok::TextOpen(b) | Tok::TextNext(b) => (b, false),
                Tok::TextClose(b) => (b, true),
                _ => return self.fail("`}`, the end of the value"),
            };
            // The first one is what the values are added to.
            let literal = (parts.is_empty() || !bytes.is_empty()).then(|| ExprKind::Str(Rc::from(bytes.as_slice())));
            let span = self.bump();
            parts.extend(literal.map(|kind| Expr { kind, span }));
            if last {
                return Ok(Expr { kind: ExprKind::Text(parts), span: self.since(start) });
            }
            parts.push(self.expr()?);
        }
    }

    fn primary(&mut self) -> P<Expr> {
        let start = self.span();
        if let Tok::TextOpen(_) = self.cur() {
            return self.text();
        }
        if let Tok::Str(bytes) = self.cur() {
            let bytes: Rc<[u8]> = Rc::from(bytes.as_slice());
            let span = self.bump();
            return Ok(Expr { kind: ExprKind::Str(bytes), span });
        }
        match *self.cur() {
            Tok::Int(value) => {
                let span = self.bump();
                match value {
                    Some(v) if v <= i64::MAX as u64 => Ok(Expr { kind: ExprKind::Int(v as i64), span }),
                    _ => {
                        // The same 64 bits, as `u64.of_bits` takes them.
                        let of_bits = value.map(|v| format!("`u64.of_bits({})` is this number as a `u64`; ", v as i64)).unwrap_or_default();
                        self.diags.push(
                            Diag::new(
                                codes::INT_OUT_OF_RANGE,
                                span,
                                format!("integer literal out of range: expected at most {}, found a larger literal", i64::MAX),
                            )
                            .note(format!("{of_bits}`i128.parse(\"..\")` reads a larger one from a text")),
                        );
                        Err(())
                    }
                }
            }
            Tok::Float(bits) => {
                let span = self.bump();
                Ok(Expr { kind: ExprKind::Float(bits), span })
            }
            Tok::True | Tok::False => {
                let value = self.at(&Tok::True);
                let span = self.bump();
                Ok(Expr { kind: ExprKind::Bool(value), span })
            }
            // As a name it would have no other name after it.
            Tok::Ident(_) if self.at_word("provide") && matches!(self.peek(1), Tok::Ident(_)) => {
                let from = self.pos;
                let e = self.provide()?;
                self.closed = (from, self.pos);
                Ok(e)
            }
            // The same.
            Tok::Ident(_) if self.at_word("for") && matches!(self.peek(1), Tok::Ident(_)) => {
                let from = self.pos;
                self.enter()?;
                let e = self.for_expr()?;
                self.leave();
                self.closed = (from, self.pos);
                Ok(e)
            }
            Tok::Ident(_) => {
                let path = self.path("an identifier")?;
                Ok(Expr { kind: ExprKind::Name(path.name), span: path.span })
            }
            Tok::Universe => {
                let (level, span) = self.universe()?;
                Ok(Expr { kind: ExprKind::Type(level), span })
            }
            Tok::Question | Tok::Own | Tok::Auto => {
                let kind = match self.cur() {
                    Tok::Own => ExprKind::Own,
                    Tok::Auto => ExprKind::Auto,
                    _ => ExprKind::Hole,
                };
                let span = self.bump();
                if matches!(kind, ExprKind::Auto) && self.at(&Tok::LParen) {
                    return self.told(span);
                }
                Ok(Expr { kind, span })
            }
            Tok::Continue => {
                self.bump();
                self.expect(Tok::LParen, "`(` after `continue`")?;
                let (args, names) = self.named_arguments()?;
                Ok(Expr { kind: ExprKind::Continue { args, names }, span: self.since(start) })
            }
            Tok::Break => {
                self.bump();
                self.expect(Tok::LParen, "`(` after `break`")?;
                let value = if self.at(&Tok::RParen) { nothing(self.span()) } else { self.expr()? };
                self.expect(Tok::RParen, "`)` (`break` takes one value)")?;
                Ok(Expr { kind: ExprKind::Break { value: Box::new(value) }, span: self.since(start) })
            }
            Tok::LParen => {
                self.bump();
                let inner = self.expr()?;
                self.expect(Tok::RParen, "`)`")?;
                Ok(Expr { kind: inner.kind, span: self.since(start) })
            }
            Tok::LBrace | Tok::Match | Tok::If | Tok::Loop => {
                let from = self.pos;
                let e = match *self.cur() {
                    Tok::LBrace => self.block(),
                    Tok::Match => self.match_expr(),
                    Tok::If => self.if_expr(),
                    _ => self.loop_expr(),
                }?;
                self.closed = (from, self.pos);
                Ok(e)
            }
            Tok::Fn => self.lambda(),
            Tok::Proc => self.proc_expr(),
            Tok::LBracket if self.lists.is_some() => {
                self.enter()?;
                let (items, at) = self.items()?;
                self.leave();
                let made = self.listed(items, None, at)?;
                Ok(Expr { kind: ExprKind::List(Box::new(made)), span: at })
            }
            _ => self.fail("an expression"),
        }
    }

    fn block(&mut self) -> P<Expr> {
        let passed = std::mem::take(&mut self.passed);
        let e = self.block_with()?;
        for _ in 0..std::mem::replace(&mut self.passed, passed) {
            self.leave();
        }
        Ok(e)
    }

    fn block_with(&mut self) -> P<Expr> {
        let exit = std::mem::take(&mut self.exit);
        let start = self.expect(Tok::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        // The statements before each `let` with a pattern, and that `let`: what follows it is
        // the body of its first arm.
        let mut outer: Vec<(Vec<Stmt>, LetPattern)> = Vec::new();
        let mut tail = loop {
            if self.at(&Tok::Let) && matches!(self.peek(1), Tok::Ident(_)) && matches!(self.peek(2), Tok::LParen | Tok::Dot) {
                self.enter()?;
                let l = self.let_pattern()?;
                outer.push((std::mem::take(&mut stmts), l));
            } else if self.at(&Tok::Let) || self.at(&Tok::Ghost) {
                stmts.push(self.let_stmt()?);
            } else if self.at(&Tok::RBrace) {
                break nothing(self.bump());
            } else if self.at_word("par") && self.peek(1) == &Tok::Let {
                stmts.push(self.par_stmt()?);
            } else if self.at_word("spawn") && matches!(self.peek(1), Tok::Ident(_)) {
                let start = self.bump();
                let call = self.expr()?;
                self.expect(Tok::Semi, "`;`")?;
                stmts.push(Stmt::Spawn { call, span: self.since(start) });
            } else {
                let from = self.pos;
                let e = self.expr()?;
                // A statement that is an `if`, `match`, `loop` or block needs no `;`.
                let whole = self.closed == (from, self.pos) && !matches!(self.cur(), Tok::RBrace | Tok::Eof);
                if self.eat(Tok::Semi) || whole {
                    let span = self.since(e.span);
                    stmts.push(Stmt::Expr { expr: e, span });
                } else {
                    self.expect(Tok::RBrace, "`;` or `}`")?;
                    break e;
                }
            }
        };
        let whole = self.since(start);
        if exit {
            let end = whole.end.saturating_sub(1);
            tail = exit_code(&mut stmts, tail, Span::new(whole.file, end, end));
        }
        while let Some((before, mut l)) = outer.pop() {
            if exit {
                l.others = l.others.into_iter().map(|c| Case { body: exit_arm(c.body), ..c }).collect();
            }
            let body = Expr {
                span: tail.span,
                kind: ExprKind::Block(Block { stmts: std::mem::replace(&mut stmts, before), tail: Box::new(tail) }),
            };
            let mut cases = vec![Case { pattern: l.pattern, body, span: l.span }];
            cases.extend(l.others);
            tail = self.match_with(
                Match { lent: false, scrut: l.value, as_name: None, with_name: None, returns: None, arms: Vec::new() },
                cases,
                Span::new(l.span.file, l.span.start, whole.end),
            )?;
            self.leave();
        }
        Ok(Expr { kind: ExprKind::Block(Block { stmts, tail: Box::new(tail) }), span: whole })
    }

    /// `let C(..) = value;` or `let C(..) = value else { .. };`.
    fn let_pattern(&mut self) -> P<LetPattern> {
        let start = self.expect(Tok::Let, "`let`")?;
        let names = self.names.len();
        // `let none() = ..`: without the parentheses it would name a variable.
        let pattern = match self.cur() {
            Tok::Ident(n) if matches!((self.peek(1), self.peek(2)), (Tok::LParen, Tok::RParen)) => {
                let name = Ident { name: n.clone(), span: self.span() };
                for _ in 0..3 {
                    self.bump();
                }
                Pattern::Ctor { name, args: Vec::new() }
            }
            _ => self.pattern(true)?,
        };
        let names = names..self.names.len();
        self.expect(Tok::Assign, "`=`")?;
        let value = self.expr()?;
        let others = if self.eat(Tok::Else) { self.arms(start, "`{` after `else`")? } else { Vec::new() };
        self.expect(Tok::Semi, if others.is_empty() { "`else` or `;`" } else { "`;`" })?;
        let span = self.since(start);
        self.names[names].iter_mut().for_each(|n| n.whole = span);
        Ok(LetPattern { pattern, value, others, span })
    }

    fn let_stmt(&mut self) -> P<Stmt> {
        let start = self.span();
        let ghost = self.eat(Tok::Ghost);
        self.expect(Tok::Let, "`let`")?;
        let name = self.ident("a variable name")?;
        let ty = if self.eat(Tok::Colon) { Some(self.expr()?) } else { None };
        self.expect(Tok::Assign, if ty.is_none() { "`:` or `=`" } else { "`=`" })?;
        let val = self.expr()?;
        self.expect(Tok::Semi, "`;`")?;
        Ok(Stmt::Let { ghost, name, ty, val, span: self.since(start) })
    }

    /// Whether the current token is the word `word`, which is not a keyword.
    fn at_word(&self, word: &str) -> bool {
        matches!(self.cur(), Tok::Ident(name) if name == word)
    }

    /// `"par" "let" branch ("," branch)+ ";"`, `branch ::= IDENT (":" expr)? "=" expr`.
    fn par_stmt(&mut self) -> P<Stmt> {
        let start = self.bump();
        self.bump();
        let mut branches = Vec::new();
        loop {
            let first = self.span();
            let name = self.ident("a variable name")?;
            let ty = if self.eat(Tok::Colon) { Some(self.expr()?) } else { None };
            self.expect(Tok::Assign, if ty.is_none() { "`:` or `=`" } else { "`=`" })?;
            let val = self.expr()?;
            branches.push(Branch { name, ty, val, span: self.since(first) });
            if branches.len() < 2 {
                self.expect(Tok::Comma, "`,` and another branch (`par let` runs at least two calls)")?;
            } else if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::Semi, "`,` or `;`")?;
        Ok(Stmt::Par { branches, span: self.since(start) })
    }

    fn match_expr(&mut self) -> P<Expr> {
        let start = self.bump();
        let lent = self.eat(Tok::Ref);
        let scrut = self.expr()?;
        let as_name = if self.eat(Tok::As) { Some(self.ident("a name after `as`")?) } else { None };
        let with_name = if self.eat(Tok::With) { Some(self.ident("a name after `with`")?) } else { None };
        let returns = if self.eat(Tok::Returns) { Some(self.expr()?) } else { None };
        let expected = match (&as_name, &with_name, &returns) {
            (None, None, None) => "`as`, `with`, `returns` or `{`",
            (_, None, None) => "`with`, `returns` or `{`",
            (_, _, None) => "`returns` or `{`",
            _ => "`{`",
        };
        let cases = self.arms(start, expected)?;
        let span = self.since(start);
        self.match_with(Match { lent, scrut, as_name, with_name, returns, arms: Vec::new() }, cases, span)
    }

    /// A match with `cases`, as the core language has it.
    fn match_with(&mut self, m: Match, cases: Vec<Case>, span: Span) -> P<Expr> {
        let e = patterns::match_(m, cases, span, &mut self.spent, self.diags);
        // Only one with new patterns is deeper than what was read.
        let plain = matches!(&e.kind, ExprKind::Match(m) if m.arms.iter().all(|a| a.ctor.name != patterns::REST_IF_ANY));
        if !plain && patterns::size(&e).1 > 2 * MAX_NESTING as usize {
            self.too_deep()?;
        }
        Ok(e)
    }

    /// `{ pattern => body, .. }`, of what began at `start`.
    fn arms(&mut self, start: Span, expected: &str) -> P<Vec<Case>> {
        self.expect(Tok::LBrace, expected)?;
        let mut cases = Vec::new();
        let mut names = Vec::new();
        while !self.at(&Tok::RBrace) {
            let arm = self.span();
            let first = self.names.len();
            let pattern = self.pattern(true)?;
            names.extend(first..self.names.len());
            let bare = matches!(&pattern, Pattern::Ctor { args, .. } if args.is_empty());
            self.expect(Tok::FatArrow, if bare { "`(` or `=>`" } else { "`=>`" })?;
            let from = self.pos;
            let body = self.expr()?;
            cases.push(Case { pattern, body, span: self.since(arm) });
            // An arm that is an `if`, `match`, `loop` or block needs no `,`.
            if !self.eat(Tok::Comma) && self.closed != (from, self.pos) {
                break;
            }
        }
        self.expect(Tok::RBrace, "`,` or `}`")?;
        let values = cases.iter().any(|c: &Case| matches!(c.pattern, Pattern::Int(..) | Pattern::Str(..)));
        let whole = self.since(start);
        for i in names {
            self.names[i].whole = whole;
            self.names[i].constructor &= !values;
        }
        Ok(cases)
    }

    /// The pattern of an arm, where a name alone is a constructor (`outer`), or of a field,
    /// where it is a variable and a constructor without fields is written `nil()`.
    fn pattern(&mut self, outer: bool) -> P<Pattern> {
        self.enter()?;
        let start = self.span();
        let name = |name: &str| Ident { name: name.to_string(), span: start };
        let p = match self.cur() {
            Tok::True | Tok::False => {
                let name = name(if self.at(&Tok::True) { "true" } else { "false" });
                self.bump();
                Pattern::Ctor { name, args: Vec::new() }
            }
            Tok::Str(bytes) => {
                let bytes: Rc<[u8]> = Rc::from(bytes.as_slice());
                Pattern::Str(bytes, self.bump())
            }
            Tok::Int(_) | Tok::Minus if matches!((self.cur(), self.peek(1)), (Tok::Int(_), _) | (_, Tok::Int(_))) => match self.unary()? {
                Expr { kind: ExprKind::Int(n), span } => Pattern::Int(n, span),
                _ => return self.fail("a pattern"),
            },
            Tok::Ident(n) => {
                let mut name = name(n);
                self.bump();
                let mut path = name.clone();
                if self.at(&Tok::Dot) {
                    (name, path) = self.qualified_constructor(name)?;
                }
                if !self.at(&Tok::LParen) && name.name != "_" {
                    let constructor = outer && path.name == name.name;
                    self.names.push(PatternName { whole: path.span, name: path, constructor });
                }
                if self.eat(Tok::LParen) {
                    let mut args = Vec::new();
                    if outer || !self.at(&Tok::RParen) {
                        loop {
                            args.push(self.pattern(false)?);
                            if !self.eat(Tok::Comma) || self.at(&Tok::RParen) {
                                break;
                            }
                        }
                    }
                    self.expect(Tok::RParen, "`,` or `)`")?;
                    Pattern::Ctor { name, args }
                } else if outer && name.name != "_" {
                    Pattern::Ctor { name, args: Vec::new() }
                } else {
                    Pattern::Any(name)
                }
            }
            _ if outer => return self.fail("a constructor name, a number, a string, `_` or `}`"),
            _ => return self.fail("a variable name or a pattern"),
        };
        self.leave();
        Ok(p)
    }

    /// Reports `D.c` in a pattern and reads on as if it were `c`. Returns that and what is written.
    fn qualified_constructor(&mut self, first: Ident) -> P<(Ident, Ident)> {
        let start = first.span;
        let mut path = first.name;
        let mut last = Ident { name: path.clone(), span: start };
        while self.eat(Tok::Dot) {
            last = self.ident("a constructor name")?;
            path = format!("{path}.{}", last.name);
        }
        let span = self.since(start);
        self.diags.push(Diag::new(
            codes::PATTERN_PATH,
            span,
            format!("a pattern names a constructor without its type: expected `{}`, found `{path}`", last.name),
        ));
        Ok((last, Ident { name: path, span }))
    }

    fn if_expr(&mut self) -> P<Expr> {
        let start = self.bump();
        let cond = self.expr()?;
        let with_name = if self.eat(Tok::With) { Some(self.ident("a name after `with`")?) } else { None };
        if !self.at(&Tok::LBrace) {
            return self.fail(if with_name.is_none() { "`with` or `{`" } else { "`{`" });
        }
        let then_ = self.block()?;
        let else_ = if self.eat(Tok::Else) {
            if self.at(&Tok::If) {
                self.enter()?;
                let e = self.if_expr()?;
                self.leave();
                e
            } else if self.at(&Tok::LBrace) {
                self.block()?
            } else {
                return self.fail("`{` or `if` after `else`");
            }
        } else if matches!(self.cur(), Tok::Ident(n) if matches!(n.as_str(), "elif" | "elseif" | "elsif")) {
            return self.fail("`else`");
        } else {
            // One that does nothing may be left out.
            nothing(Span::new(start.file, self.prev_end, self.prev_end))
        };
        Ok(Expr {
            kind: ExprKind::If { cond: Box::new(cond), with_name, then_: Box::new(then_), else_: Box::new(else_) },
            span: self.since(start),
        })
    }

    /// `"loop" "(" (loop_var ("," loop_var)* ","?)? ")" "->" expr where? block`.
    fn loop_expr(&mut self) -> P<Expr> {
        let start = self.bump();
        self.expect(Tok::LParen, "`(` after `loop`")?;
        let mut vars = Vec::new();
        loop {
            if self.at(&Tok::RParen) {
                break;
            }
            vars.push(self.loop_var()?);
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen, "`,` or `)`")?;
        self.expect(Tok::Arrow, "`->` and the loop's result type")?;
        let ret = self.expr()?;
        vars.extend(self.loop_conditions(start)?);
        let ends = if self.at_word(ENDS) || self.at_word(FOREVER) {
            let word = self.span();
            match self.end()? {
                (_, Some(m)) => Rounds::By(Box::new(m)),
                (Ends::Forever, None) => Rounds::Forever,
                (_, None) => {
                    let found = self.cur().describe();
                    let message = format!("a loop that `ends`: expected `by` and what gets smaller after `ends`, found {found}");
                    self.diags.push(Diag::new(codes::ENDS_WITHOUT_MEASURE, word, message));
                    Rounds::Unsaid
                }
            }
        } else {
            Rounds::Unsaid
        };
        if !self.at(&Tok::LBrace) {
            return self.fail(match ends {
                Rounds::Unsaid => "`where`, `ends by`, `forever` or `{` to start the loop body",
                Rounds::By(_) | Rounds::Forever => "`{` to start the loop body",
            });
        }
        let body = self.block()?;
        Ok(Expr { kind: ExprKind::Loop { vars, ret: Box::new(ret), ends, body: Box::new(body) }, span: self.since(start) })
    }

    /// `for IDENT in lo..hi`, or `in v`, `(with IDENT: T = e)? (where condition,+)? { .. }`.
    fn for_expr(&mut self) -> P<Expr> {
        let start = self.bump();
        let var = self.ident("a variable name")?;
        if !self.at_word("in") {
            return self.fail("`in` and what to go through: `lo..hi`, `lo..=hi` or a value with elements");
        }
        self.bump();
        let of = self.chain(Level::Sum)?;
        let over = if self.at(&Tok::DotDot) || self.at(&Tok::DotDotEq) {
            let closed = self.at(&Tok::DotDotEq);
            self.bump();
            Over::Range { lo: of, hi: self.chain(Level::Sum)?, closed }
        } else {
            Over::Each(of)
        };
        let carried = if self.eat(Tok::With) { Some(self.loop_var()?) } else { None };
        if let Some(v) = carried.as_ref().filter(|v| v.mult == Mult::Ghost) {
            self.diags.push(Diag::new(codes::UNEXPECTED_TOKEN, v.span, "after `with` in a `for`: expected a value, found a `ghost` one"));
        }
        let conditions = self.loop_conditions(start)?;
        if !self.at(&Tok::LBrace) {
            return self.fail(if carried.is_some() { "`where` or `{`" } else { "`..`, `with`, `where` or `{`" });
        }
        let body = self.block()?;
        let f = For { var, over, carried, conditions, body };
        Ok(Expr { kind: ExprKind::Short(Box::new(Short::For(Box::new(f)))), span: self.since(start) })
    }

    /// What a `where` says is true when the loop starts, too.
    fn loop_conditions(&mut self, start: Span) -> P<Vec<LoopVar>> {
        let as_variable = |c: Param| LoopVar {
            mult: Mult::Ghost,
            name: c.name,
            init: Expr { kind: ExprKind::Auto, span: Span::new(start.file, c.span.end, c.span.end) },
            ty: c.ty,
            span: c.span,
        };
        Ok(self.conditions()?.into_iter().map(as_variable).collect())
    }

    /// `"ref"? IDENT ":" expr "=" expr` or `"ghost" IDENT ":" expr ("=" expr)?`: a fact that `auto`
    /// proves when the loop starts needs no initial value.
    fn loop_var(&mut self) -> P<LoopVar> {
        let start = self.span();
        let lent = self.eat(Tok::Ref);
        let ghost = !lent && self.eat(Tok::Ghost);
        let name = self.ident(if ghost { "a variable name" } else { "a loop variable or `)`" })?;
        self.expect(Tok::Colon, "`:`")?;
        let ty = self.expr()?;
        let init = if ghost && matches!(self.cur(), Tok::Comma | Tok::RParen) {
            Expr { kind: ExprKind::Auto, span: Span::new(start.file, self.prev_end, self.prev_end) }
        } else {
            self.expect(Tok::Assign, "`=` and the initial value")?;
            self.expr()?
        };
        let mult = match (lent, ghost) {
            (true, _) => Mult::Ref,
            (_, true) => Mult::Ghost,
            _ => Mult::Many,
        };
        Ok(LoopVar { mult, name, ty, init, span: self.since(start) })
    }

    /// The rest of `auto(f, !g)`, which is `%use(f, %without(g, auto))`.
    fn told(&mut self, start: Span) -> P<Expr> {
        self.bump();
        let mut told = Vec::new();
        loop {
            let form = if self.eat(Tok::Bang) { WITHOUT } else { USE };
            let path = self.path("the name of a lemma")?;
            told.push((form, Expr { kind: ExprKind::Name(path.name), span: path.span }));
            if !self.eat(Tok::Comma) || self.at(&Tok::RParen) {
                break;
            }
        }
        self.expect(Tok::RParen, "`,` or `)`")?;
        let span = self.since(start);
        Ok(told.into_iter().rev().fold(Expr { kind: ExprKind::Auto, span }, |rest, (form, lemma)| {
            let callee = Box::new(Expr { kind: ExprKind::Global(form), span: lemma.span });
            Expr { kind: ExprKind::Call { callee, groups: vec![ArgGroup::new(vec![lemma, rest], span)] }, span }
        }))
    }

    fn lambda(&mut self) -> P<Expr> {
        let start = self.bump();
        let params = self.params_of(false, false, None, true)?;
        self.expect(Tok::FatArrow, "`=>`")?;
        let body = self.expr()?;
        Ok(Expr { kind: ExprKind::Lam { params, body: Box::new(body), is_proc: false }, span: self.since(start) })
    }
}
