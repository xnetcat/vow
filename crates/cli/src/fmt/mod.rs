//! `vow fmt`: one canonical layout. It works on the token stream and the nesting of its
//! brackets, not on the grammar of expressions, so that a new form of syntax needs at
//! most a line here (how its tokens are spaced). Every token is printed as written;
//! only space, line breaks, the commas after the last item of a list and the `;` that a
//! statement does not need change. The
//! result is checked against the input: the same parse trees and the same comments, or
//! nothing is written.
//!
//! Before that, final arguments `auto` that a call could leave out are dropped, a final
//! `Unit.unit` of a block, and an `else` that does nothing ([`implied`]). These, and the `;`
//! after an `if`, `match`, `loop` or block that is a statement, are the only things that are
//! not written as they were.
//!
//! The layout (LANGUAGE.md 10): two spaces of indentation; a construct is on one line
//! when it fits in 100 columns, except that a block with statements and a `match` with
//! several arms are always broken; broken lists have a trailing comma where the grammar
//! allows one; comments stay where they are; at most one empty line in a row is kept,
//! between declarations, statements, arms and constructors and around comments.

mod doc;
mod implied;
pub mod light;

use std::cell::RefCell;

use vow_core::Diag;
use vow_syntax::{Tok, Token};

use doc::{group, literal, nest, text, Doc};

/// Why a file was not formatted.
#[derive(Debug)]
pub enum FormatError {
    /// The input does not lex or parse.
    Syntax(Vec<Diag>),
    /// The formatter would have changed the program or lost a comment: its own bug.
    Unfaithful(String),
}

struct Comment {
    text: String,
    blank: bool,
}

/// What lies around a token.
#[derive(Default)]
struct Trivia {
    /// Comments on lines of their own before it.
    leading: Vec<Comment>,
    /// A comment after it on its line.
    trailing: Option<String>,
    /// An empty line before it, after the leading comments.
    blank: bool,
}

struct Source<'a> {
    src: &'a str,
    tokens: Vec<Token>,
    trivia: Vec<Trivia>,
}

impl<'a> Source<'a> {
    fn new(src: &'a str) -> Source<'a> {
        let tokens = whole_texts(vow_syntax::tokens(src));
        let mut trivia: Vec<Trivia> = tokens.iter().map(|_| Trivia::default()).collect();
        let mut end = 0;
        for (i, t) in tokens.iter().enumerate() {
            let gap = &src[end..t.span.start as usize];
            let mut blank = false;
            for (n, line) in gap.split('\n').enumerate() {
                match line.find("//") {
                    Some(at) => {
                        let text = line[at..].trim_end().to_string();
                        if n == 0 && i > 0 {
                            trivia[i - 1].trailing = Some(text);
                        } else {
                            trivia[i].leading.push(Comment { text, blank });
                        }
                        blank = false;
                    }
                    // A line with nothing on it, not the rest of the previous token's
                    // line nor the indentation of this one.
                    None => blank |= n > 0 && n < gap.matches('\n').count(),
                }
            }
            trivia[i].blank = blank;
            end = t.span.end as usize;
        }
        behind_separators(&tokens, &mut trivia);
        Source { src, tokens, trivia }
    }

    fn tok(&self, i: usize) -> &Tok {
        &self.tokens[i].tok
    }

    fn passes_on(&self, i: usize) -> bool {
        vow_syntax::passes_on(&self.tokens, i)
    }

    fn spelled(&self, i: usize) -> &str {
        let s = self.tokens[i].span;
        &self.src[s.start as usize..s.end as usize]
    }

    /// The comments before token `i`, and the empty line before it when `blanks`.
    fn before(&self, i: usize, blanks: bool, out: &mut Vec<Doc>) {
        let t = &self.trivia[i];
        for (k, c) in t.leading.iter().enumerate() {
            if c.blank && (blanks || k > 0) {
                out.push(Doc::Blank);
            }
            out.push(Doc::Comment { text: c.text.clone(), own_line: true });
        }
        if t.blank && (blanks || !t.leading.is_empty()) {
            out.push(Doc::Blank);
        }
    }

    fn after(&self, i: usize, out: &mut Vec<Doc>) {
        if let Some(c) = &self.trivia[i].trailing {
            out.push(Doc::Comment { text: c.clone(), own_line: false });
        }
    }
}

/// Moves the comments before a `,` or `;` behind it, where the layout has them: what it writes is read as
/// the same comments of the same tokens, and so has the same layout. The first one after the item stays on
/// its line; the others are above what follows.
fn behind_separators(tokens: &[Token], trivia: &mut [Trivia]) {
    for i in 1..tokens.len().saturating_sub(1) {
        if !matches!(tokens[i].tok, Tok::Comma | Tok::Semi) {
            continue;
        }
        let Trivia { leading: mut below, trailing, mut blank } = std::mem::take(&mut trivia[i]);
        let on_line = trivia[i - 1].trailing.take();
        if on_line.is_none() && below.is_empty() {
            trivia[i].trailing = trailing;
            continue;
        }
        trivia[i].trailing = on_line;
        if let Some(text) = trailing {
            below.push(Comment { text, blank: std::mem::take(&mut blank) });
        }
        if below.is_empty() {
            continue;
        }
        let next = &mut trivia[i + 1];
        *next.leading.first_mut().map_or(&mut next.blank, |c| &mut c.blank) |= blank;
        below.append(&mut next.leading);
        next.leading = below;
    }
}

/// `tokens` with each text with values, `$"a {x} b"`, as one string: it stands on one line, and
/// what is in it is printed as written.
fn whole_texts(tokens: Vec<Token>) -> Vec<Token> {
    let mut out: Vec<Token> = Vec::with_capacity(tokens.len());
    // How many texts are around the token.
    let mut depth = 0;
    for t in tokens {
        let open = matches!(t.tok, Tok::TextOpen(_));
        match out.last_mut() {
            Some(text) if depth > 0 => text.span.end = t.span.end,
            _ if open => out.push(Token { tok: Tok::Str(Vec::new()), span: t.span }),
            _ => out.push(t.clone()),
        }
        match t.tok {
            Tok::TextOpen(_) => depth += 1,
            Tok::TextClose(_) => depth -= 1,
            _ => {}
        }
    }
    out
}

/// A token, or a pair of brackets and what is between them.
enum Node {
    Tok(usize),
    Group { open: usize, close: usize, inside: Vec<Node> },
}

impl Node {
    fn first(&self) -> usize {
        match self {
            Node::Tok(i) => *i,
            Node::Group { open, .. } => *open,
        }
    }

    fn last(&self) -> usize {
        match self {
            Node::Tok(i) => *i,
            Node::Group { close, .. } => *close,
        }
    }
}

/// Nests the tokens of a file that parses, so its brackets match.
fn tree(source: &Source) -> Vec<Node> {
    let mut stack: Vec<(usize, Vec<Node>)> = Vec::new();
    let mut top = Vec::new();
    for i in 0..source.tokens.len() {
        match source.tok(i) {
            Tok::LParen | Tok::LBrace | Tok::LBracket => stack.push((i, std::mem::take(&mut top))),
            Tok::RParen | Tok::RBrace | Tok::RBracket => {
                if let Some((open, outer)) = stack.pop() {
                    let inside = std::mem::replace(&mut top, outer);
                    top.push(Node::Group { open, close: i, inside });
                }
            }
            Tok::Eof => {}
            _ => top.push(Node::Tok(i)),
        }
    }
    top
}

struct Formatter<'a> {
    s: Source<'a>,
    /// For each token, whether the trivia before and after it is placed by the construct
    /// around it, so that the token is printed alone.
    placed: RefCell<Vec<(bool, bool)>>,
}

/// Whether a token is an operator that goes between two operands, with a space on each
/// side and possibly a line break before it. Punctuation this does not name is one, so
/// that a new operator needs nothing here.
fn is_operator(t: &Tok) -> bool {
    use Tok::*;
    !matches!(
        t,
        Ident(_)
            | Int(_)
            | Float(_)
            | Str(_)
            | Type
            | Fn
            | Proc
            | Axiom
            | Ghost
            | Let
            | Match
            | With
            | As
            | Returns
            | If
            | Else
            | True
            | False
            | Universe
            | Own
            | Ref
            | Loop
            | Continue
            | Break
            | Auto
            | Import
            | Extern
            | Export
            | Builtin
            | Decreases
            | LParen
            | RParen
            | LBrace
            | RBrace
            | LBracket
            | RBracket
            | Comma
            | Semi
            | Colon
            | Dot
            | Question
            | Error
            | Eof
            | Assign
            | FatArrow
            | Bang
            | DotDot
            | DotDotEq
    )
}

/// How much an operator binds; words that a line may be broken before bind least.
fn level(t: &Tok) -> u8 {
    use Tok::*;
    match t {
        OrOr => 1,
        AndAnd => 2,
        EqEq | NotEq | Lt | Le | Gt | Ge | EqEqDot | LtDot | LeDot | GtDot | GeDot | NotEqDot => 3,
        Plus | Minus | PlusWraps | MinusWraps | PlusDot | MinusDot => 4,
        Star | StarWraps | StarDot | SlashDot => 5,
        _ => 0,
    }
}

/// Puts what the operators that bind more join into one segment each. `levels[i]` is that of the operator which `items[i + 1]`
/// begins with.
fn by_level(items: Vec<Doc>, levels: &[u8]) -> Vec<Doc> {
    let Some(least) = levels.iter().min() else { return items };
    if levels.iter().all(|l| l == least) {
        return items;
    }
    let mut out = Vec::new();
    let mut items = items.into_iter();
    // The operators of each segment but the one it begins with.
    for inside in levels.split(|l| l == least) {
        out.push(filled(by_level(items.by_ref().take(inside.len() + 1).collect(), inside)));
    }
    out
}

/// Whether an operand can end with this token, so that a `-` after it subtracts.
fn ends_operand(t: &Tok) -> bool {
    use Tok::*;
    matches!(t, Ident(_) | Int(_) | Float(_) | Str(_) | True | False | Auto | Question | Own | Universe | RParen | RBrace | RBracket)
}

impl Formatter<'_> {
    /// Whether a space separates token `a` from token `b` on a line. `header` is set in
    /// the head of a `type` or `builtin type`, whose `:` has a space before it.
    fn space(&self, a: usize, b: usize, header: bool) -> bool {
        use Tok::*;
        let (x, y) = (self.s.tok(a), self.s.tok(b));
        match (x, y) {
            // The list of a `const`.
            (Assign, LBracket) => true,
            (LParen | LBracket | Dot | Bang | DotDot | DotDotEq | At, _)
            | (_, RParen | LBracket | RBracket | Comma | Semi | Dot | DotDot | DotDotEq) => false,
            (_, Question) if self.s.passes_on(b) => false,
            (Question, LParen) if self.s.passes_on(a) => false,
            (_, Colon) => header,
            (Minus, _) if a == 0 || !ends_operand(self.s.tok(a - 1)) => false,
            // `where (a)` and `x in (a)..b` are no calls.
            (Ident(w), LParen) if matches!(w.as_str(), "where" | "in") && a > 0 && ends_operand(self.s.tok(a - 1)) => true,
            // `-> ref(a, b) T`; `match ref (e) ..` has a space.
            (Ref, LParen) if a > 0 && *self.s.tok(a - 1) == Arrow => false,
            (Ident(_) | RParen | RBracket | Universe | Continue | Break | Fn | Proc | Auto, LParen) => false,
            _ => true,
        }
    }

    /// Whether token `i` after token `prev` is the word that starts conditions: a name never
    /// follows an operand.
    fn is_where(&self, prev: usize, i: usize) -> bool {
        matches!(self.s.tok(i), Tok::Ident(w) if w == "where") && ends_operand(self.s.tok(prev))
    }

    /// The comments and the text of one token.
    fn token(&self, i: usize, out: &mut Vec<Doc>) {
        let (before, after) = self.placed.borrow()[i];
        if !before {
            self.s.before(i, false, out);
        }
        out.push(literal(self.s.spelled(i)));
        if !after {
            self.s.after(i, out);
        }
    }

    fn close(&self, i: usize, out: &mut Vec<Doc>) {
        if !self.placed.borrow()[i].1 {
            self.s.after(i, out);
        }
    }

    /// The segments of `nodes`, broken before each operator that binds least: see [`Doc::Fill`]. What binds more is inside of
    /// a segment, so `a && 0 < n` is broken before the `&&`. In a head that has a `where` after it the brackets of the result
    /// type are the last to be broken.
    fn sequence(&self, nodes: &[Node], header: bool, before_where: bool) -> Vec<Doc> {
        let mut segments: Vec<Vec<Doc>> = vec![Vec::new()];
        let mut levels = Vec::new();
        let mut i = 0;
        let mut in_result = false;
        while i < nodes.len() {
            let prev = i.checked_sub(1).map(|p| nodes[p].last());
            let node = &nodes[i];
            let here = node.first();
            // The result type of a function stays with the `)` of its parameters, which
            // are broken instead.
            let result = matches!(node, Node::Tok(t) if *self.s.tok(*t) == Tok::Arrow)
                && i > 0
                && matches!(nodes[i - 1], Node::Group { .. })
                && nodes[..i].iter().any(|n| matches!(n, Node::Tok(t) if matches!(self.s.tok(*t), Tok::Fn | Tok::Proc)))
                && !nodes[..i].iter().any(|n| matches!(n, Node::Tok(t) if *self.s.tok(*t) == Tok::Arrow));
            in_result |= result && before_where;
            let break_before = i > 0
                && !result
                && match node {
                    Node::Tok(t) => {
                        let tok = self.s.tok(*t);
                        matches!(tok, Tok::Returns | Tok::Decreases)
                            || self.is_needs(&nodes[i - 1..])
                            || (is_operator(tok) && !(*tok == Tok::Minus && !prev.is_some_and(|p| ends_operand(self.s.tok(p)))))
                    }
                    Node::Group { .. } => false,
                };
            if break_before {
                segments.push(Vec::new());
                levels.push(level(self.s.tok(here)));
            }
            let Some(out) = segments.last_mut() else { break };
            if !break_before && prev.is_some_and(|p| self.space(p, here, header)) {
                out.push(text(" "));
            }
            match node {
                Node::Tok(t) if *self.s.tok(*t) == Tok::If => {
                    let (doc, next) = self.if_chain(nodes, i, header);
                    out.push(doc);
                    i = next;
                    continue;
                }
                Node::Tok(t) if *self.s.tok(*t) == Tok::Loop => {
                    if let Some((doc, next)) = self.loop_form(nodes, i, header) {
                        out.push(doc);
                        i = next;
                        continue;
                    }
                    self.token(*t, out);
                }
                Node::Tok(t) if self.is_for(&nodes[i..]) => {
                    if let Some((doc, next)) = self.for_form(nodes, i, header) {
                        out.push(doc);
                        i = next;
                        continue;
                    }
                    self.token(*t, out);
                }
                Node::Tok(t) => self.token(*t, out),
                Node::Group { .. } => {
                    let call = prev
                        .is_some_and(|p| matches!(self.s.tok(p), Tok::Ident(_) | Tok::RParen | Tok::RBracket | Tok::Loop | Tok::Continue));
                    let binders = matches!(nodes.get(i + 1), Some(Node::Tok(t)) if *self.s.tok(*t) == Tok::FatArrow);
                    let lambda = prev.is_some_and(|p| matches!(self.s.tok(p), Tok::Fn));
                    let index = *self.s.tok(here) == Tok::LBracket;
                    let list = index && !call;
                    let doc = self.bracket(node, list || call && !binders && !lambda && !index);
                    out.push(if in_result && *self.s.tok(here) != Tok::LBrace { Doc::Last(Box::new(doc)) } else { doc });
                }
            }
            i += 1;
        }
        by_level(segments.into_iter().map(Doc::Concat).collect(), &levels)
    }

    /// An expression or part of a declaration.
    fn line(&self, nodes: &[Node], header: bool) -> Doc {
        // The conditions after a `where` are on a line of their own when not all fits on one.
        // Those of a loop are in its head, which is laid out alone.
        let is_loop = |i: &usize| matches!(nodes[*i], Node::Tok(t) if *self.s.tok(t) == Tok::Loop) || self.is_for(&nodes[*i..]);
        let head = (0..nodes.len()).find(is_loop).unwrap_or(nodes.len());
        let mut starts = 1..head;
        if let Some(w) = starts.find(|&i| matches!(nodes[i], Node::Tok(t) if self.is_where(nodes[i - 1].last(), t))) {
            let (head, conditions) = nodes.split_at(w);
            // The services after them stay on their line or are below them.
            let services = (1..conditions.len()).find(|&i| self.is_needs(&conditions[i - 1..])).unwrap_or(conditions.len());
            let (conditions, services) = conditions.split_at(services);
            let mut after = vec![Doc::Line, self.conditions(conditions, false)];
            if !services.is_empty() {
                after.push(group(Doc::Concat(vec![Doc::Line, filled(self.sequence(services, header, false))])));
            }
            return group(Doc::Concat(vec![self.carried(head, header, true), nest(Doc::Concat(after))]));
        }
        if head == nodes.len() {
            self.carried(nodes, header, false)
        } else {
            filled(self.sequence(nodes, header, false))
        }
    }

    /// `i in a..b with s: T = e`, the head of a `for`, broken before the `with` first. Anything else is filled.
    fn carried(&self, nodes: &[Node], header: bool, before_where: bool) -> Doc {
        let tok = |i: usize| match nodes.get(i) {
            Some(Node::Tok(t)) => Some(self.s.tok(*t)),
            _ => None,
        };
        let carries = |i: &usize| matches!((tok(*i), tok(i + 1), tok(i + 2)), (Some(Tok::With), Some(Tok::Ident(_)), Some(Tok::Colon)));
        let Some(at) = (1..nodes.len()).find(carries) else { return filled(self.sequence(nodes, header, before_where)) };
        let (over, variable) = nodes.split_at(at);
        let variable = nest(Doc::Concat(vec![Doc::Line, filled(self.sequence(variable, header, before_where))]));
        group(Doc::Concat(vec![filled(self.sequence(over, header, false)), variable]))
    }

    /// `where c, d`, broken between the conditions first.
    fn conditions(&self, nodes: &[Node], header: bool) -> Doc {
        let parts = split(&self.s, nodes, &Tok::Comma);
        let mut items = Vec::new();
        for (n, (part, comma)) in parts.iter().enumerate() {
            let mut item = Vec::new();
            // One after the last condition says nothing.
            let doc = (n + 1 < parts.len()).then(|| text(","));
            self.item(part, *comma, doc, false, header, &mut item);
            items.push(Doc::Concat(item));
        }
        group(Doc::Fill { items, indent: true })
    }

    /// `if c { .. } else if d { .. } else { .. }` from `nodes[start]`: one group, so
    /// that its blocks are all broken or none. Returns the document and the index after.
    fn if_chain(&self, nodes: &[Node], start: usize, header: bool) -> (Doc, usize) {
        let is = |n: Option<&Node>, t: Tok| matches!(n, Some(Node::Tok(i)) if *self.s.tok(*i) == t);
        let brace = |n: &Node| matches!(n, Node::Group { open, .. } if *self.s.tok(*open) == Tok::LBrace);
        let mut out = Vec::new();
        let mut i = start;
        loop {
            // At `if`.
            self.token(nodes[i].first(), &mut out);
            out.push(text(" "));
            let cond = i + 1;
            let Some(then) = (cond..nodes.len()).find(|&k| brace(&nodes[k]) && is(nodes.get(k + 1), Tok::Else)) else {
                // Without an `else`, the block is what comes last.
                match nodes[cond..].split_last() {
                    Some((then, c)) if !c.is_empty() && brace(then) => {
                        out.extend([self.line(c, header), text(" "), self.braces(then)]);
                    }
                    _ => out.push(self.line(&nodes[cond..], header)),
                }
                return (group(Doc::Concat(out)), nodes.len());
            };
            out.push(self.line(&nodes[cond..then], header));
            out.push(text(" "));
            out.push(self.braces(&nodes[then]));
            out.push(text(" "));
            self.token(nodes[then + 1].first(), &mut out);
            out.push(text(" "));
            i = then + 2;
            if !is(nodes.get(i), Tok::If) {
                if let Some(n) = nodes.get(i) {
                    out.push(self.braces(n));
                }
                return (group(Doc::Concat(out)), i + 1);
            }
        }
    }

    /// `loop (vars) -> R { body }` from `nodes[start]`: like a declaration, the body
    /// follows the head, so that a head broken over lines does not indent it further.
    fn loop_form(&self, nodes: &[Node], start: usize, header: bool) -> Option<(Doc, usize)> {
        let brace = |n: &Node| matches!(n, Node::Group { open, .. } if *self.s.tok(*open) == Tok::LBrace);
        let vars = nodes.get(start + 1).filter(|n| !brace(n))?;
        let body = (start + 3..nodes.len()).rev().find(|&k| brace(&nodes[k]))?;
        let mut out = Vec::new();
        self.token(nodes[start].first(), &mut out);
        out.push(text(" "));
        out.push(self.bracket(vars, true));
        out.push(text(" "));
        out.push(self.line(&nodes[start + 2..body], header));
        out.push(text(" "));
        out.push(self.braces(&nodes[body]));
        Some((group(Doc::Concat(out)), body + 1))
    }

    /// `for x in v with s: T = e where c { body }` from `nodes[start]`, laid out like a `loop`.
    fn for_form(&self, nodes: &[Node], start: usize, header: bool) -> Option<(Doc, usize)> {
        let end = start + self.closed(&nodes[start..])?;
        let mut out = Vec::new();
        self.token(nodes[start].first(), &mut out);
        out.extend([text(" "), self.line(&nodes[start + 1..end - 1], header), text(" "), self.braces(&nodes[end - 1])]);
        Some((group(Doc::Concat(out)), end))
    }

    fn bracket(&self, node: &Node, list: bool) -> Doc {
        let Node::Group { open, close, inside } = node else { return Doc::Concat(Vec::new()) };
        if *self.s.tok(*open) == Tok::LBrace {
            return group(self.braces(node));
        }
        let mut out = Vec::new();
        if inside.is_empty() && self.s.trivia[*close].leading.is_empty() && self.s.trivia[*open].trailing.is_none() {
            if !self.placed.borrow()[*open].0 {
                self.s.before(*open, false, &mut out);
            }
            out.push(text(self.s.spelled(*open)));
            out.push(text(self.s.spelled(*close)));
            self.close(*close, &mut out);
            return Doc::Concat(out);
        }
        self.token(*open, &mut out);
        let parts = split(&self.s, inside, &Tok::Comma);
        let call = list && self.ends_in_lambda(&parts, *close);
        let mut items = Vec::new();
        for (n, (part, comma)) in parts.iter().enumerate() {
            let last = n + 1 == parts.len();
            let mut item = Vec::new();
            let comma_doc = if !last { Some(text(",")) } else { (list && !call).then_some(Doc::IfBroken(",")) };
            // Also in the head of a `type`, the `:` of a parameter has no space before it.
            self.item(part, *comma, comma_doc, false, false, &mut item);
            items.push(Doc::Concat(item));
        }
        if call {
            out.push(Doc::Call(items));
            out.push(text(self.s.spelled(*close)));
            self.close(*close, &mut out);
            return group(Doc::Concat(out));
        }
        // Fields with options stand below each other, when not all of them fit into one line.
        let options = parts.iter().any(|(p, _)| p.iter().any(|n| matches!(n, Node::Tok(i) if *self.s.tok(*i) == Tok::At)));
        let list = match options {
            true => {
                Doc::Concat(items.into_iter().enumerate().flat_map(|(i, d)| [(i > 0).then_some(Doc::Line), Some(d)]).flatten().collect())
            }
            false => Doc::Fill { items, indent: false },
        };
        let mut body = vec![Doc::Soft, list];
        self.s.before(*close, false, &mut body);
        out.push(nest(Doc::Concat(body)));
        out.push(Doc::Soft);
        out.push(text(self.s.spelled(*close)));
        self.close(*close, &mut out);
        group(Doc::Concat(out))
    }

    /// Whether the last of these arguments is a lambda with a block or a `match`, and no comment stands between it and the `)`.
    fn ends_in_lambda(&self, parts: &[(&[Node], Option<usize>)], close: usize) -> bool {
        let Some((part, comma)) = parts.last() else { return false };
        let is = |n: Option<&Node>, t: &[Tok]| matches!(n, Some(Node::Tok(i)) if t.contains(self.s.tok(*i)));
        let block = |n: Option<&Node>| matches!(n, Some(Node::Group { open, .. }) if *self.s.tok(*open) == Tok::LBrace);
        let (Some(first), Some(last)) = (part.first(), part.last()) else { return false };
        let arrow = part.iter().position(|n| is(Some(n), &[Tok::FatArrow]));
        let ends = [Some(last.last()), *comma].into_iter().flatten().all(|i| self.s.trivia[i].trailing.is_none());
        is(Some(first), &[Tok::Fn, Tok::Proc])
            && block(Some(last))
            && arrow.is_some_and(|a| a + 2 == part.len() || is(part.get(a + 1), &[Tok::Match]))
            && ends
            && comma.is_none_or(|c| self.s.trivia[c].leading.is_empty())
            && self.s.trivia[close].leading.is_empty()
    }

    /// One item of a list with its separator. A comment after the item stays after the
    /// separator ([`behind_separators`]).
    fn item(&self, part: &[Node], separator: Option<usize>, doc: Option<Doc>, blanks: bool, header: bool, out: &mut Vec<Doc>) {
        let (Some(first), Some(last)) = (part.first(), part.last()) else { return };
        self.s.before(first.first(), blanks, out);
        // The comments at both ends are placed here, not by the item's own layout: but by that of an item
        // around it that has the same end.
        self.placed.borrow_mut()[first.first()].0 = true;
        let outside = std::mem::replace(&mut self.placed.borrow_mut()[last.last()].1, true);
        out.push(self.par_let(part).unwrap_or_else(|| self.line(part, header)));
        out.extend(doc);
        match separator {
            Some(sep) => self.s.after(sep, out),
            None if !outside => self.s.after(last.last(), out),
            None => {}
        }
    }

    /// The layout of `par let a = .., b = ..`: on one line, or each branch on its own.
    fn par_let(&self, nodes: &[Node]) -> Option<Doc> {
        let [Node::Tok(par), Node::Tok(let_), ..] = nodes else { return None };
        if !matches!(self.s.tok(*par), Tok::Ident(w) if &**w == "par") || *self.s.tok(*let_) != Tok::Let {
            return None;
        }
        // A comment before `par` ends its line, so what follows it must not be nested yet; one
        // after the first branch stands above the second, so it must.
        let (mut first_line, mut rest) = (Vec::new(), Vec::new());
        for (n, (branch, comma)) in split(&self.s, nodes, &Tok::Comma).into_iter().enumerate() {
            let first = branch.first()?;
            if n > 0 {
                rest.push(Doc::Line);
                self.s.before(first.first(), false, &mut rest);
                self.placed.borrow_mut()[first.first()].0 = true;
            }
            let out = if n == 0 { &mut first_line } else { &mut rest };
            out.push(self.line(branch, false));
            if let Some(comma) = comma {
                out.push(text(","));
                self.s.after(comma, &mut rest);
            }
        }
        first_line.push(nest(Doc::Concat(rest)));
        Some(group(Doc::Concat(first_line)))
    }

    /// The layout of a `{ .. }`, without the group around it.
    fn braces(&self, node: &Node) -> Doc {
        let Node::Group { open, close, inside } = node else { return self.line(std::slice::from_ref(node), false) };
        let mut head = Vec::new();
        self.token(*open, &mut head);
        let arm = |v: &[Node]| {
            let fat = |n: Option<&Node>| matches!(n, Some(Node::Tok(i)) if *self.s.tok(*i) == Tok::FatArrow);
            let minus = matches!(v.first(), Some(Node::Tok(i)) if *self.s.tok(*i) == Tok::Minus);
            let v = if minus { &v[1..] } else { v };
            matches!(v.first(), Some(Node::Tok(i)) if matches!(self.s.tok(*i), Tok::Ident(_) | Tok::True | Tok::False | Tok::Int(_) | Tok::Str(_)))
                && (fat(v.get(1)) || (matches!(v.get(1), Some(Node::Group { .. })) && fat(v.get(2))))
        };
        // The constructors of a data type: names with fields, separated by commas. So are the
        // operations of a service, which are long enough for lines of their own.
        let (ctors, ops) = (self.is_type_body(*open), self.is_service_body(*open));
        // The new values after `x with`.
        let fields = open.checked_sub(1).is_some_and(|before| *self.s.tok(before) == Tok::With);
        let commas = arm(inside) || ctors || ops || fields;
        let parts = if ctors || ops || fields { split(&self.s, inside, &Tok::Comma) } else { self.statements(inside, commas) };
        let mut body = Vec::new();
        // A block whose last statement ends with `;` has no final expression.
        let many = parts.len() > 1 || (!commas && parts.iter().any(|(_, sep)| sep.is_some()));
        for (n, (part, sep)) in parts.iter().enumerate() {
            let last = n + 1 == parts.len();
            // Several arms or statements are never on one line.
            body.push(if many && !ctors && !fields { Doc::Hard } else { Doc::Line });
            let doc = match (commas, last) {
                (true, true) => Some(Doc::IfBroken(",")),
                (true, false) => Some(text(",")),
                (false, _) => (sep.is_some() && self.needs_semi(part, parts.get(n + 1))).then(|| text(";")),
            };
            self.item(part, *sep, doc, n > 0, false, &mut body);
        }
        self.s.before(*close, !parts.is_empty(), &mut body);
        let empty = body.is_empty() && self.s.trivia[*open].trailing.is_none();
        head.push(nest(Doc::Concat(body)));
        if !empty {
            head.push(Doc::Line);
        }
        head.push(text("}"));
        self.close(*close, &mut head);
        Doc::Concat(head)
    }

    /// The statements of a block, each with its `;`, and the final expression; or the `arms`
    /// of a `match`, each with its comma.
    fn statements<'n>(&self, nodes: &'n [Node], arms: bool) -> Vec<(&'n [Node], Option<usize>)> {
        let mut out = Vec::new();
        for (part, sep) in if arms { self.arms(nodes) } else { split(&self.s, nodes, &Tok::Semi) } {
            let mut rest = part;
            let body = |v: &[Node]| {
                let arrow = |n: &Node| matches!(n, Node::Tok(i) if *self.s.tok(*i) == Tok::FatArrow);
                if arms {
                    v.iter().position(arrow).map(|i| i + 1)
                } else {
                    Some(0)
                }
            };
            while let Some(end) =
                body(rest).and_then(|b| Some(b + self.closed(&rest[b..])?)).filter(|&end| end < rest.len() && !self.goes_on(&rest[end]))
            {
                out.push((&rest[..end], None));
                rest = &rest[end..];
            }
            out.push((rest, sep));
        }
        out
    }

    /// `nodes` between the commas after arms: not at one between two services of a `provide`.
    fn arms<'n>(&self, nodes: &'n [Node]) -> Vec<(&'n [Node], Option<usize>)> {
        let mut out: Vec<(&[Node], Option<usize>)> = Vec::new();
        let mut start = 0;
        for (part, sep) in split(&self.s, nodes, &Tok::Comma) {
            let end = start + part.len();
            let from = match out.last() {
                // Goes on with the arm before, whose `provide` had no block yet.
                Some((before, _)) if self.open_provide(before) => {
                    let from = start - before.len() - 1;
                    out.pop();
                    from
                }
                _ => start,
            };
            out.push((&nodes[from..end], sep));
            start = end + 1;
        }
        out
    }

    /// Whether the last arm in `part` ends inside of a `provide`, before the block of it.
    fn open_provide(&self, mut part: &[Node]) -> bool {
        while let Some(arrow) = part.iter().position(|n| matches!(n, Node::Tok(i) if *self.s.tok(*i) == Tok::FatArrow)) {
            let body = &part[arrow + 1..];
            match self.closed(body) {
                // An arm that ends with `}` may have no comma after it.
                Some(end) => part = &body[end..],
                None => return self.is_provide(body),
            }
        }
        false
    }

    /// Whether `nodes` starts with a `provide`, which can be a name elsewhere.
    fn is_provide(&self, nodes: &[Node]) -> bool {
        matches!(nodes, [Node::Tok(a), Node::Tok(b), ..] if self.is_word(*a, "provide") && matches!(self.s.tok(*b), Tok::Ident(_)))
    }

    /// Whether `nodes` starts with a `for`, which can be a name elsewhere.
    fn is_for(&self, nodes: &[Node]) -> bool {
        matches!(nodes, [Node::Tok(a), Node::Tok(b), Node::Tok(c), ..]
            if self.is_word(*a, "for") && matches!(self.s.tok(*b), Tok::Ident(_)) && self.is_word(*c, "in"))
    }

    /// Whether the second of `nodes` is the `needs` of a proc: a word between an operand and a name.
    fn is_needs(&self, nodes: &[Node]) -> bool {
        matches!(nodes, [before, Node::Tok(word), Node::Tok(name), ..]
            if self.is_word(*word, "needs") && ends_operand(self.s.tok(before.last())) && matches!(self.s.tok(*name), Tok::Ident(_)))
    }

    fn is_word(&self, i: usize, word: &str) -> bool {
        matches!(self.s.tok(i), Tok::Ident(w) if &**w == word)
    }

    /// Whether the statement `part` needs its `;`: it is not an `if`, `match`, `loop`, `for`, `provide` or
    /// block, it is the last one, or what follows would be read as a part of it.
    fn needs_semi(&self, part: &[Node], next: Option<&(&[Node], Option<usize>)>) -> bool {
        self.closed(part) != Some(part.len()) || next.and_then(|(p, _)| p.first()).is_none_or(|n| self.goes_on(n))
    }

    /// Whether an expression goes on with `n` after a `}`.
    fn goes_on(&self, n: &Node) -> bool {
        match n {
            Node::Tok(i) => *self.s.tok(*i) == Tok::Dot || is_operator(self.s.tok(*i)) || self.s.passes_on(*i),
            Node::Group { open, .. } => matches!(self.s.tok(*open), Tok::LParen | Tok::LBracket),
        }
    }

    /// Where the `if`, `match`, `loop`, `for`, `provide` or block that `nodes` starts with ends.
    fn closed(&self, nodes: &[Node]) -> Option<usize> {
        let tok = |i: usize| match nodes.get(i) {
            Some(Node::Tok(t)) => Some(self.s.tok(*t)),
            _ => None,
        };
        let block = |i: usize| matches!(nodes.get(i), Some(Node::Group { open, .. }) if *self.s.tok(*open) == Tok::LBrace);
        if block(0) {
            return Some(1);
        }
        if self.is_provide(nodes) {
            // Services with commas between them, each with its operations or `=` and a name, then a block.
            let mut i = 1;
            loop {
                i += nodes[i..].iter().position(|n| {
                    matches!(n, Node::Group { open, .. } if *self.s.tok(*open) == Tok::LBrace)
                        || matches!(n, Node::Tok(t) if matches!(self.s.tok(*t), Tok::Comma | Tok::Assign))
                })?;
                if tok(i) == Some(&Tok::Assign) {
                    i += nodes[i..].iter().position(|n| {
                        matches!(n, Node::Group { open, .. } if *self.s.tok(*open) == Tok::LBrace)
                            || matches!(n, Node::Tok(t) if *self.s.tok(*t) == Tok::Comma)
                    })?;
                } else {
                    i += 1;
                }
                if tok(i) != Some(&Tok::Comma) {
                    return block(i).then_some(i + 1);
                }
                i += 1;
            }
        }
        if !matches!(tok(0), Some(Tok::If | Tok::Match | Tok::Loop)) && !self.is_for(nodes) {
            return None;
        }
        // The braces after the condition, the value or the type: not those of an operand, a bound or a first value.
        let mut i = 1;
        let goes_on = |t: &Tok| {
            is_operator(t)
                || matches!(t, Tok::Bang | Tok::With | Tok::Assign | Tok::DotDot | Tok::DotDotEq)
                || matches!(t, Tok::Ident(w) if w == "in")
        };
        while !block(i) || i == 1 || tok(i - 1).is_some_and(goes_on) {
            i += self.closed(nodes.get(i..)?).unwrap_or(1);
            if i >= nodes.len() {
                return None;
            }
        }
        i += 1;
        if tok(0) == Some(&Tok::If) && tok(i) == Some(&Tok::Else) {
            i += 1;
            i += self.closed(&nodes[i..])?;
        }
        Some(i)
    }

    /// Whether the `{` at `open` starts the constructor list of a `type` declaration: the
    /// nearest declaration keyword or closing brace before it is `type`.
    fn is_type_body(&self, open: usize) -> bool {
        // `bench "name" {`.
        if open > 0 && matches!(self.s.tok(open - 1), Tok::Str(_)) {
            return false;
        }
        (0..open).rev().map(|i| self.s.tok(i)).find_map(|t| match t {
            Tok::Type => Some(true),
            Tok::Fn | Tok::Proc | Tok::Axiom | Tok::LBrace | Tok::RBrace => Some(false),
            _ => None,
        }) == Some(true)
    }

    /// Whether the `{` at `open` starts the operations of a service: `service NAME {` or
    /// `service NAME(..) {`, which nothing else looks like.
    fn is_service_body(&self, open: usize) -> bool {
        let mut i = open;
        if i > 0 && *self.s.tok(i - 1) == Tok::RParen {
            let mut depth = 0;
            loop {
                if i == 0 {
                    return false;
                }
                i -= 1;
                match self.s.tok(i) {
                    Tok::RParen => depth += 1,
                    Tok::LParen => depth -= 1,
                    _ => {}
                }
                if depth == 0 {
                    break;
                }
            }
        }
        // Back over the name to the word before it.
        while i > 2 && *self.s.tok(i - 2) == Tok::Dot {
            i -= 2;
        }
        i > 1 && matches!(self.s.tok(i - 1), Tok::Ident(_)) && self.is_word(i - 2, "service")
    }

    /// The top level: imports and declarations, each on lines of their own.
    fn file(&self, nodes: &[Node]) -> Doc {
        let mut out = Vec::new();
        self.declarations(nodes, true, &mut out);
        let eof = self.s.tokens.len() - 1;
        out.push(Doc::Hard);
        self.s.before(eof, !nodes.is_empty(), &mut out);
        // A blank line at the very end is not kept.
        if matches!(out.last(), Some(Doc::Blank)) {
            out.pop();
        }
        Doc::Concat(out)
    }

    /// The braces of a group `rec { .. }`, if `nodes` starts with one.
    fn rec_group<'n>(&self, nodes: &'n [Node]) -> Option<&'n Node> {
        let [Node::Tok(word), braces @ Node::Group { open, inside, .. }, ..] = nodes else { return None };
        let kind = |i: usize| match inside.get(i) {
            Some(Node::Tok(t)) => Some(self.s.tok(*t)),
            _ => None,
        };
        // `rec` can be a name elsewhere, but no block starts like this.
        let member = matches!((kind(0), kind(1)), (Some(Tok::Export), _) | (Some(Tok::Proc | Tok::Fn), Some(Tok::Ident(_))));
        let rec = matches!(self.s.tok(*word), Tok::Ident(w) if &**w == "rec") && *self.s.tok(*open) == Tok::LBrace;
        (rec && member).then_some(braces)
    }

    /// Declarations below each other. `blank`: an empty line before the first one is kept.
    fn declarations(&self, nodes: &[Node], blank: bool, out: &mut Vec<Doc>) {
        let kind = |n: &Node| match n {
            Node::Tok(i) => Some(self.s.tok(*i)),
            Node::Group { .. } => None,
        };
        let starts = |rest: &[Node]| match kind(&rest[0]) {
            Some(Tok::Import | Tok::Type | Tok::Proc | Tok::Axiom | Tok::Extern | Tok::Export | Tok::Builtin) => true,
            // Not the `fn` of a lambda.
            Some(Tok::Fn) => matches!(rest.get(1).and_then(kind), Some(Tok::Ident(_))),
            // These can be names elsewhere, but not before another one.
            Some(Tok::Ident(w)) if ["service", "interface", "instance", "law"].contains(&&**w) => {
                matches!(rest.get(1).and_then(kind), Some(Tok::Ident(_)))
            }
            Some(Tok::Ident(w)) if &**w == "compile" => rest.get(1).and_then(kind) == Some(&Tok::Fn),
            Some(Tok::Ident(w)) if &**w == "bench" => matches!(rest.get(1).and_then(kind), Some(Tok::Str(_))),
            Some(Tok::Ident(w)) if &**w == "const" => {
                let name = rest.iter().skip(1).map(kind).take_while(|t| matches!(t, Some(Tok::Ident(_) | Tok::Dot))).count();
                name > 0 && rest.get(1 + name).and_then(kind) == Some(&Tok::Colon)
            }
            _ => self.rec_group(rest).is_some(),
        };
        let mut i = 0;
        while i < nodes.len() {
            let mut end = i + 1;
            // `export fn`, `compile fn`, `extern proc` and `builtin type` are one start.
            let compile = matches!(kind(&nodes[i]), Some(Tok::Ident(w)) if &**w == "compile");
            if compile || matches!(kind(&nodes[i]), Some(Tok::Export | Tok::Extern | Tok::Builtin)) {
                end += 1;
                // `extern "C" type`
                if matches!(nodes.get(i + 1).and_then(kind), Some(Tok::Str(_))) {
                    end += 1;
                }
            }
            while end < nodes.len() && !starts(&nodes[end..]) {
                end += 1;
            }
            let decl = &nodes[i..end.min(nodes.len())];
            out.push(Doc::Hard);
            self.s.before(decl[0].first(), blank || i > 0, out);
            let last = decl[decl.len() - 1].last();
            self.placed.borrow_mut()[decl[0].first()].0 = true;
            // A comment after the last token does not break the declaration.
            self.placed.borrow_mut()[last].1 = true;
            out.push(self.declaration(decl));
            self.s.after(last, out);
            i = end;
        }
    }

    /// `rec { .. }`, an interface or an instance: the procs of the group or the members below each
    /// other, further in, after `head`.
    fn members(&self, head: Doc, open: usize, inside: &[Node], close: usize) -> Doc {
        let mut out = vec![head, text(" ")];
        self.token(open, &mut out);
        let mut body = Vec::new();
        self.declarations(inside, false, &mut body);
        self.s.before(close, true, &mut body);
        out.push(nest(Doc::Concat(body)));
        out.push(Doc::Hard);
        out.push(text("}"));
        self.close(close, &mut out);
        Doc::Concat(out)
    }

    /// Whether `nodes`, behind the `{ .. }` of a type, are its options or `derive (..)`.
    fn is_type_end(&self, nodes: &[Node]) -> bool {
        match nodes {
            [Node::Tok(word), Node::Group { .. }] => self.is_word(*word, "derive"),
            [Node::Tok(at), ..] => *self.s.tok(*at) == Tok::At,
            _ => false,
        }
    }

    fn declaration(&self, nodes: &[Node]) -> Doc {
        if let (Some(Node::Group { open, close, inside }), Node::Tok(word)) = (self.rec_group(nodes), &nodes[0]) {
            let mut head = Vec::new();
            self.token(*word, &mut head);
            return self.members(Doc::Concat(head), *open, inside, *close);
        }
        if let [Node::Tok(word), .., Node::Group { open, close, inside }] = nodes {
            let named = self.is_word(*word, "interface") || self.is_word(*word, "instance");
            if named && *self.s.tok(*open) == Tok::LBrace && !inside.is_empty() {
                return self.members(group(self.line(&nodes[..nodes.len() - 1], true)), *open, inside, *close);
            }
        }
        let is_type = nodes.iter().take(2).any(|n| matches!(n, Node::Tok(i) if *self.s.tok(*i) == Tok::Type));
        // The body, when the declaration ends in one, is laid out after its head, so that
        // a head broken over lines does not indent it further. It shares the
        // declaration's group: when the whole does not fit, the body is broken.
        let brace = |n: &Node| matches!(n, Node::Group { open, .. } if *self.s.tok(*open) == Tok::LBrace);
        // A condition may have a `{ .. }`, too, but nothing follows the last one of it but operators.
        let body = nodes.iter().rposition(brace).filter(|b| is_type && *b > 0 && self.is_type_end(&nodes[b + 1..]));
        if let Some(b) = body {
            let mut out = vec![self.line(&nodes[..b], true), text(" "), self.braces(&nodes[b]), text(" ")];
            let end = &nodes[b + 1..];
            match end {
                [options @ .., Node::Tok(word), list @ Node::Group { .. }] if self.is_word(*word, "derive") => {
                    if !options.is_empty() {
                        out.extend([self.line(options, false), text(" ")]);
                    }
                    self.token(*word, &mut out);
                    out.extend([text(" "), self.bracket(list, true)]);
                }
                _ => out.push(self.line(end, false)),
            }
            return group(Doc::Concat(out));
        }
        // `type T = A where c derive (..)`.
        if let ([head @ .., Node::Tok(word), list @ Node::Group { .. }], true) = (nodes, is_type) {
            if self.is_word(*word, "derive") && !head.is_empty() {
                let mut out = vec![self.line(head, true), text(" ")];
                self.token(*word, &mut out);
                out.extend([text(" "), self.bracket(list, true)]);
                return group(Doc::Concat(out));
            }
        }
        match nodes.split_last() {
            Some((body @ Node::Group { open, .. }, head)) if *self.s.tok(*open) == Tok::LBrace && !head.is_empty() => {
                let space = text(" ");
                group(Doc::Concat(vec![self.line(head, is_type), space, self.braces(body)]))
            }
            _ => group(self.line(nodes, is_type)),
        }
    }
}

/// The segments of a line that breaks between them.
fn filled(mut items: Vec<Doc>) -> Doc {
    match items.len() {
        1 => items.pop().unwrap_or(Doc::Concat(Vec::new())),
        _ => group(Doc::Fill { items, indent: true }),
    }
}

/// The parts of `nodes` between separators `sep`, each with the separator after it.
fn split<'n>(source: &Source, nodes: &'n [Node], sep: &Tok) -> Vec<(&'n [Node], Option<usize>)> {
    let mut out = Vec::new();
    let mut start = 0;
    for (i, n) in nodes.iter().enumerate() {
        if let Node::Tok(t) = n {
            if source.tok(*t) == sep {
                out.push((&nodes[start..i], Some(*t)));
                start = i + 1;
            }
        }
    }
    if start < nodes.len() {
        out.push((&nodes[start..], None));
    }
    out
}

fn layout(src: &str) -> String {
    let s = Source::new(src);
    let placed = RefCell::new(vec![(false, false); s.tokens.len()]);
    let f = Formatter { s, placed };
    let nodes = tree(&f.s);
    doc::print(&f.file(&nodes))
}

/// The canonical form of the file `path` with contents `src`: [`format`], without the final
/// arguments that it could leave out.
pub fn format_file(path: &str, src: &str) -> Result<String, FormatError> {
    format_open(path, src, &|_| None)
}

/// [`format_file`] with a short form wherever it leaves the program the same ([`light`]). The file
/// has to check.
pub fn format_light(path: &str, src: &str) -> Result<String, FormatError> {
    let mut text = implied::shorten(path, src, &|_| None)?;
    // The end of a round that a `for` leaves out can be all that an `else` had, and without that there can be another short form.
    for _ in 0..light::MOST_TIMES {
        let light = light::lighten(path, &text, &|_| None)?;
        let new = implied::shorten(path, &light, &|_| None)?;
        let done = new == light;
        text = new;
        if done {
            break;
        }
    }
    kept(src, format(&text)?)
}

/// [`format_file`], with the texts of the files that are `open`.
pub fn format_open(path: &str, src: &str, open: crate::load::Open) -> Result<String, FormatError> {
    kept(src, format(&implied::shorten(path, src, open)?)?)
}

/// `out`, which was made from `src`, if it has the comments of that. [`format`] only knows what it was given itself.
fn kept(src: &str, out: String) -> Result<String, FormatError> {
    if !vow_syntax::comments::keeps_comments(src, &out, &[]) {
        return Err(FormatError::Unfaithful("a comment would be lost or moved past another".into()));
    }
    Ok(out)
}

/// The canonical layout of `src`.
pub fn format(src: &str) -> Result<String, FormatError> {
    let before = vow_syntax::tree_text(src).map_err(FormatError::Syntax)?;
    let out = layout(src);
    let after = vow_syntax::tree_text(&out).map_err(|d| FormatError::Unfaithful(format!("the result does not parse: {}", d[0].message)))?;
    if before != after {
        return Err(FormatError::Unfaithful("the result parses to another program".into()));
    }
    kept(src, out)
}
