//! The C side of an `extern "C" proc` (docs/FFI.md): what the function of C is called and how
//! each of its parameters is passed. The Vow side is an ordinary signature, which is all that the
//! kernel and the second checker see.

use std::fmt::{self, Display, Write};
use std::rc::Rc;

/// A type of C that a value can have on its way.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CType {
    /// `bytes` is 1, 2, 4 or 8. In Vow an `i64`.
    Int {
        bytes: u8,
        signed: bool,
    },
    /// `size_t`: 8 bytes without a sign; an argument is not negative.
    Size,
    /// `long`, which has another size on Windows. What a declaration says is the same for every target: an `i64` without a
    /// condition, and `bytes` is 8. [`CType::with_long`] makes it 4 for Windows, where the code around a call tests that a number fits.
    Long {
        bytes: u8,
        signed: bool,
    },
    Bool,
    Float,
    Double,
    /// A pointer that is one of the types of an `extern "C" type`. `maybe`: it may be null, and is
    /// an `option.Owned` in Vow.
    Handle {
        name: Rc<str>,
        maybe: bool,
    },
    /// `const char *`, of which a result is a copy.
    Text {
        maybe: bool,
    },
    /// A pointer as the number that it is: nothing is known of it.
    Address,
    /// A value of Vow in one word, which C keeps as a `void *` and gives back.
    Data,
    Struct(Rc<CStruct>),
}

/// `extern "C" type name { ctor(fields) }`, laid out as C does.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CStruct {
    pub name: Rc<str>,
    pub fields: Vec<(Rc<str>, CType)>,
}

/// One parameter of the function of C.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CArg {
    /// The argument itself. (Of a handle: the pointer, whether it is lent or given away.)
    Value(CType),
    /// `const char *`: the text, with a zero after it, for the time of the call.
    Text,
    /// A pointer to the bytes or numbers of a lent buffer.
    Lent,
    /// The same of a buffer that C may write to, which comes back.
    Buffer,
    /// A pointer to a copy of the argument.
    In(CType),
    /// A pointer to a place that C fills. No argument, but one of the results.
    Out(CType),
    /// A pointer that stays with the one who passes it, `ref`: of a type without contents, or a `c.data`.
    Borrowed(CType),
    /// A pointer to a copy, which C may change and which is one of the results. Of a handle: the
    /// pointer itself, which comes back.
    InOut(CType),
    /// A constant; no argument.
    Is(i64),
    /// A function of Vow that C may call.
    Function(Rc<CFunction>),
    /// No parameter: those after it are the `...` of the function.
    Rest,
}

/// The parameters and the result of a function that C calls.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CFunction {
    /// [`CArg::Value`], [`CArg::Borrowed`], [`CArg::Text`] and [`CArg::In`] only.
    pub args: Vec<CArg>,
    pub ret: Option<CType>,
}

/// How an `extern "C" proc` is linked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Foreign {
    /// As the declaration names it; `vow.pkg` says which file it is.
    pub library: Rc<str>,
    /// The name in C, or a message of Objective-C: `-[Class message:]` or `+[Class message]`.
    pub symbol: Rc<str>,
    pub args: Vec<CArg>,
    /// `None`: `void`.
    pub ret: Option<CType>,
}

/// A message of Objective-C.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message<'a> {
    /// To the class, not to an object, which would be the first argument.
    pub to_class: bool,
    pub class: &'a str,
    pub selector: &'a str,
}

impl Foreign {
    /// The message that the symbol is, if it is one.
    pub fn message(&self) -> Option<Message<'_>> {
        message(&self.symbol)
    }

    /// The function where a `long` has so many bytes.
    #[must_use]
    pub fn with_long(&self, bytes: u8) -> Foreign {
        let ret = self.ret.as_ref().map(|t| t.with_long(bytes));
        Foreign { library: self.library.clone(), symbol: self.symbol.clone(), args: args_with_long(&self.args, bytes), ret }
    }
}

pub fn message(symbol: &str) -> Option<Message<'_>> {
    let to_class = match symbol.as_bytes().first()? {
        b'+' => true,
        b'-' => false,
        _ => return None,
    };
    let (class, selector) = symbol[1..].strip_prefix('[')?.strip_suffix(']')?.split_once(' ')?;
    let name = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'));
    let parts = selector.trim_end_matches(':');
    (name(class) && !selector.is_empty() && parts.split(':').all(name)).then_some(Message { to_class, class, selector })
}

impl CFunction {
    fn with_long(&self, bytes: u8) -> CFunction {
        CFunction { args: args_with_long(&self.args, bytes), ret: self.ret.as_ref().map(|t| t.with_long(bytes)) }
    }
}

fn args_with_long(args: &[CArg], bytes: u8) -> Vec<CArg> {
    args.iter().map(|a| a.with_long(bytes)).collect()
}

impl CArg {
    fn with_long(&self, bytes: u8) -> CArg {
        match self {
            CArg::Value(t) => CArg::Value(t.with_long(bytes)),
            CArg::In(t) => CArg::In(t.with_long(bytes)),
            CArg::Out(t) => CArg::Out(t.with_long(bytes)),
            CArg::Borrowed(t) => CArg::Borrowed(t.with_long(bytes)),
            CArg::InOut(t) => CArg::InOut(t.with_long(bytes)),
            CArg::Function(f) => CArg::Function(Rc::new(f.with_long(bytes))),
            CArg::Text | CArg::Lent | CArg::Buffer | CArg::Is(_) | CArg::Rest => self.clone(),
        }
    }

    /// Whether a call in Vow has an argument for it.
    pub fn passed(&self) -> bool {
        !matches!(self, CArg::Out(_) | CArg::Is(_) | CArg::Rest)
    }
}

impl CType {
    /// The size and the alignment on the targets there are, which agree on them but for a `long`.
    pub fn size_align(&self) -> (u32, u32) {
        match self {
            CType::Int { bytes, .. } | CType::Long { bytes, .. } => (u32::from(*bytes), u32::from(*bytes)),
            CType::Bool => (1, 1),
            CType::Float => (4, 4),
            CType::Struct(s) => {
                let align = s.fields.iter().map(|(_, t)| t.size_align().1).max().unwrap_or(1);
                let end = s.offsets().last().map_or(0, |(o, t)| o + t.size_align().0);
                (end.next_multiple_of(align), align)
            }
            CType::Double | CType::Size | CType::Handle { .. } | CType::Text { .. } | CType::Address | CType::Data => (8, 8),
        }
    }

    /// The type where a `long` has so many bytes.
    #[must_use]
    pub fn with_long(&self, bytes: u8) -> CType {
        match self {
            CType::Long { signed, .. } => CType::Long { bytes, signed: *signed },
            CType::Struct(s) => CType::Struct(Rc::new(s.with_long(bytes))),
            other => other.clone(),
        }
    }

    /// The numbers and pointers that it consists of, each with its place from `at` on.
    pub fn scalars(&self, at: u32, out: &mut Vec<(u32, CType)>) {
        match self {
            CType::Struct(s) => s.offsets().iter().for_each(|(o, t)| t.scalars(at + o, out)),
            t => out.push((at, t.clone())),
        }
    }

    /// The least and the greatest number of Vow that it holds, where that is not every one.
    pub fn range(&self) -> Option<(i64, i64)> {
        match self {
            CType::Int { bytes: 8, .. } | CType::Long { bytes: 8, .. } => None,
            CType::Int { bytes, signed } | CType::Long { bytes, signed } => {
                let bits = 8 * u32::from(*bytes);
                Some(if *signed { (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) })
            }
            CType::Size => Some((0, i64::MAX)),
            _ => None,
        }
    }
}

impl CStruct {
    /// The struct where a `long` has so many bytes.
    #[must_use]
    pub fn with_long(&self, bytes: u8) -> CStruct {
        CStruct { name: self.name.clone(), fields: self.fields.iter().map(|(n, t)| (n.clone(), t.with_long(bytes))).collect() }
    }

    /// Every field with its place.
    pub fn offsets(&self) -> Vec<(u32, CType)> {
        let mut at = 0;
        let place = |(_, t): &(Rc<str>, CType)| {
            let (size, align) = t.size_align();
            let here = u32::next_multiple_of(at, align);
            at = here + size;
            (here, t.clone())
        };
        self.fields.iter().map(place).collect()
    }
}

/// The name of an `extern "C" type` in C: that of Vow with `_` for `.`.
pub fn c_name(name: &str) -> String {
    name.replace('.', "_")
}

impl Display for CType {
    /// As C writes it.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CType::Int { bytes, signed } => write!(f, "{}int{}_t", if *signed { "" } else { "u" }, 8 * u32::from(*bytes)),
            CType::Size => f.write_str("size_t"),
            CType::Long { signed, .. } => f.write_str(if *signed { "long" } else { "unsigned long" }),
            CType::Bool => f.write_str("bool"),
            CType::Float => f.write_str("float"),
            CType::Double => f.write_str("double"),
            CType::Handle { name, .. } => write!(f, "struct {} *", c_name(name)),
            CType::Text { .. } => f.write_str("const char *"),
            CType::Address | CType::Data => f.write_str("void *"),
            CType::Struct(s) => write!(f, "struct {}", c_name(&s.name)),
        }
    }
}

/// `ty *`, with one space.
fn pointer(ty: &CType) -> String {
    let t = ty.to_string();
    if t.ends_with('*') {
        t + "*"
    } else {
        t + " *"
    }
}

/// What becomes of a pointer that is passed, as a comment for the one who compares the declaration with that in C: `taken` by the
/// function that is called, `lent` for the time of the call, or `given` to the caller. Nothing for a number or a struct.
fn said(t: &CType, what: &str) -> String {
    match t {
        CType::Handle { maybe: true, .. } => format!(" /* {what}, may be null */"),
        CType::Handle { .. } | CType::Data => format!(" /* {what} */"),
        CType::Text { maybe: true } => " /* copied, may be null */".into(),
        CType::Text { .. } => " /* copied */".into(),
        CType::Address => " /* untracked */".into(),
        _ => String::new(),
    }
}

impl Display for CArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CArg::Value(t) => write!(f, "{t}{}", said(t, "taken")),
            CArg::Borrowed(t) => write!(f, "{t}{}", said(t, "lent")),
            CArg::Text => f.write_str("const char * /* lent */"),
            CArg::Lent => f.write_str("const void * /* lent */"),
            CArg::Buffer => f.write_str("void * /* lent, and changed */"),
            CArg::In(t) => write!(f, "const {} /* lent */", pointer(t)),
            CArg::InOut(t @ (CType::Handle { .. } | CType::Data)) => write!(f, "{t} /* lent, and changed */"),
            CArg::InOut(t) => write!(f, "{} /* lent, and changed */", pointer(t)),
            CArg::Out(t) => {
                write!(f, "{}{}", pointer(t), Some(said(t, "given")).filter(|s| !s.is_empty()).unwrap_or(" /* given */".into()))
            }
            CArg::Is(n) => write!(f, "{n}"),
            CArg::Function(c) => write!(f, "{} (*)({}){}", ret(&c.ret), params(&c.args), gives(&c.ret)),
            CArg::Rest => f.write_str("..."),
        }
    }
}

fn ret(t: &Option<CType>) -> String {
    t.as_ref().map_or_else(|| "void".into(), CType::to_string)
}

/// The comment about the result of a function.
fn gives(t: &Option<CType>) -> String {
    t.as_ref().map_or_else(String::new, |t| said(t, "given"))
}

fn params(args: &[CArg]) -> String {
    if args.is_empty() {
        "void".into()
    } else {
        args.iter().map(CArg::to_string).collect::<Vec<_>>().join(", ")
    }
}

impl Display for Foreign {
    /// Its prototype in C, with the values of the parameters that are constants.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ret = ret(&self.ret);
        let space = if ret.ends_with('*') { "" } else { " " };
        write!(f, "{ret}{space}{}({}){}", self.symbol, params(&self.args), gives(&self.ret))
    }
}

// ----- A text for the cache and for hashes, from which the same value can be read. -----

struct Reader<'a>(&'a str);

fn put_str(out: &mut String, s: &str) {
    let _ = write!(out, "{}:{s}", s.len());
}

impl CType {
    fn put(&self, out: &mut String) {
        let maybe = |m: &bool| if *m { '?' } else { '.' };
        match self {
            CType::Int { bytes, signed } => {
                out.push(if *signed { 'i' } else { 'u' });
                out.push(char::from(b'0' + bytes));
            }
            CType::Size => out.push('z'),
            // The size is that of the declaration.
            CType::Long { signed, .. } => out.push(if *signed { 'l' } else { 'm' }),
            CType::Bool => out.push('b'),
            CType::Float => out.push('f'),
            CType::Double => out.push('d'),
            CType::Handle { name, maybe: m } => {
                out.push('h');
                out.push(maybe(m));
                put_str(out, name);
            }
            CType::Text { maybe: m } => {
                out.push('t');
                out.push(maybe(m));
            }
            CType::Address => out.push('a'),
            CType::Data => out.push('v'),
            CType::Struct(s) => {
                out.push('s');
                put_str(out, &s.name);
                for (name, t) in &s.fields {
                    out.push('+');
                    put_str(out, name);
                    t.put(out);
                }
                out.push(';');
            }
        }
    }
}

impl CArg {
    fn put(&self, out: &mut String) {
        let mut with = |c: char, t: &CType| {
            out.push(c);
            t.put(out);
        };
        match self {
            CArg::Value(t) => with('V', t),
            CArg::Borrowed(t) => with('P', t),
            CArg::In(t) => with('I', t),
            CArg::Out(t) => with('O', t),
            CArg::InOut(t) => with('B', t),
            CArg::Text => out.push('T'),
            CArg::Lent => out.push('L'),
            CArg::Buffer => out.push('W'),
            CArg::Rest => out.push('R'),
            CArg::Is(n) => {
                let _ = write!(out, "N{n};");
            }
            CArg::Function(c) => {
                out.push('F');
                put_args(out, &c.args, &c.ret);
            }
        }
    }
}

fn put_args(out: &mut String, args: &[CArg], ret: &Option<CType>) {
    args.iter().for_each(|a| a.put(out));
    out.push('>');
    match ret {
        Some(t) => t.put(out),
        None => out.push('-'),
    }
}

impl Foreign {
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        put_str(&mut out, &self.library);
        put_str(&mut out, &self.symbol);
        put_args(&mut out, &self.args, &self.ret);
        out
    }

    /// The value that [`Foreign::to_text`] wrote; `None` for any other text.
    pub fn from_text(text: &str) -> Option<Foreign> {
        let mut r = Reader(text);
        let (library, symbol) = (r.str()?, r.str()?);
        let (args, ret) = r.args(0)?;
        r.0.is_empty().then_some(Foreign { library, symbol, args, ret })
    }
}

/// How deep structs may be in each other.
pub const MAX_NESTING: u32 = 16;

impl Reader<'_> {
    fn next(&mut self) -> Option<char> {
        let c = self.0.chars().next()?;
        self.0 = &self.0[c.len_utf8()..];
        Some(c)
    }

    fn until(&mut self, end: char) -> Option<&str> {
        let (head, rest) = self.0.split_once(end)?;
        self.0 = rest;
        Some(head)
    }

    fn str(&mut self) -> Option<Rc<str>> {
        let n: usize = self.until(':')?.parse().ok()?;
        let s = self.0.get(..n)?;
        self.0 = &self.0[n..];
        Some(Rc::from(s))
    }

    fn maybe(&mut self) -> Option<bool> {
        match self.next()? {
            '?' => Some(true),
            '.' => Some(false),
            _ => None,
        }
    }

    fn ty(&mut self, depth: u32) -> Option<CType> {
        Some(match self.next()? {
            c @ ('i' | 'u') => {
                let bytes = self.next()?.to_digit(10).filter(|b| matches!(b, 1 | 2 | 4 | 8))? as u8;
                CType::Int { bytes, signed: c == 'i' }
            }
            'z' => CType::Size,
            c @ ('l' | 'm') => CType::Long { bytes: 8, signed: c == 'l' },
            'b' => CType::Bool,
            'f' => CType::Float,
            'd' => CType::Double,
            'h' => {
                let maybe = self.maybe()?;
                CType::Handle { name: self.str()?, maybe }
            }
            't' => CType::Text { maybe: self.maybe()? },
            'a' => CType::Address,
            'v' => CType::Data,
            's' if depth < MAX_NESTING => {
                let name = self.str()?;
                let mut fields = Vec::new();
                loop {
                    match self.next()? {
                        ';' => break CType::Struct(Rc::new(CStruct { name, fields })),
                        '+' => fields.push((self.str()?, self.ty(depth + 1)?)),
                        _ => return None,
                    }
                }
            }
            _ => return None,
        })
    }

    fn args(&mut self, depth: u32) -> Option<(Vec<CArg>, Option<CType>)> {
        let mut args = Vec::new();
        loop {
            args.push(match self.next()? {
                'V' => CArg::Value(self.ty(0)?),
                'P' => CArg::Borrowed(self.ty(0)?),
                'I' => CArg::In(self.ty(0)?),
                'O' => CArg::Out(self.ty(0)?),
                'B' => CArg::InOut(self.ty(0)?),
                'T' => CArg::Text,
                'L' => CArg::Lent,
                'W' => CArg::Buffer,
                'R' => CArg::Rest,
                'N' => CArg::Is(self.until(';')?.parse().ok()?),
                'F' if depth == 0 => {
                    let (args, ret) = self.args(1)?;
                    CArg::Function(Rc::new(CFunction { args, ret }))
                }
                '>' if self.0.starts_with('-') => {
                    self.next();
                    return Some((args, None));
                }
                '>' => return Some((args, Some(self.ty(0)?))),
                _ => return None,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const INT: CType = CType::Int { bytes: 4, signed: true };

    fn structure(name: &str, fields: &[CType]) -> CType {
        let fields = fields.iter().enumerate().map(|(i, t)| (format!("f{i}").into(), t.clone())).collect();
        CType::Struct(Rc::new(CStruct { name: name.into(), fields }))
    }

    #[test]
    fn layouts_are_those_of_c() {
        let small = CType::Int { bytes: 1, signed: false };
        let inner = structure("in", &[small.clone(), INT]);
        let outer = structure("out", &[small.clone(), inner.clone(), CType::Double, small.clone()]);
        assert_eq!((inner.size_align(), outer.size_align()), ((8, 4), (32, 8)));
        let mut all = Vec::new();
        outer.scalars(0, &mut all);
        assert_eq!(all.iter().map(|(o, _)| *o).collect::<Vec<_>>(), [0, 4, 8, 16, 24]);
        assert_eq!(small.range(), Some((0, 255)));
        assert_eq!(INT.range(), Some((-2147483648, 2147483647)));
    }

    /// A `long` has no condition in a declaration, and on Windows 4 bytes: also in a struct, and where that is a parameter or a result.
    #[test]
    fn a_long_has_the_size_of_the_target() {
        let long = |bytes, signed| CType::Long { bytes, signed };
        let made = |n| structure("s", &[CType::Bool, long(n, true), structure("t", &[long(n, false)]), long(n, true), CType::Double]);
        let places = |t: &CType| {
            let mut all = Vec::new();
            t.scalars(0, &mut all);
            (t.size_align(), all.iter().map(|(o, _)| *o).collect::<Vec<_>>())
        };
        assert_eq!(places(&made(8)), ((40, 8), vec![0, 8, 16, 24, 32]));
        assert_eq!(places(&made(4)), ((24, 8), vec![0, 4, 8, 12, 16]));
        assert_eq!([long(8, true).range(), long(8, false).range()], [None; 2]);
        assert_eq!(long(4, true).range(), INT.range());
        assert_eq!(long(4, false).range(), Some((0, 4_294_967_295)));
        let f = |n: u8| {
            let step = CFunction { args: vec![CArg::Value(made(n)), CArg::In(long(n, true))], ret: Some(long(n, false)) };
            let all = [CArg::Value, CArg::In, CArg::Out, CArg::Borrowed, CArg::InOut].map(|c| c(made(n)));
            let args = [&all[..], &[CArg::Function(Rc::new(step)), CArg::Is(1), CArg::Text]].concat();
            Foreign { library: "l".into(), symbol: "f".into(), args, ret: Some(long(n, true)) }
        };
        assert_eq!(f(8).with_long(4), f(4));
        assert_eq!(f(8).with_long(8), f(8));
        assert_eq!([long(8, true).to_string(), long(4, false).to_string()], ["long", "unsigned long"]);
    }

    /// A person compares these with the header of C.
    #[test]
    fn a_prototype_says_who_owns_a_pointer() {
        let handle = |maybe| CType::Handle { name: "p.H".into(), maybe };
        let shown = |args: Vec<CArg>, ret| Foreign { library: "l".into(), symbol: "f".into(), args, ret }.to_string();
        let step = CFunction { args: vec![CArg::Borrowed(CType::Data), CArg::Value(CType::Data), CArg::In(INT)], ret: Some(CType::Data) };
        for (args, ret, says) in [
            (vec![CArg::Value(handle(false))], None, "void f(struct p_H * /* taken */)"),
            (vec![CArg::Borrowed(handle(false)), CArg::Value(INT)], Some(INT), "int32_t f(struct p_H * /* lent */, int32_t)"),
            (
                vec![CArg::Value(handle(true))],
                Some(handle(true)),
                "struct p_H *f(struct p_H * /* taken, may be null */) /* given, may be null */",
            ),
            (vec![CArg::Out(handle(true)), CArg::Out(INT)], None, "void f(struct p_H ** /* given, may be null */, int32_t * /* given */)"),
            (
                vec![CArg::InOut(handle(false)), CArg::InOut(INT)],
                None,
                "void f(struct p_H * /* lent, and changed */, int32_t * /* lent, and changed */)",
            ),
            (
                vec![CArg::Text, CArg::Lent, CArg::Buffer],
                Some(CType::Text { maybe: true }),
                "const char *f(const char * /* lent */, const void * /* lent */, void * /* lent, and changed */) /* copied, may be null */",
            ),
            (vec![CArg::Borrowed(CType::Data), CArg::Value(CType::Address)], None, "void f(void * /* lent */, void * /* untracked */)"),
            (
                vec![CArg::Function(Rc::new(step))],
                None,
                "void f(void * (*)(void * /* lent */, void * /* taken */, const int32_t * /* lent */) /* given */)",
            ),
        ] {
            assert_eq!(shown(args, ret), says);
        }
    }

    #[test]
    fn a_text_is_read_back() {
        let handle = |maybe| CType::Handle { name: "a.Bé:3".into(), maybe };
        let call = CFunction { args: vec![CArg::Value(CType::Data), CArg::Text, CArg::In(INT)], ret: Some(INT) };
        let args = vec![
            CArg::Value(handle(false)),
            CArg::Borrowed(handle(false)),
            CArg::Text,
            CArg::Lent,
            CArg::Buffer,
            CArg::In(structure("s", &[INT, structure("t", &[CType::Float])])),
            CArg::Out(handle(true)),
            CArg::InOut(CType::Size),
            CArg::Is(-7),
            CArg::Function(Rc::new(call)),
            CArg::Rest,
            CArg::Value(CType::Bool),
            CArg::Value(CType::Address),
            CArg::Value(CType::Long { bytes: 8, signed: true }),
            CArg::Out(CType::Long { bytes: 8, signed: false }),
        ];
        for ret in [None, Some(CType::Text { maybe: true })] {
            let f = Foreign { library: "z".into(), symbol: "do \"it\"".into(), args: args.clone(), ret };
            let text = f.to_text();
            assert_eq!(Foreign::from_text(&text).as_ref(), Some(&f));
            for cut in (0..text.len()).filter(|i| text.is_char_boundary(*i)) {
                assert_eq!(Foreign::from_text(&text[..cut]), None, "{}", &text[..cut]);
            }
        }
    }

    #[test]
    fn messages() {
        let m = message("-[NSWindow setTitle:of:]").expect("a message");
        assert_eq!((m.to_class, m.class, m.selector), (false, "NSWindow", "setTitle:of:"));
        assert!(message("+[NSObject new]").is_some_and(|m| m.to_class));
        for bad in ["puts", "-setTitle:", "-[NSWindow]", "-[NSWindow ]", "-[ x]", "-[A b c]", "-[A :]", "+[A b:"] {
            assert_eq!(message(bad), None, "{bad}");
        }
    }
}
