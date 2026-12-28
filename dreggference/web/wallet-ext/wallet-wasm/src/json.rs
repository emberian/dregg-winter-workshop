// SPDX-License-Identifier: AGPL-3.0-or-later
//! Requests and answers as JSON: bytes in lower-case hex, 64-bit numbers in decimal strings. A value has one spelling.
//!
//! **What is asked, and what is told** ([`Word`]). In what somebody asks the wallet for, a field that is not the type's refuses the value: the user would
//! sign what the wallet did not show. What a node says of the ledger is a `told` type. The node may learn a word that this wallet does not know, so a field
//! that nobody reads is passed over; and one that the wallet reads has to be there, also where it may be `null`. A `told` type inside a request is evidence:
//! the wallet signs what it makes of the fields that it reads, and shows that.
//!
//! [`record!`] and [`choice!`] read and write a type through a parsed [`Value`]. With `serde_json` and a derived parser for each type
//! the module was half as large again.

use std::fmt::{self, Write as _};

pub type Read<T> = Result<T, String>;

/// JSON. No field of the wallet's is [`Value::Odd`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Null,
    Bool(bool),
    Number(u64),
    /// A number with a sign, a fraction or an exponent, or of more than 64 bits, as it was written.
    Odd(String),
    Text(String),
    List(Vec<Value>),
    Record(Vec<(String, Value)>),
}

struct Parser<'a>(&'a [u8]);

impl Parser<'_> {
    /// The next byte that is not space.
    fn peek(&mut self) -> Option<u8> {
        while let [b' ' | b'\n' | b'\r' | b'\t', rest @ ..] = self.0 {
            self.0 = rest;
        }
        self.0.first().copied()
    }

    fn eat(&mut self, s: &[u8]) -> Option<()> {
        self.0 = self.0.strip_prefix(s)?;
        Some(())
    }

    fn unit(&mut self) -> Option<u32> {
        let (h, rest) = self.0.split_first_chunk::<4>()?;
        self.0 = rest;
        h.iter().try_fold(0, |n, c| Some(n << 4 | (*c as char).to_digit(16)?))
    }

    fn text(&mut self) -> Option<String> {
        self.eat(b"\"")?;
        let mut out = Vec::new();
        loop {
            let (c, rest) = self.0.split_first()?;
            self.0 = rest;
            match c {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let (c, rest) = self.0.split_first()?;
                    self.0 = rest;
                    let c = match c {
                        b'"' | b'\\' | b'/' => *c as char,
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let mut n = self.unit()?;
                            if (0xd800..0xdc00).contains(&n) {
                                self.eat(b"\\u")?;
                                let low = self.unit().filter(|l| (0xdc00..0xe000).contains(l))?;
                                n = 0x10000 + ((n - 0xd800) << 10 | (low - 0xdc00));
                            }
                            char::from_u32(n)?
                        }
                        _ => return None,
                    };
                    out.extend(c.encode_utf8(&mut [0; 4]).bytes());
                }
                0..0x20 => return None,
                c => out.push(*c),
            }
        }
    }

    fn digits(&mut self) -> Option<()> {
        let n = self.0.iter().take_while(|c| c.is_ascii_digit()).count();
        self.0 = &self.0[n..];
        (n > 0).then_some(())
    }

    fn number(&mut self) -> Option<Value> {
        let from = self.0;
        let _ = self.eat(b"-");
        self.eat(b"0").or_else(|| self.digits())?;
        if self.eat(b".").is_some() {
            self.digits()?;
        }
        if let [b'e' | b'E', rest @ ..] = self.0 {
            self.0 = rest;
            if let [b'+' | b'-', rest @ ..] = self.0 {
                self.0 = rest;
            }
            self.digits()?;
        }
        let text = std::str::from_utf8(&from[..from.len() - self.0.len()]).ok()?;
        Some(text.parse().map_or_else(|_| Value::Odd(text.into()), Value::Number))
    }

    /// Items with commas between them, up to `end`.
    fn items(&mut self, end: u8, mut item: impl FnMut(&mut Self) -> Option<()>) -> Option<()> {
        self.0 = &self.0[1..];
        if self.peek()? != end {
            loop {
                item(self)?;
                match self.peek()? {
                    b',' => self.0 = &self.0[1..],
                    c if c == end => break,
                    _ => return None,
                }
                self.peek()?;
            }
        }
        self.0 = &self.0[1..];
        Some(())
    }

    fn value(&mut self, depth: usize) -> Option<Value> {
        let deeper = depth.checked_sub(1)?;
        Some(match self.peek()? {
            b'n' => self.eat(b"null").map(|()| Value::Null)?,
            b't' => self.eat(b"true").map(|()| Value::Bool(true))?,
            b'f' => self.eat(b"false").map(|()| Value::Bool(false))?,
            b'"' => Value::Text(self.text()?),
            b'-' | b'0'..=b'9' => self.number()?,
            b'[' => {
                let mut l = Vec::new();
                self.items(b']', |p| p.value(deeper).map(|v| l.push(v)))?;
                Value::List(l)
            }
            b'{' => {
                let mut l: Vec<(String, Value)> = Vec::new();
                self.items(b'}', |p| {
                    let k = p.text()?;
                    p.peek()?;
                    p.eat(b":")?;
                    // A name twice would have two readings.
                    if l.iter().any(|f| f.0 == k) {
                        return None;
                    }
                    l.push((k, p.value(deeper)?));
                    Some(())
                })?;
                Value::Record(l)
            }
            _ => return None,
        })
    }
}

impl Value {
    pub fn parse(b: &[u8]) -> Option<Self> {
        let mut p = Parser(b);
        let v = p.value(32)?;
        p.peek().is_none().then_some(v)
    }

    pub fn as_str(&self) -> Option<&str> {
        if let Value::Text(s) = self { Some(s) } else { None }
    }
}

fn quoted(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result {
    f.write_char('"')?;
    for c in s.chars() {
        match c {
            '"' | '\\' => write!(f, "\\{c}")?,
            '\0'..' ' => write!(f, "\\u{:04x}", c as u32)?,
            c => f.write_char(c)?,
        }
    }
    f.write_char('"')
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let comma = |f: &mut fmt::Formatter<'_>, i| if i == 0 { Ok(()) } else { f.write_char(',') };
        match self {
            Value::Null => f.write_str("null"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Number(n) => write!(f, "{n}"),
            Value::Odd(s) => f.write_str(s),
            Value::Text(s) => quoted(f, s),
            Value::List(l) => {
                f.write_char('[')?;
                l.iter().enumerate().try_for_each(|(i, v)| comma(f, i).and_then(|()| v.fmt(f)))?;
                f.write_char(']')
            }
            Value::Record(l) => {
                f.write_char('{')?;
                for (i, (k, v)) in l.iter().enumerate() {
                    comma(f, i)?;
                    quoted(f, k)?;
                    f.write_char(':')?;
                    v.fmt(f)?;
                }
                f.write_char('}')
            }
        }
    }
}

pub trait Json: Sized {
    fn read(v: &Value) -> Read<Self>;
    fn write(&self) -> Value;
}

pub fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 * b.len());
    for &byte in b {
        s.push(DIGITS[(byte >> 4) as usize] as char);
        s.push(DIGITS[(byte & 15) as usize] as char);
    }
    s
}

fn unhex(v: &Value) -> Read<Vec<u8>> {
    let nibble = |c: u8| (c as char).to_digit(16).filter(|_| !c.is_ascii_uppercase()).map(|d| d as u8);
    let b = v.as_str().map(str::as_bytes).filter(|b| b.len() % 2 == 0);
    b.and_then(|b| b.chunks_exact(2).map(|p| Some(nibble(p[0])? << 4 | nibble(p[1])?)).collect()).ok_or_else(|| "not bytes in lower-case hex".into())
}

/// Bytes of any length.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bytes(pub Vec<u8>);

/// `N` bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hex<const N: usize>(pub [u8; N]);

impl Json for Bytes {
    fn read(v: &Value) -> Read<Self> {
        unhex(v).map(Bytes)
    }

    fn write(&self) -> Value {
        Value::Text(hex(&self.0))
    }
}

impl<const N: usize> Json for Hex<N> {
    fn read(v: &Value) -> Read<Self> {
        <[u8; N]>::try_from(&unhex(v)?[..]).map(Hex).map_err(|_| format!("not {N} bytes"))
    }

    fn write(&self) -> Value {
        Value::Text(hex(&self.0))
    }
}

macro_rules! number {
    ($name:ident, $int:ty) => {
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub struct $name(pub $int);

        impl Json for $name {
            fn read(v: &Value) -> Read<Self> {
                let n = v.as_str().and_then(|s| s.parse::<$int>().ok().filter(|n| n.to_string() == s));
                n.map($name).ok_or_else(|| "not a 64-bit number in a string".into())
            }

            fn write(&self) -> Value {
                Value::Text(self.0.to_string())
            }
        }
    };
}
number!(Num, u64);
number!(Int, i64);

macro_rules! small {
    ($($int:ty),*) => {$(
        impl Json for $int {
            fn read(v: &Value) -> Read<Self> {
                if let Value::Number(n) = v { (*n).try_into().ok() } else { None }.ok_or_else(|| "not a small number".into())
            }

            fn write(&self) -> Value {
                Value::Number(*self as u64)
            }
        }
    )*};
}
small!(u8, u32, usize);

impl Json for bool {
    fn read(v: &Value) -> Read<Self> {
        if let Value::Bool(b) = v { Ok(*b) } else { Err("not a yes or no".into()) }
    }

    fn write(&self) -> Value {
        Value::Bool(*self)
    }
}

impl Json for String {
    fn read(v: &Value) -> Read<Self> {
        v.as_str().map(Into::into).ok_or_else(|| "not a text".into())
    }

    fn write(&self) -> Value {
        Value::Text(self.clone())
    }
}

// Arrays and vectors of the same element type share one writer.
#[inline(never)]
fn list<T: Json>(src: &[T]) -> Value {
    let mut items = Vec::with_capacity(src.len());
    for item in src { items.push(item.write()); }
    Value::List(items)
}

impl<T: Json> Json for Vec<T> {
    fn read(v: &Value) -> Read<Self> {
        let Value::List(l) = v else { return Err("not a list".into()) };
        let mut items = Vec::with_capacity(l.len());
        for value in l {
            items.push(T::read(value)?);
        }
        Ok(items)
    }

    fn write(&self) -> Value {
        list(self)
    }
}

impl<T: Json, const N: usize> Json for [T; N] {
    fn read(v: &Value) -> Read<Self> {
        Vec::read(v)?.try_into().map_err(|_| format!("not a list of {N}"))
    }

    fn write(&self) -> Value {
        list(self)
    }
}

impl<A: Json, B: Json> Json for (A, B) {
    fn read(v: &Value) -> Read<Self> {
        if let Value::List(l) = v { if let [a, b] = &l[..] { return Ok((A::read(a)?, B::read(b)?)) } }
        Err("not a pair".into())
    }

    fn write(&self) -> Value {
        Value::List(vec![self.0.write(), self.1.write()])
    }
}

/// `null`, or no such field.
impl<T: Json> Json for Option<T> {
    fn read(v: &Value) -> Read<Self> {
        if matches!(v, Value::Null) { Ok(None) } else { T::read(v).map(Some) }
    }

    fn write(&self) -> Value {
        self.as_ref().map_or(Value::Null, T::write)
    }
}

impl<T: Json> Json for Box<T> {
    fn read(v: &Value) -> Read<Self> {
        T::read(v).map(Box::new)
    }

    fn write(&self) -> Value {
        (**self).write()
    }
}

/// `leaf_index` and `LeafIndex` as `leafIndex`, `r#move` as `move`.
pub fn camel(name: &str) -> String {
    let mut up = false;
    let mut out = String::new();
    for c in name.trim_start_matches("r#").chars() {
        match c {
            '_' => up = true,
            _ if out.is_empty() => out.push(c.to_ascii_lowercase()),
            _ => out.push(if std::mem::take(&mut up) { c.to_ascii_uppercase() } else { c }),
        }
    }
    out
}

/// Whose word a value is.
#[derive(Clone, Copy)]
pub enum Word<'a> {
    /// Of whoever asks the wallet for something.
    Asked,
    /// Of a node. It leaves out none of the fields that are read but these, where it has nothing to say of them.
    Told(&'a [&'a str]),
}

/// The fields of `v`, of which `names` are read.
pub fn fields<'a>(v: &'a Value, names: &[&str], word: Word<'_>) -> Read<&'a [(String, Value)]> {
    let Value::Record(o) = v else { return Err("not a record".into()) };
    match word {
        Word::Asked => o.iter().find(|(k, _)| !names.iter().any(|n| camel(n) == *k)).map(|(k, _)| format!("a field nobody reads: {k}")),
        Word::Told(lacks) => names.iter().filter(|n| !lacks.contains(n)).map(|n| camel(n)).find(|n| !o.iter().any(|(k, _)| k == n)).map(|n| format!("the node does not say {n}")),
    }
    .map_or(Ok(o), Err)
}

// Keep lookup and error formatting shared across every field type in the wallet.
#[inline(never)]
fn lookup<'a>(o: &'a [(String, Value)], name: &str) -> &'a Value {
    let name = camel(name);
    o.iter().find(|f| f.0 == name).map_or(&Value::Null, |f| &f.1)
}

#[cold]
pub fn context(name: &str, error: String) -> String {
    format!("{name}: {error}")
}

#[inline(never)]
pub fn field<T: Json>(o: &[(String, Value)], name: &str) -> Read<T> {
    T::read(lookup(o, name)).map_err(|e| context(&camel(name), e))
}

// Share the conversion, comparison and drop code across wallet requests.
// A separate expansion for each variant costs several KB in the Wasm module.
#[inline(never)]
pub fn matches_variant(input: &str, name: &str) -> bool {
    input == camel(name)
}

#[inline(never)]
pub fn append<T: Json>(fields: &mut Vec<(String, Value)>, name: &str, value: &T) {
    fields.push((camel(name), value.write()))
}

/// A choice's name, and what comes with it.
pub fn chosen<'a>(v: &'a Value, names: &[&str], word: Word<'_>) -> Read<(&'a str, &'a Value)> {
    let one = match (v, word) {
        (Value::Text(s), _) => return Ok((s, &Value::Null)),
        (Value::Record(o), Word::Asked) if o.len() == 1 => o.first(),
        (Value::Record(o), Word::Told(_)) => {
            let mut known = o.iter().filter(|(k, _)| names.iter().any(|n| camel(n) == *k));
            known.next().filter(|_| known.next().is_none())
        }
        _ => None,
    };
    one.map(|(k, x)| (&k[..], x)).ok_or_else(|| "not one choice".into())
}

/// A struct, read and written field by field. `told struct` is what a node says, and `told(stakes) struct` what may come without `stakes`.
#[macro_export]
macro_rules! record {
    ($(#[$m:meta])* $vis:vis struct $($rest:tt)*) => { $crate::record!(@ ($crate::json::Word::Asked) $(#[$m])* $vis struct $($rest)*); };
    ($(#[$m:meta])* $vis:vis told $(($($lacks:ident),*))? struct $($rest:tt)*) => {
        $crate::record!(@ ($crate::json::Word::Told(&[$($(stringify!($lacks)),*)?])) $(#[$m])* $vis struct $($rest)*);
    };
    (@ ($word:expr) $(#[$m:meta])* $vis:vis struct $name:ident { $($(#[$fm:meta])* $fv:vis $f:ident: $t:ty),* $(,)? }) => {
        $(#[$m])* $vis struct $name { $($(#[$fm])* $fv $f: $t),* }

        impl $crate::json::Json for $name {
            fn read(v: &$crate::json::Value) -> $crate::json::Read<Self> {
                let o = $crate::json::fields(v, &[$(stringify!($f)),*], $word)?;
                Ok(Self { $($f: $crate::json::field(o, stringify!($f))?),* })
            }

            fn write(&self) -> $crate::json::Value {
                let names: &[&str] = &[$(stringify!($f)),*];
                let mut fields = Vec::with_capacity(names.len());
                $($crate::json::append(&mut fields, stringify!($f), &self.$f);)*
                $crate::json::Value::Record(fields)
            }
        }
    };
}

/// An enum that is only read: `"name"`, `{"name": value}` or `{"name": {fields}}`. `told enum` is what a node says.
#[macro_export]
macro_rules! choice {
    (@make ($word:expr) $v:ident $x:ident) => { if matches!($x, $crate::json::Value::Null) { Ok(Self::$v) } else { Err("nothing comes with it".to_string()) } };
    (@make ($word:expr) $v:ident $x:ident ($i:ty)) => { <$i as $crate::json::Json>::read($x).map(Self::$v) };
    (@make ($word:expr) $v:ident $x:ident { $($f:ident: $t:ty),* }) => {
        (|| {
            let o = $crate::json::fields($x, &[$(stringify!($f)),*], $word)?;
            Ok(Self::$v { $($f: $crate::json::field(o, stringify!($f))?),* })
        })()
    };
    ($(#[$m:meta])* $vis:vis enum $($rest:tt)*) => { $crate::choice!(@ ($crate::json::Word::Asked) $(#[$m])* $vis enum $($rest)*); };
    ($(#[$m:meta])* $vis:vis told enum $($rest:tt)*) => { $crate::choice!(@ ($crate::json::Word::Told(&[])) $(#[$m])* $vis enum $($rest)*); };
    (@ ($word:expr) $(#[$m:meta])* $vis:vis enum $name:ident { $($(#[$vm:meta])* $v:ident $({ $($f:ident: $t:ty),* $(,)? })? $(($i:ty))?),* $(,)? }) => {
        $(#[$m])* $vis enum $name { $($(#[$vm])* $v $({ $($f: $t),* })? $(($i))?),* }

        impl $name {
            pub fn read(v: &$crate::json::Value) -> $crate::json::Read<Self> {
                let (name, x) = $crate::json::chosen(v, &[$(stringify!($v)),*], $word)?;
                $(if $crate::json::matches_variant(name, stringify!($v)) {
                    return $crate::choice!(@make ($word) $v x $({ $($f: $t),* })? $(($i))?).map_err(|e: String| $crate::json::context(name, e));
                })*
                Err(format!("no such choice: {name}"))
            }
        }

        impl $crate::json::Json for $name {
            fn read(v: &$crate::json::Value) -> $crate::json::Read<Self> {
                Self::read(v)
            }

            fn write(&self) -> $crate::json::Value {
                unreachable!("requests are only read")
            }
        }
    };
}
