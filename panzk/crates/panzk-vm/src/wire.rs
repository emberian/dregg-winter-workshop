//! Bounded, deterministic little-endian primitives for settlement wire codecs.

use core::fmt;

/// Largest canonical settlement object accepted from untrusted bytes.
pub const MAX_WIRE_BYTES: usize = 16 << 20;

/// A malformed, non-canonical, or over-limit settlement wire object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireError {
    Truncated,
    TrailingBytes,
    Invalid(&'static str),
    Limit(&'static str),
    Nested(String),
}

impl WireError {
    pub fn nested(error: impl fmt::Debug) -> Self {
        Self::Nested(format!("{error:?}"))
    }
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated => f.write_str("truncated wire object"),
            Self::TrailingBytes => f.write_str("trailing wire bytes"),
            Self::Invalid(what) => write!(f, "invalid wire object: {what}"),
            Self::Limit(what) => write!(f, "wire limit exceeded: {what}"),
            Self::Nested(what) => write!(f, "nested wire object: {what}"),
        }
    }
}

impl std::error::Error for WireError {}

#[derive(Clone, Debug, Default)]
pub struct WireWriter {
    pub bytes: Vec<u8>,
}

impl WireWriter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn raw(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub fn flag(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    pub fn u16(&mut self, value: u16) {
        self.raw(&value.to_le_bytes());
    }

    pub fn u32(&mut self, value: u32) {
        self.raw(&value.to_le_bytes());
    }

    pub fn u64(&mut self, value: u64) {
        self.raw(&value.to_le_bytes());
    }

    pub fn i64(&mut self, value: i64) {
        self.raw(&value.to_le_bytes());
    }

    pub fn u128(&mut self, value: u128) {
        self.raw(&value.to_le_bytes());
    }

    pub fn usize(&mut self, value: usize) {
        self.u64(u64::try_from(value).expect("wire index does not fit u64"));
    }

    pub fn blob(&mut self, bytes: &[u8]) {
        self.u32(u32::try_from(bytes.len()).expect("wire blob does not fit u32"));
        self.raw(bytes);
    }

    pub fn words(&mut self, words: &[u64]) {
        for &word in words {
            self.u64(word);
        }
    }

    /// An Authmesh object: its bushel word, then its 50-byte name.
    #[cfg(feature = "full")]
    pub fn target(&mut self, target: &dregg_authmesh::Target) {
        self.raw(&target.bytes());
    }

    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

#[derive(Clone, Debug)]
pub struct WireReader<'a> {
    remaining: &'a [u8],
}

impl<'a> WireReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Result<Self, WireError> {
        if bytes.len() > MAX_WIRE_BYTES {
            return Err(WireError::Limit("object bytes"));
        }
        Ok(Self { remaining: bytes })
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let (head, tail) = self.remaining.split_at_checked(n).ok_or(WireError::Truncated)?;
        self.remaining = tail;
        Ok(head)
    }

    pub fn arr<const N: usize>(&mut self) -> Result<[u8; N], WireError> {
        Ok(self.take(N)?.try_into().expect("slice has array length"))
    }

    /// The bytes of [`WireWriter::target`].
    #[cfg(feature = "full")]
    pub fn target(&mut self) -> Result<dregg_authmesh::Target, WireError> {
        let bushel = self.u64()?;
        Ok(dregg_authmesh::Target::new(bushel, dregg_authmesh::ObjectName(self.arr()?)))
    }

    pub fn u8(&mut self) -> Result<u8, WireError> {
        Ok(self.take(1)?[0])
    }

    pub fn flag(&mut self) -> Result<bool, WireError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(WireError::Invalid("boolean tag")),
        }
    }

    pub fn u16(&mut self) -> Result<u16, WireError> {
        Ok(u16::from_le_bytes(self.arr()?))
    }

    pub fn u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.arr()?))
    }

    pub fn u64(&mut self) -> Result<u64, WireError> {
        Ok(u64::from_le_bytes(self.arr()?))
    }

    pub fn i64(&mut self) -> Result<i64, WireError> {
        Ok(i64::from_le_bytes(self.arr()?))
    }

    pub fn u128(&mut self) -> Result<u128, WireError> {
        Ok(u128::from_le_bytes(self.arr()?))
    }

    pub fn usize(&mut self) -> Result<usize, WireError> {
        usize::try_from(self.u64()?).map_err(|_| WireError::Limit("index does not fit usize"))
    }

    /// Read a count, enforcing both its semantic cap and a lower bound on its encoded footprint.
    pub fn count(&mut self, min_item_bytes: usize, cap: usize) -> Result<usize, WireError> {
        let n = self.u32()? as usize;
        if n > cap {
            return Err(WireError::Limit("collection items"));
        }
        if n.checked_mul(min_item_bytes).is_none_or(|need| need > self.remaining.len()) {
            return Err(WireError::Truncated);
        }
        Ok(n)
    }

    pub fn blob(&mut self, cap: usize) -> Result<&'a [u8], WireError> {
        let n = self.u32()? as usize;
        if n > cap {
            return Err(WireError::Limit("blob bytes"));
        }
        self.take(n)
    }

    pub fn words(&mut self, n: usize) -> Result<Vec<u64>, WireError> {
        if n.checked_mul(8).is_none_or(|need| need > self.remaining.len()) {
            return Err(WireError::Truncated);
        }
        (0..n).map(|_| self.u64()).collect()
    }

    pub fn end(&self) -> Result<(), WireError> {
        if self.remaining.is_empty() {
            Ok(())
        } else {
            Err(WireError::TrailingBytes)
        }
    }
}
