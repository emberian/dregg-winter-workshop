//! The encodings of `PanZk.ToolCall.Record`: little-endian eight-byte words (`le8`) and
//! length-prefixed runs (`framed`).

/// Why bytes did not read as a capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireError {
    Truncated,
    /// A tag byte names no case.
    BadTag(&'static str),
    /// A count or length does not fit memory.
    TooLong,
    /// Bytes follow the encoding.
    Trailing,
    /// The bytes are not the encoding of what they decode to.
    NotCanonical,
}

pub(crate) fn le8(out: &mut Vec<u8>, n: u64) {
    out.extend_from_slice(&n.to_le_bytes());
}

pub(crate) fn framed(out: &mut Vec<u8>, s: &[u8]) {
    le8(out, s.len() as u64);
    out.extend_from_slice(s);
}

pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        if self.0.len() < n {
            return Err(WireError::Truncated);
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    pub fn byte(&mut self) -> Result<u8, WireError> {
        Ok(self.take(1)?[0])
    }

    pub fn u64(&mut self) -> Result<u64, WireError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("took 8")))
    }

    /// A count of items each at least one byte long: no more than the bytes left.
    pub fn count(&mut self) -> Result<usize, WireError> {
        let n = self.u64()?;
        if n > self.0.len() as u64 {
            return Err(WireError::TooLong);
        }
        Ok(n as usize)
    }

    pub fn framed(&mut self) -> Result<Vec<u8>, WireError> {
        let n = self.u64()?;
        if n > self.0.len() as u64 {
            return Err(WireError::Truncated);
        }
        Ok(self.take(n as usize)?.to_vec())
    }

    pub fn finish(&self) -> Result<(), WireError> {
        if self.0.is_empty() { Ok(()) } else { Err(WireError::Trailing) }
    }
}
