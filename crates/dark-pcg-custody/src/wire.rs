// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Length-prefixed frames over `UnixStream` with byte accounting.

use std::io::{self, Read, Write};
use std::os::unix::net::UnixStream;

pub const MAX_FRAME: usize = 64 << 20;

fn invalid() -> io::Error { io::Error::new(io::ErrorKind::InvalidData, "invalid frame length or encoding") }

pub struct Link {
    pub s: UnixStream,
    pub sent: u64,
    pub recv: u64,
}

impl Link {
    pub fn new(s: UnixStream) -> Self {
        Self { s, sent: 0, recv: 0 }
    }

    pub fn send(&mut self, payload: &[u8]) -> io::Result<()> {
        if payload.len() > MAX_FRAME { return Err(invalid()); }
        self.s.write_all(&(payload.len() as u32).to_le_bytes())?;
        self.s.write_all(payload)?;
        self.sent += 4 + payload.len() as u64;
        Ok(())
    }

    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        let mut l = [0u8; 4];
        self.s.read_exact(&mut l)?;
        let n = u32::from_le_bytes(l) as usize;
        if n > MAX_FRAME { return Err(invalid()); }
        let mut buf = vec![0u8; n];
        self.s.read_exact(&mut buf)?;
        self.recv += 4 + n as u64;
        Ok(buf)
    }
}

/// Minimal byte writer / reader for protocol messages.
#[derive(Default)]
pub struct W(pub Vec<u8>);

impl W {
    pub fn u8(mut self, v: u8) -> Self {
        self.0.push(v);
        self
    }
    pub fn u64(mut self, v: u64) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    pub fn bytes(mut self, b: &[u8]) -> Self {
        self.0.extend_from_slice(&(b.len() as u64).to_le_bytes());
        self.0.extend_from_slice(b);
        self
    }
    pub fn fps(self, v: &[u64]) -> Self {
        let b: Vec<u8> = v.iter().flat_map(|x| x.to_le_bytes()).collect();
        self.bytes(&b)
    }
}

pub struct R<'a> {
    b: &'a [u8],
    off: usize,
}

impl<'a> R<'a> {
    pub fn new(b: &'a [u8]) -> Self {
        Self { b, off: 0 }
    }
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self.off.checked_add(n).ok_or_else(invalid)?;
        let bytes = self.b.get(self.off..end).ok_or_else(invalid)?;
        self.off = end;
        Ok(bytes)
    }
    pub fn u8(&mut self) -> io::Result<u8> { Ok(self.take(1)?[0]) }
    pub fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let n = usize::try_from(self.u64()?).map_err(|_| invalid())?;
        if n > MAX_FRAME { return Err(invalid()); }
        self.take(n)
    }
    pub fn fps(&mut self) -> io::Result<Vec<u64>> {
        let bytes = self.bytes()?;
        if bytes.len() % 8 != 0 { return Err(invalid()); }
        let words: Vec<_> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        if words.iter().any(|&v| v >= crate::field::P61) { return Err(invalid()); }
        Ok(words)
    }
}

#[cfg(test)]
#[test]
fn rejects_invalid_lengths_before_allocating() {
    let (mut tx, rx) = UnixStream::pair().unwrap();
    tx.write_all(&u32::MAX.to_le_bytes()).unwrap();
    assert!(Link::new(rx).recv().is_err());
    assert!(R::new(&u64::MAX.to_le_bytes()).bytes().is_err());
    assert!(R::new(&[]).u8().is_err());
}
