// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Length-prefixed frames over `UnixStream` with byte accounting.

use std::io::{self, Read, Write};
use std::os::unix::net::UnixStream;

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
        self.s.write_all(&(payload.len() as u32).to_le_bytes())?;
        self.s.write_all(payload)?;
        self.sent += 4 + payload.len() as u64;
        Ok(())
    }

    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        let mut l = [0u8; 4];
        self.s.read_exact(&mut l)?;
        let n = u32::from_le_bytes(l) as usize;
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
    pub fn u8(&mut self) -> u8 {
        self.off += 1;
        self.b[self.off - 1]
    }
    pub fn u64(&mut self) -> u64 {
        let v = u64::from_le_bytes(self.b[self.off..self.off + 8].try_into().unwrap());
        self.off += 8;
        v
    }
    pub fn bytes(&mut self) -> &'a [u8] {
        let n = self.u64() as usize;
        let s = &self.b[self.off..self.off + n];
        self.off += n;
        s
    }
    pub fn fps(&mut self) -> Vec<u64> {
        self.bytes().chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
    }
}
