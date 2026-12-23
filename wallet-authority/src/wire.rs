// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical bytes that digests are taken of: fixed-width integers little-endian, lists and strings after their
//! length as a `u64`.

use dsig_field::keccak::digest50_framed;

use crate::Digest;

#[derive(Default)]
pub(crate) struct Wire(Vec<u8>);

impl Wire {
    pub fn u8(&mut self, v: u8) -> &mut Self {
        self.0.push(v);
        self
    }

    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.0.extend(v.to_le_bytes());
        self
    }

    pub fn u128(&mut self, v: u128) -> &mut Self {
        self.0.extend(v.to_le_bytes());
        self
    }

    /// Bytes whose length the reader knows.
    pub fn raw(&mut self, b: &[u8]) -> &mut Self {
        self.0.extend_from_slice(b);
        self
    }

    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u64(b.len() as u64).raw(b)
    }

    pub fn list<T>(&mut self, l: &[T], mut each: impl FnMut(&mut Self, &T)) -> &mut Self {
        self.u64(l.len() as u64);
        l.iter().for_each(|x| each(self, x));
        self
    }

    pub fn option<T>(&mut self, x: Option<&T>, each: impl FnOnce(&mut Self, &T)) -> &mut Self {
        self.u8(x.is_some() as u8);
        if let Some(x) = x {
            each(self, x);
        }
        self
    }

    pub fn digest(&self, label: &[u8]) -> Digest {
        digest50_framed(label, &[&self.0])
    }
}
