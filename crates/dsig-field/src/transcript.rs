//! Fiat-Shamir transcript: a TurboSHAKE256 duplex (12-round `Keccak-p[1600]`, capacity 512).
//!
//! Every absorbed message is framed as `len(label) | label | len(data) | data` (lengths as
//! 8-byte little-endian), so distinct message sequences never collide. A challenge is the
//! TurboSHAKE256 output of the absorbed prefix under [`DOMAIN_TRANSCRIPT`]; the output block is
//! then absorbed back, so every later challenge depends on every earlier one.

use crate::ext5::Ext5;
use crate::field::{Field, FromXof};
use crate::fp::{Fp, P};
use crate::keccak::{DOMAIN_TRANSCRIPT, Digest, Sponge};

#[derive(Clone)]
pub struct Transcript {
    sponge: Sponge,
    buffer: [u8; 136],
    used: usize,
}

impl Transcript {
    /// A transcript bound to a protocol label under the default domain `"dsig-v2/transcript"`.
    pub fn new(protocol: &[u8]) -> Self {
        Self::with_domain(b"dsig-v2/transcript", protocol)
    }

    /// A transcript bound to an explicit domain separator and protocol label.
    pub fn with_domain(domain: &[u8], protocol: &[u8]) -> Self {
        let mut t = Self { sponge: Sponge::new(12), buffer: [0; 136], used: 136 };
        t.absorb(domain, protocol);
        t
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    pub fn absorb_field<F: Field>(&mut self, label: &[u8], values: &[F]) {
        let mut bytes = Vec::with_capacity(8 * values.len());
        for v in values {
            v.append_bytes(&mut bytes);
        }
        self.absorb(label, &bytes);
    }

    pub fn absorb_fp(&mut self, label: &[u8], values: &[Fp]) {
        self.absorb_field(label, values);
    }

    pub fn absorb_ext(&mut self, label: &[u8], values: &[Ext5]) {
        self.absorb_field(label, values);
    }

    pub fn absorb_digest(&mut self, label: &[u8], digest: &Digest) {
        self.absorb(label, digest);
    }

    fn refill(&mut self) {
        let mut block = [0u8; 136];
        self.sponge.clone().finalize_into(DOMAIN_TRANSCRIPT, &mut block);
        self.sponge.absorb(b"squeeze");
        self.sponge.absorb(&block);
        self.buffer = block;
        self.used = 0;
    }

    /// Squeeze the next 64 bits from the duplex stream.
    pub fn next_u64(&mut self) -> u64 {
        if self.used + 8 > self.buffer.len() {
            self.refill();
        }
        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        v
    }

    /// Squeeze a generic challenge implementing [`FromXof`].
    #[inline]
    pub fn challenge<C: FromXof>(&mut self) -> C {
        C::from_transcript(self)
    }

    /// Squeeze `n` generic challenges implementing [`FromXof`].
    pub fn challenges<C: FromXof>(&mut self, n: usize) -> Vec<C> {
        (0..n).map(|_| self.challenge()).collect()
    }

    /// A uniform base-field element (rejection sampling on 61-bit words).
    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    /// A uniform element of the challenge field.
    pub fn challenge_ext(&mut self) -> Ext5 {
        Ext5([(); 5].map(|_| self.challenge_fp()))
    }

    pub fn challenge_exts(&mut self, n: usize) -> Vec<Ext5> {
        self.challenges(n)
    }

    /// A uniform index in `[0, 2^bits)`.
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            return 0;
        }
        (self.next_u64() & ((1u64 << bits) - 1)) as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn challenges_depend_on_everything() {
        let mut a = Transcript::new(b"t");
        let mut b = Transcript::new(b"t");
        a.absorb(b"x", b"12");
        b.absorb(b"x1", b"2");
        assert_ne!(a.challenge_ext(), b.challenge_ext());
        let mut c = Transcript::new(b"t");
        c.absorb(b"x", b"12");
        let first: Ext5 = c.challenge();
        assert_ne!(first, c.challenge());
        let mut d = Transcript::new(b"t");
        d.absorb(b"x", b"12");
        assert_eq!(first, d.challenge_ext());
    }
}
