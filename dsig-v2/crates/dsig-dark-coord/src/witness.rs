//! Base-witness filling for the pinned Lean circuits (`tape_loader::PinnedWitness`).
//!
//! The circuits' rows come only from the pinned bytes; this module computes the values of their
//! base wires, as words of a [`Circuit`] (cleartext or 3-party shares), in the order the Lean
//! gadgets of `Dsig.DarkCoord.R1csGadgets` allocate them. Derived wires are computed by
//! `Tape::complete_clear` / `Tape::complete_mpc` from the loaded multiplication steps.

use crate::circuit::{Bits, Circuit};

pub(crate) struct Fill<'a, C: Circuit> {
    pub c: &'a mut C,
    pub out: Vec<C::W>,
}

impl<'a, C: Circuit> Fill<'a, C> {
    pub fn new(c: &'a mut C) -> Self {
        Self { c, out: Vec::new() }
    }

    /// One base wire.
    pub fn push(&mut self, w: C::W) {
        self.out.push(w);
    }

    /// `unpackBits count`: bits `lo .. lo + count` of `w`, least significant first; returns the
    /// recomposed value.
    pub fn bits(&mut self, w: C::W, lo: u32, count: u32) -> C::W {
        self.out.extend((0..count).map(|j| w.shr(lo + j).mask(1)));
        w.shr(lo).mask(if count == 64 { u64::MAX } else { (1 << count) - 1 })
    }

    /// `ltBounded a b n`: the indicator `a < b`, then the `n` bits of `b - a - 1` or `a - b`.
    pub fn lt(&mut self, a: C::W, b: C::W, n: u32) -> C::W {
        let lt = self.c.lt(a, b).mask(1);
        let diff = self.c.sub(b, a);
        let ba1 = self.c.sub(diff, C::W::public(1));
        let ab = self.c.sub(a, b);
        let rem = self.c.select(lt, ba1, ab);
        self.push(lt);
        self.bits(rem, 0, n);
        lt
    }

    /// `andBit` (a derived wire: no base value).
    pub fn and(&mut self, a: C::W, b: C::W) -> C::W {
        self.c.and(a, b).mask(1)
    }

    /// `orBit` (derived).
    pub fn or(&mut self, a: C::W, b: C::W) -> C::W {
        let ab = self.and(a, b);
        a.xor(b).xor(ab).mask(1)
    }

    /// `notBit` (affine).
    pub fn not(&self, a: C::W) -> C::W {
        a.xor(C::W::public(1)).mask(1)
    }

    /// `selectVal` (derived).
    pub fn select(&mut self, bit: C::W, yes: C::W, no: C::W) -> C::W {
        self.c.select(bit, yes, no)
    }

    pub fn add(&mut self, a: C::W, b: C::W) -> C::W {
        self.c.add(a, b)
    }

    /// The two `u32` limbs of a word as two base wires.
    pub fn limbs(&mut self, w: C::W) {
        self.out.extend([w.mask(0xFFFF_FFFF), w.shr(32)]);
    }

    /// Unpack each `u64` seal body word into 64 boolean base wires (`lo` 32 bits, then `hi` 32 bits),
    /// matching `Dsig.DarkCoord.R1csBuilder.unpackU32List` inside `sealFromR`.
    pub fn seal_words(&mut self, words: &[C::W]) {
        for &w in words {
            self.bits(w, 0, 32);
            self.bits(w, 32, 32);
        }
    }
}
