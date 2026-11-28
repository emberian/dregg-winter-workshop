//! Unified witness + quadratic-row synthesis (`Sink`) shared by `Tape` construction,
//! 1-party `Clear` witness filling, and 3-party `Physical` MPC witness filling.

use crate::Digest;
use crate::circuit::{Bits, Circuit, Clear, Shares};
use crate::committee::Physical;
use crate::poseidon2;
use crate::proof::{Lin, Tape};
use dsig_field::Fp;

/// Paired `(Lin, Word)` handle so algebraic linear forms and concrete/MPC words stay in lockstep.
#[derive(Clone)]
pub(crate) struct Val<W: Copy> {
    pub lin: Lin,
    pub word: W,
}

pub(crate) trait Sink {
    type W: Bits;
    fn circuit(&mut self) -> &mut impl Circuit<W = Self::W>;
    fn push_base_u64(&mut self, w: Self::W) -> Lin;
    fn push_bit_raw(&mut self, b: Self::W) -> Lin;
    fn mul_lin(&mut self, a: &Lin, b: &Lin) -> Lin;
    fn eq_zero(&mut self, a: Lin, b: Lin);
    fn lin_eq(&mut self, a: &Lin, b: &Lin);
    fn seal_body(&mut self, header: [u64; 4], body_len: usize, elems: &[Lin], expected: &Digest);

    fn public(&self, x: u64) -> Val<Self::W> {
        Val { lin: Lin::u64(x), word: Self::W::public(x) }
    }

    fn zero(&self) -> Val<Self::W> {
        self.public(0)
    }

    fn add_exact(&mut self, a: &Val<Self::W>, b: &Val<Self::W>) -> Val<Self::W> {
        let word = self.circuit().add(a.word, b.word);
        Val { lin: a.lin.add(&b.lin), word }
    }

    fn sub_exact(&mut self, a: &Val<Self::W>, b: &Val<Self::W>) -> Val<Self::W> {
        let word = self.circuit().sub(a.word, b.word);
        Val { lin: a.lin.sub(&b.lin), word }
    }

    fn not_bit(&self, b: &Val<Self::W>) -> Val<Self::W> {
        Val { lin: Lin::u64(1).sub(&b.lin), word: b.word.xor(Self::W::public(1)) }
    }

    fn and_bit(&mut self, a: &Val<Self::W>, b: &Val<Self::W>) -> Val<Self::W> {
        let word = self.circuit().and(a.word, b.word).mask(1);
        let lin = self.mul_lin(&a.lin, &b.lin);
        Val { lin, word }
    }

    fn or_bit(&mut self, a: &Val<Self::W>, b: &Val<Self::W>) -> Val<Self::W> {
        let ab = self.and_bit(a, b);
        let word = a.word.xor(b.word).xor(ab.word).mask(1);
        Val { lin: a.lin.add(&b.lin).sub(&ab.lin), word }
    }

    fn select_val(&mut self, bit: &Val<Self::W>, yes: &Val<Self::W>, no: &Val<Self::W>) -> Val<Self::W> {
        let word = self.circuit().select(bit.word, yes.word, no.word);
        let diff = yes.lin.sub(&no.lin);
        let prod = self.mul_lin(&bit.lin, &diff);
        Val { lin: no.lin.add(&prod), word }
    }

    /// Extract `count` boolean bits starting at `lo` from `w`, returning `(bits, reconstructed_val)`.
    fn unpack_bits(&mut self, w: Self::W, lo: u32, count: usize) -> (Vec<Val<Self::W>>, Val<Self::W>) {
        let mut bits = Vec::with_capacity(count);
        let mut acc = Lin::zero();
        for j in 0..count {
            let bw = w.shr(lo + j as u32).mask(1);
            let blin = self.push_bit_raw(bw);
            acc.add_assign(&blin.scale(Fp::new(1u64 << j)));
            bits.push(Val { lin: blin, word: bw });
        }
        let mask = if count == 64 { u64::MAX } else { (1u64 << count) - 1 };
        (bits, Val { lin: acc, word: w.shr(lo).mask(mask) })
    }

    /// Allocate an unconstrained `(lo32, hi32)` pair for a 64-bit commitment salt word.
    fn salt_u32_pair(&mut self, w: Self::W) -> [Lin; 2] {
        [self.push_base_u64(w.mask(0xFFFF_FFFF)), self.push_base_u64(w.shr(32))]
    }

    /// Boolean indicator `z = (val == 0)` given its already-verified boolean bits (`1 <= bits.len() <= 64`).
    fn is_zero_from_bits(&mut self, bits: &[Val<Self::W>], val_word: Self::W) -> Val<Self::W> {
        let z_w = self.circuit().eq(val_word, Self::W::default()).mask(1);
        let z_lin = self.push_bit_raw(z_w);
        let mut s_lin = Lin::zero();
        let mut s_w = Self::W::default();
        for b in bits {
            s_lin.add_assign(&b.lin);
            s_w = self.circuit().add(s_w, b.word);
        }
        let sixty_four_z = self.circuit().select(z_w, Self::W::public(64), Self::W::default());
        let sum_z_s = self.circuit().add(sixty_four_z, s_w);
        let u_w = self.circuit().sub(sum_z_s, Self::W::public(1));
        let (_, u_rec) = self.unpack_bits(u_w, 0, 6);
        let lhs = z_lin.scale(Fp::new(64)).add(&s_lin).sub(&Lin::u64(1));
        self.lin_eq(&lhs, &u_rec.lin);
        Val { lin: z_lin, word: z_w }
    }

    /// Strict unsigned comparison `a < b` for `a, b in [0, 2^bits)` (`bits <= 54`).
    fn lt_bounded(&mut self, a: &Val<Self::W>, b: &Val<Self::W>, bits: usize) -> Val<Self::W> {
        let lt_w = self.circuit().lt(a.word, b.word).mask(1);
        let diff_ba = self.circuit().sub(b.word, a.word);
        let ba1 = self.circuit().sub(diff_ba, Self::W::public(1));
        let ab = self.circuit().sub(a.word, b.word);
        let rem_w = self.circuit().select(lt_w, ba1, ab);
        let lt_lin = self.push_bit_raw(lt_w);
        let (_, rem_rec) = self.unpack_bits(rem_w, 0, bits);
        let two_lt_m1 = lt_lin.scale(Fp::TWO).sub(&Lin::u64(1));
        let b_minus_a = b.lin.sub(&a.lin);
        let prod = self.mul_lin(&two_lt_m1, &b_minus_a);
        self.lin_eq(&prod.sub(&lt_lin), &rem_rec.lin);
        Val { lin: lt_lin, word: lt_w }
    }
}

pub(crate) struct TapeSink<'a> {
    pub tape: &'a mut Tape,
    dummy: Clear,
}

impl<'a> TapeSink<'a> {
    pub fn new(tape: &'a mut Tape) -> Self {
        Self { tape, dummy: Clear }
    }
}

impl Sink for TapeSink<'_> {
    type W = u64;
    fn circuit(&mut self) -> &mut impl Circuit<W = u64> { &mut self.dummy }
    fn push_base_u64(&mut self, _: u64) -> Lin { Lin::wire(self.tape.alloc_base()) }
    fn push_bit_raw(&mut self, _: u64) -> Lin { self.tape.alloc_bit() }
    fn mul_lin(&mut self, a: &Lin, b: &Lin) -> Lin { self.tape.mul(a, b) }
    fn eq_zero(&mut self, a: Lin, b: Lin) { self.tape.push_eq_zero(a, b); }
    fn lin_eq(&mut self, a: &Lin, b: &Lin) { self.tape.push_lin_eq(a, b); }
    fn seal_body(&mut self, hdr: [u64; 4], len: usize, elems: &[Lin], exp: &Digest) {
        self.tape.enforce_seal(hdr, len, elems, exp);
    }
}

pub(crate) struct ClearSink {
    pub base: Vec<Fp>,
    clear: Clear,
}

impl ClearSink {
    pub fn new() -> Self { Self { base: Vec::new(), clear: Clear } }
}

impl Sink for ClearSink {
    type W = u64;
    fn circuit(&mut self) -> &mut impl Circuit<W = u64> { &mut self.clear }
    fn push_base_u64(&mut self, w: u64) -> Lin { self.base.push(Fp::new(w)); Lin::zero() }
    fn push_bit_raw(&mut self, b: u64) -> Lin { self.base.push(Fp::new(b & 1)); Lin::zero() }
    fn mul_lin(&mut self, _: &Lin, _: &Lin) -> Lin { Lin::zero() }
    fn eq_zero(&mut self, _: Lin, _: Lin) {}
    fn lin_eq(&mut self, _: &Lin, _: &Lin) {}
    fn seal_body(&mut self, _: [u64; 4], _: usize, _: &[Lin], _: &Digest) {}
}

pub(crate) struct MpcSink<'a, P> {
    pub phys: &'a mut P,
    pub base_u64: Vec<Shares<u64>>,
}

impl<'a, P: Physical> MpcSink<'a, P> {
    pub fn new(phys: &'a mut P) -> Self { Self { phys, base_u64: Vec::new() } }
    pub fn finish_fp(self) -> Vec<Shares<Fp>> {
        poseidon2::to_fp_vec(self.phys, &self.base_u64)
    }
}

impl<P: Physical> Sink for MpcSink<'_, P> {
    type W = Shares<u64>;
    fn circuit(&mut self) -> &mut impl Circuit<W = Shares<u64>> { self.phys }
    fn push_base_u64(&mut self, w: Shares<u64>) -> Lin { self.base_u64.push(w); Lin::zero() }
    fn push_bit_raw(&mut self, b: Shares<u64>) -> Lin { self.base_u64.push(b.mask(1)); Lin::zero() }
    fn mul_lin(&mut self, _: &Lin, _: &Lin) -> Lin { Lin::zero() }
    fn eq_zero(&mut self, _: Lin, _: Lin) {}
    fn lin_eq(&mut self, _: &Lin, _: &Lin) {}
    fn seal_body(&mut self, _: [u64; 4], _: usize, _: &[Lin], _: &Digest) {}
}
