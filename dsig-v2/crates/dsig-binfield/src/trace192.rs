//! Trace packing over `GF(2^192)` and `GF(2^320)` (Frigo and shelat, "Sumcheck bit packing", ePrint 2026/2770):
//! the trace of [`BinExt192`], the trace-dual of its bit basis, the bit plucker and the linear
//! mask of §3, and the blinded batch of trace-zero claims of Figure 2.
//!
//! The Lean development is `Dsig.Crypto.Hilbert90TracePacking` (the theory, with the soundness of
//! the batch, `frigo_shelat_batched_hilbert90_one_square`) and
//! `Dsig.Crypto.Hilbert90TracePackingK192` (this field: `Trace192.tr`, `Trace192.dual`,
//! `Trace192.tr_mul_dual`, `Trace192.hilbert90`). The constants here are the ones of that module
//! (`Trace64.dual64`), and the unit tests assert its kernel-checked known answers
//! (`Trace192.kat_*`) on the same inputs.
//!
//! The trace goes down the tower: `a + b Z + c Z^2` has relative trace `a` over `GF(2^64)`, and
//! the trace of `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` is the parity of bits 61 and
//! 63. The basis is the bit basis ([`BinExt192::basis`], bit `64 d + b` the coefficient of
//! `X^b Z^d`), so packing bits is writing them into the words, and the dual of `X^b Z^d` is
//! `DUAL64[b]` at `Z^0`, `Z^2`, `Z^1` for `d = 0, 1, 2`.

use crate::ext::{BinExt, BinExt192, ChallengeField};
use crate::gf64::GF2_64;

/// The monomials `X^61` and `X^63` of `GF(2^64)` have trace one, the other 62 trace zero.
pub const TRACE_MASK: u64 = 0xa000_0000_0000_0000;

/// The trace-dual of the monomial basis of `GF(2^64)`: `Tr(X^j * DUAL64[i]) = [i == j]`
/// (Lean `Trace64.dual64`, `Trace64.dualOK_eq`).
pub const DUAL64: [u64; 64] = [
    0x2aaaaaaaaaaaaaa9, 0xbffffffffffffff0, 0x5ffffffffffffff8, 0x0555555555555555,
    0xa80000000000000e, 0x5400000000000007, 0xaa0000000000000e, 0x5500000000000007,
    0xaa8000000000000e, 0x5540000000000007, 0xaaa000000000000e, 0x5550000000000007,
    0xaaa800000000000e, 0x5554000000000007, 0xaaaa00000000000e, 0x5555000000000007,
    0xaaaa80000000000e, 0x5555400000000007, 0xaaaaa0000000000e, 0x5555500000000007,
    0xaaaaa8000000000e, 0x5555540000000007, 0xaaaaaa000000000e, 0x5555550000000007,
    0xaaaaaa800000000e, 0x5555554000000007, 0xaaaaaaa00000000e, 0x5555555000000007,
    0xaaaaaaa80000000e, 0x5555555400000007, 0xaaaaaaaa0000000e, 0x5555555500000007,
    0xaaaaaaaa8000000e, 0x5555555540000007, 0xaaaaaaaaa000000e, 0x5555555550000007,
    0xaaaaaaaaa800000e, 0x5555555554000007, 0xaaaaaaaaaa00000e, 0x5555555555000007,
    0xaaaaaaaaaa80000e, 0x5555555555400007, 0xaaaaaaaaaaa0000e, 0x5555555555500007,
    0xaaaaaaaaaaa8000e, 0x5555555555540007, 0xaaaaaaaaaaaa000e, 0x5555555555550007,
    0xaaaaaaaaaaaa800e, 0x5555555555554007, 0xaaaaaaaaaaaaa00e, 0x5555555555555007,
    0xaaaaaaaaaaaaa80e, 0x5555555555555407, 0xaaaaaaaaaaaaaa0e, 0x5555555555555507,
    0xaaaaaaaaaaaaaa8e, 0x5555555555555547, 0xaaaaaaaaaaaaaaae, 0x5555555555555557,
    0xaaaaaaaaaaaaaaa6, 0x5555555555555553, 0xaaaaaaaaaaaaaaa4, 0x5555555555555552,
];

/// The power of `Z` dual to `Z^d` under the relative trace: `1, Z^2, Z` for `1, Z, Z^2`.
const DUAL_SLOT: [usize; 3] = [0, 2, 1];

/// The absolute trace `GF(2^64) -> GF(2)` (Lean `Trace64.tr`).
#[inline]
pub const fn trace64(w: GF2_64) -> bool {
    (w.0 & TRACE_MASK).count_ones() & 1 == 1
}

/// The absolute trace `GF(2^192) -> GF(2)` (Lean `Trace192.tr`): additive, fixed by squaring.
#[inline]
pub const fn trace(x: BinExt192) -> bool {
    trace64(x.0[0])
}

/// Element `k < 192` of the trace-dual of the bit basis (Lean `Trace192.dual`):
/// `trace(BinExt192::basis(j) * dual_basis(k)) == (j == k)`.
#[inline]
pub const fn dual_basis(k: usize) -> BinExt192 {
    let mut limbs = [GF2_64::ZERO; 3];
    limbs[DUAL_SLOT[k / 64]] = GF2_64(DUAL64[k % 64]);
    BinExt192(limbs)
}

/// A binary challenge field with the trace-dual of its wire bit basis.
/// The concrete pairings and the interactive view distribution are proved in
/// `Dsig.Crypto.Char2ArtinSchreierPacking` and `Hilbert90TracePackingK192`.
pub trait TraceField: ChallengeField {
    fn absolute_trace(self) -> bool;
    fn dual(k: usize) -> Self;

    fn pluck(self, k: usize) -> bool {
        (self * Self::dual(k)).absolute_trace()
    }

    /// The high-coordinate claims for checking that a committed element
    /// is Boolean. Each is linear in the element; send only masked claims.
    fn boolean_claims(self) -> Vec<Self> {
        (1..Self::BITS).map(|i| self * Self::dual(i)).collect()
    }
}

impl TraceField for BinExt192 {
    fn absolute_trace(self) -> bool {
        trace(self)
    }

    fn dual(k: usize) -> Self {
        dual_basis(k)
    }
}

impl TraceField for BinExt {
    fn absolute_trace(self) -> bool {
        trace64(self.0[0] ^ self.0[3])
    }

    fn dual(k: usize) -> Self {
        // Columns of the inverse trace pairing for Y^5 + Y^2 + 1.
        // The low bit selects the constant coefficient (Lean Trace320.dualWord).
        let column = [0b10111u8, 0b11001, 0b01001, 0b10110, 0b01011][k / 64];
        let w = GF2_64(DUAL64[k % 64]);
        Self(core::array::from_fn(|i| if (column >> i) & 1 != 0 { w } else { GF2_64::ZERO }))
    }
}

/// The packing of at most 192 bits, `sum_j bits[j] * basis(j)` (equation (2); Lean `packBits`):
/// the element whose bit `j` is `bits[j]`.
pub fn pack_bits(bits: &[bool]) -> BinExt192 {
    assert!(bits.len() <= 192, "at most 192 bits pack into an element");
    let mut x = BinExt192::ZERO;
    for (j, &bit) in bits.iter().enumerate() {
        if bit {
            x += BinExt192::basis(j);
        }
    }
    x
}

/// Bit `k < 192` of `x` by one product and one trace, `Tr(x * dual_basis(k))` (Lemma 3.2). It is
/// `x.bit(k)` for every element (Lean `Trace192.tr_mul_dual`); a proof system takes this form
/// because it is linear in `x` over the field.
#[inline]
pub fn pluck_bit(x: BinExt192, k: usize) -> bool {
    trace(x * dual_basis(k))
}

/// The mask of a linear relation on the bits, `sum_k coeffs[k] * dual_basis(k)` (Lean `dualMask`,
/// the `Q_i` of Lemma 3.3): `trace(x * linear_mask(coeffs))` is the parity of the bits of `x` at
/// the set coefficients.
pub fn linear_mask(coeffs: &[bool]) -> BinExt192 {
    assert!(coeffs.len() <= 192, "a relation has at most 192 coefficients");
    let mut q = BinExt192::ZERO;
    for (k, &c) in coeffs.iter().enumerate() {
        if c {
            q += dual_basis(k);
        }
    }
    q
}

/// `t^2 + t`: an element of trace zero, and every element of trace zero is one (Lemma 4.1; Lean
/// `Trace192.hilbert90`).
#[inline]
pub fn artin_schreier<E: ChallengeField>(t: E) -> E {
    t.square() + t
}

/// What the prover of Figure 2 commits beside the packed elements: a pad for each claim, the mask
/// `r` and `b` (an honest `b` is `r^2`; no check says so).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchPads<E = BinExt192> {
    pub t: Vec<E>,
    pub r: E,
    pub b: E,
}

impl<E: ChallengeField> BatchPads<E> {
    /// The honest pads: `b = r^2`.
    pub fn new(t: Vec<E>, r: E) -> Self {
        Self { b: r.square(), t, r }
    }

    /// The masked claims `U_k = Z_k + t_k^2 + t_k` (7), sent before the challenge. Each has the
    /// trace of `Z_k`.
    pub fn masked_claims(&self, z: &[E]) -> Vec<E> {
        assert_eq!(z.len(), self.t.len(), "one pad a claim");
        z.iter().zip(&self.t).map(|(&z, &t)| z + artin_schreier(t)).collect()
    }

    /// The response `A = r + sum_k delta_k t_k` to the challenge `delta`.
    pub fn respond(&self, delta: &[E]) -> E {
        assert_eq!(delta.len(), self.t.len(), "one challenge a claim");
        delta.iter().zip(&self.t).fold(self.r, |acc, (&d, &t)| acc + d * t)
    }
}

/// The two linear relations on committed values that the verifier of Figure 2 is left with after
/// the trace checks. The commitment scheme proves them; the square of `A` is in `target`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchChecks<E = BinExt192> {
    /// The challenge `delta`: (8) is `r + sum_k delta_k t_k = opened`.
    pub delta: Vec<E>,
    /// The opened response `A`.
    pub opened: E,
    /// The weights `gamma_k = delta_k^2`: (9) is `b + sum_k gamma_k (Z_k + t_k) = target`.
    pub gamma: Vec<E>,
    /// `A^2 + sum_k gamma_k U_k`.
    pub target: E,
}

/// The verifier of Figure 2 on the messages `u`, the challenge `delta` and the response `a`:
/// `None` when some `U_k` has trace one (step 3), else the two linear relations of step 5.
pub fn batch_verify<E: TraceField>(u: &[E], delta: &[E], a: E) -> Option<BatchChecks<E>> {
    assert_eq!(u.len(), delta.len(), "one challenge a claim");
    if u.iter().any(|&u| u.absolute_trace()) {
        return None;
    }
    let gamma: Vec<E> = delta.iter().map(|d| d.square()).collect();
    let target = gamma.iter().zip(u).fold(a.square(), |acc, (&g, &u)| acc + g * u);
    Some(BatchChecks { delta: delta.to_vec(), opened: a, gamma, target })
}

impl<E: ChallengeField> BatchChecks<E> {
    /// Whether the two relations hold of the values `z` of the claims and the committed pads.
    pub fn hold(&self, z: &[E], pads: &BatchPads<E>) -> bool {
        assert_eq!(z.len(), self.delta.len(), "one challenge a claim");
        assert_eq!(pads.t.len(), self.delta.len(), "one pad a claim");
        let eq8 = self.delta.iter().zip(&pads.t).fold(pads.r, |acc, (&d, &t)| acc + d * t);
        let eq9 = (self.gamma.iter().zip(z).zip(&pads.t)).fold(pads.b, |acc, ((&g, &z), &t)| acc + g * (z + t));
        eq8 == self.opened && eq9 == self.target
    }
}

/// The acceptance of Figure 2 (Lean `blindedAccept`): the trace checks, (8) and (9). When some
/// `z[k]` has trace one, at most `|E|^(M-1)` of the `|E|^M` challenges are accepted,
/// whatever `u`, `pads` and the response are (Lean `Trace192.batched_hilbert90_one_square`).
pub fn batch_accepts<E: TraceField>(z: &[E], u: &[E], pads: &BatchPads<E>, delta: &[E], a: E) -> bool {
    batch_verify(u, delta, a).is_some_and(|checks| checks.hold(z, pads))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    const fn words(c0: u64, c1: u64, c2: u64) -> BinExt192 {
        BinExt192([GF2_64(c0), GF2_64(c1), GF2_64(c2)])
    }

    /// The inputs of Lean `Trace192.katX`, `katY`, `katC`.
    const KAT_X: BinExt192 = words(0x0123456789abcdef, 0xfedcba9876543210, 0x0f1e2d3c4b5a6978);
    const KAT_Y: BinExt192 = words(0xdeadbeefcafef00d, 0x0000000000000001, 0x8000000000000000);
    const KAT_C: BinExt192 = words(0x00000000ffff0000, 0x8000000000000001, 0x0000000000000000);

    fn rand_e(rng: &mut SplitMix64) -> BinExt192 {
        words(rng.next_u64(), rng.next_u64(), rng.next_u64())
    }

    fn rand_vec(rng: &mut SplitMix64, n: usize) -> Vec<BinExt192> {
        (0..n).map(|_| rand_e(rng)).collect()
    }

    fn bits_of(x: BinExt192) -> Vec<bool> {
        (0..192).map(|k| x.bit(k) == 1).collect()
    }

    /// Row `i` of the pairing of a candidate dual word with the 64 monomials.
    fn pairs_with_monomials(i: usize, dual: u64) -> bool {
        (0..64).all(|j| trace64(GF2_64(1 << j) * GF2_64(dual)) == (i == j))
    }

    #[test]
    fn both_trace_fields_check_high_coordinates() {
        fn check<E: TraceField>() {
            for k in 0..E::BITS {
                let e = E::basis(k);
                let mut power = e;
                let mut sum = E::ZERO;
                for _ in 0..E::BITS {
                    sum ^= power;
                    power = power.square();
                }
                assert_eq!(sum, if e.absolute_trace() { E::ONE } else { E::ZERO });
                for j in 0..E::BITS {
                    assert_eq!(e.pluck(j), k == j);
                }
            }
            let mut t = crate::BinTranscript::new(b"trace-boolean");
            let n = E::BITS - 1;
            let pads = BatchPads::new(t.challenge_fields::<E>(n), t.challenge_field::<E>());
            let delta = t.challenge_fields::<E>(n);
            let a = pads.respond(&delta);
            for x in [E::ZERO, E::ONE, E::basis(1), E::basis(n) ^ E::ONE] {
                let z = x.boolean_claims();
                let u = pads.masked_claims(&z);
                assert_eq!(batch_accepts(&z, &u, &pads, &delta, a), x == E::ZERO || x == E::ONE);
                assert!(!batch_accepts(&z, &u, &pads, &delta, a ^ E::ONE));
            }
        }
        check::<BinExt192>();
        check::<BinExt>();
    }

    #[test]
    fn trace_is_the_frobenius_sum() {
        let mut rng = SplitMix64::new(0x7261_6365);
        for _ in 0..16 {
            let x = rand_e(&mut rng);
            let (mut sum, mut power) = (BinExt192::ZERO, x);
            for _ in 0..192 {
                sum += power;
                power = power.square();
            }
            assert_eq!(power, x);
            assert_eq!(sum, if trace(x) { BinExt192::ONE } else { BinExt192::ZERO });
        }
        for b in 0..64 {
            assert_eq!(trace64(GF2_64(1 << b)), b == 61 || b == 63);
        }
    }

    #[test]
    fn dual_basis_pairs_to_the_identity() {
        for j in 0..192 {
            for k in 0..192 {
                assert_eq!(trace(BinExt192::basis(j) * dual_basis(k)), j == k, "basis {j}, dual {k}");
            }
        }
    }

    #[test]
    fn a_wrong_dual_constant_is_caught() {
        for (i, &dual) in DUAL64.iter().enumerate() {
            assert!(pairs_with_monomials(i, dual));
            for flipped in 0..64 {
                assert!(!pairs_with_monomials(i, dual ^ (1 << flipped)), "word {i}, bit {flipped}");
            }
        }
    }

    /// Lean `Trace192.kat_trace`, `kat_pluck`, `kat_mask`, `kat_artinSchreier`, `kat_dual`.
    #[test]
    fn known_answers_of_the_lean_model() {
        assert!(!trace(KAT_X));
        assert!(trace(KAT_Y));
        assert_eq!(KAT_X * KAT_Y, words(0x51ee12bbe578d20c, 0x7d716d59aec273c3, 0x0bfd9f639e0bbe79));
        assert!(!trace(KAT_X * KAT_Y));

        assert_eq!(KAT_X * dual_basis(77), words(0x3d4be05c97250eb0, 0x492b553799f2cca8, 0x85ecaac8660d335c));
        assert!(pluck_bit(KAT_X, 77));
        assert_eq!(KAT_X * dual_basis(190), words(0x060c12182e243a30, 0x06b23a8e7eca42f6, 0x66d84ef036881ea0));
        assert!(!pluck_bit(KAT_X, 190));

        let mask = linear_mask(&bits_of(KAT_C));
        assert_eq!(mask, words(0x0000333300000000, 0x0000000000000000, 0x7ffffffffffffffb));
        assert!(trace(KAT_X * mask));

        assert_eq!(artin_schreier(KAT_X), words(0x41796d546850447d, 0xe99eb7c0097e5720, 0x0d535d0280ded0c9));
        assert!(!trace(artin_schreier(KAT_X)));

        assert_eq!(dual_basis(0), words(0x2aaaaaaaaaaaaaa9, 0, 0));
        assert_eq!(dual_basis(64), words(0, 0, 0x2aaaaaaaaaaaaaa9));
        assert_eq!(dual_basis(128), words(0, 0x2aaaaaaaaaaaaaa9, 0));
        assert_eq!(dual_basis(191), words(0, 0x5555555555555552, 0));
        assert_eq!(DUAL64.iter().fold(0u64, |acc, &w| acc ^ w), 0xccccccccccccccc7);
    }

    #[test]
    fn pluck_after_pack_is_the_identity() {
        let mut rng = SplitMix64::new(0x7061_636b);
        for _ in 0..32 {
            let x = rand_e(&mut rng);
            let bits = bits_of(x);
            assert_eq!(pack_bits(&bits), x);
            for (k, &bit) in bits.iter().enumerate() {
                assert_eq!(pluck_bit(pack_bits(&bits), k), bit);
                assert_eq!(pluck_bit(x, k), x.bit(k) == 1);
            }
        }
        assert_eq!(pack_bits(&[true, false, true]), words(5, 0, 0));
    }

    #[test]
    fn a_linear_relation_is_one_product_and_one_trace() {
        let mut rng = SplitMix64::new(0x6d61_736b);
        for _ in 0..64 {
            let (x, c) = (rand_e(&mut rng), rand_e(&mut rng));
            let parity = (0..3).fold(0, |acc, d| acc ^ (x.0[d].0 & c.0[d].0).count_ones()) & 1 == 1;
            assert_eq!(trace(x * linear_mask(&bits_of(c))), parity);
        }
    }

    #[test]
    fn artin_schreier_lands_in_the_kernel_of_the_trace() {
        let mut rng = SplitMix64::new(0x6839_30);
        for _ in 0..256 {
            let (t, s) = (rand_e(&mut rng), rand_e(&mut rng));
            assert!(!trace(artin_schreier(t)));
            assert_eq!(artin_schreier(t + s), artin_schreier(t) + artin_schreier(s));
            assert_eq!(artin_schreier(t + BinExt192::ONE), artin_schreier(t));
            assert_eq!(trace(t.square()), trace(t));
            assert_eq!(trace(t + s), trace(t) ^ trace(s));
        }
    }

    #[test]
    fn the_batch_accepts_true_claims() {
        let mut rng = SplitMix64::new(0x6261_7463);
        for m in [1, 2, 7, 33] {
            let z: Vec<BinExt192> = rand_vec(&mut rng, m).into_iter().map(artin_schreier).collect();
            let pads = BatchPads::new(rand_vec(&mut rng, m), rand_e(&mut rng));
            let u = pads.masked_claims(&z);
            assert!(u.iter().all(|&u| !trace(u)));
            for _ in 0..16 {
                let delta = rand_vec(&mut rng, m);
                let a = pads.respond(&delta);
                let checks = batch_verify(&u, &delta, a).expect("every message has trace zero");
                assert!(checks.hold(&z, &pads));
                assert!(batch_accepts(&z, &u, &pads, &delta, a));
                assert!(!batch_accepts(&z, &u, &pads, &delta, a + BinExt192::ONE));
            }
        }
    }

    #[test]
    fn the_batch_rejects_a_claim_of_trace_one() {
        let mut rng = SplitMix64::new(0x6261_6421);
        let (m, bad) = (7, 3);
        let one_trace = BinExt192::basis(61);
        assert!(trace(one_trace));
        let mut z: Vec<BinExt192> = rand_vec(&mut rng, m).into_iter().map(artin_schreier).collect();
        z[bad] += one_trace;
        assert!(trace(z[bad]));
        let pads = BatchPads::new(rand_vec(&mut rng, m), rand_e(&mut rng));

        // The honest messages carry the trace of the claim, and the trace check stops them.
        let honest = pads.masked_claims(&z);
        assert!(trace(honest[bad]));
        let delta = rand_vec(&mut rng, m);
        assert!(batch_verify(&honest, &delta, pads.respond(&delta)).is_none());

        // A message of trace zero in its place leaves the error `E_bad = X^61`: accepted exactly
        // when `delta[bad] = 0`, one value of `2^192`.
        let mut lying = honest.clone();
        lying[bad] += one_trace;
        assert!(lying.iter().all(|&u| !trace(u)));
        for _ in 0..64 {
            let delta = rand_vec(&mut rng, m);
            assert!(!batch_accepts(&z, &lying, &pads, &delta, pads.respond(&delta)));
            let mut zeroed = delta.clone();
            zeroed[bad] = BinExt192::ZERO;
            assert!(batch_accepts(&z, &lying, &pads, &zeroed, pads.respond(&zeroed)));
        }

        // A committed `b` chosen for one value of `delta[bad]` passes there and nowhere else.
        let aimed = rand_vec(&mut rng, m);
        let shifted = BatchPads { b: pads.b + aimed[bad].square() * one_trace, ..pads.clone() };
        assert!(batch_accepts(&z, &lying, &shifted, &aimed, shifted.respond(&aimed)));
        for _ in 0..64 {
            let delta = rand_vec(&mut rng, m);
            assert!(!batch_accepts(&z, &lying, &shifted, &delta, shifted.respond(&delta)));
            assert!(!batch_accepts(&z, &lying, &shifted, &delta, rand_e(&mut rng)));
        }
    }
}
