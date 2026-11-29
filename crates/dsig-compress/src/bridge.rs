//! Parity bridge: a `GF(2^320)` multilinear claim on a bit table, as one linear form over `Fp61`.
//!
//! The table `b : {0,1}^n -> {0,1}` is committed in a lattice commitment over `Fp61`, and the
//! claim to discharge is `b~(r) = value` over `GF(2^320)`. Split the index as `x = u + 2^l1 v`
//! (`u` the low `l1` bits) and write `alpha_u = eq(r[..l1], u)`, `beta_v = eq(r[l1..], v)`, so
//! `b~(r) = sum_v beta_v S_v` with `S_v = sum_u b(u, v) alpha_u`.
//!
//! Bit `t` of `S_v` is the parity of the integer
//! `c[v][t] = #{u : b(u, v) = 1 and bit t of alpha_u is 1} <= 2^l1`.
//! The prover sends all `320 * 2^l2` counts. The verifier
//! 1. reads `S_v` off the parities and checks `sum_v beta_v S_v = value` in `GF(2^320)`;
//! 2. draws `eta` in `Ext5` and is left with the single linear form
//!    `sum_x b(x) W(x) = sum_{v,t} eta^(320 v + t) c[v][t]`, where
//!    `W(u, v) = eta^(320 v) sum_t eta^t bit_t(alpha_u)`: equation `(v, t)` is weighted by the
//!    power `eta^(320 v + t)`.
//!
//! The form is over `Fp61`, where the commitment lives: [`BridgeClaim::weight_at`] evaluates
//! `W~` in `O(2^l1)`, and the caller discharges `(W, value)` with a linear-form opening that also
//! proves `b` is a bit vector.
//!
//! Soundness. Let `b` be a bit vector. If the linear form holds but some integer equation
//! `sum_u b(u, v) bit_t(alpha_u) = c[v][t]` fails, then the polynomial
//! `sum_{v,t} eta^(320 v + t) (lhs - c)[v][t]` is nonzero (both sides are at most `2^l1 < p61`, so
//! a difference that is nonzero over the integers is nonzero in `Fp61`), has degree below
//! `320 * 2^l2`, and vanishes at the drawn `eta` with probability below `320 * 2^l2 / |Ext5|`. If
//! every equation holds, the parities are the bits of `S_v` and check 1 is the claim
//! `b~(r) = value` itself. `Dsig.Crypto.OuterWrap` (Lean) proves the second half, and the first
//! as a root bound over any integral domain into which the counts embed injectively, instantiated
//! for `Fp61`; the `Ext5` instance this crate draws `eta` from is not constructed there. The counts
//! are sent in the clear: this bridge hides nothing.

use dsig_binfield::poly::eq_table as bin_eq_table;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::{Ext5, Fp, par, poly};
use dsig_ring_switch::tables::{alpha_combined_table, build_nibble_lut, eval_lut, powers_ext};

/// Bits of a `GF(2^320)` element.
pub const BIN_BITS: usize = 320;

/// Largest `l2` any bridge accepts: `320 * 2^16` counts. Every length below is computed from a
/// split that has passed [`check_split`], so no shift or table size depends on unchecked input.
pub const MAX_BRIDGE_L2: usize = 16;

/// Counts `c[v][t]`, stored at index `BIN_BITS * v + t`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeProof {
    pub counts: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BridgeError {
    /// A split outside `6 <= l1 <= min(n, 31)` and `n - l1 <= MAX_BRIDGE_L2`, a point of the wrong
    /// length, or the wrong number of counts.
    Shape,
    /// A count above `2^l1`, which no bit table produces.
    CountRange,
    /// The parities do not give `sum_v beta_v S_v = value`.
    Parity,
}

/// The split `(l1, l2 = n - l1)` of an `n`-variable table, if the bridge supports it.
pub fn check_split(n: usize, l1: usize) -> Result<usize, BridgeError> {
    if (6..=31).contains(&l1) && l1 <= n && n - l1 <= MAX_BRIDGE_L2 { Ok(n - l1) } else { Err(BridgeError::Shape) }
}

impl BridgeProof {
    /// Bytes of the encoding for a split `(l1, l2)`: every count in `l1 + 1` bits.
    pub fn byte_len_for(l1: usize, l2: usize) -> usize {
        ((BIN_BITS << l2) * (l1 + 1)).div_ceil(8)
    }

    /// The counts packed at `l1 + 1` bits each, low bit first.
    pub fn to_bytes(&self, l1: usize) -> Vec<u8> {
        let bits = l1 + 1;
        let mut out = Vec::with_capacity((self.counts.len() * bits).div_ceil(8));
        let (mut acc, mut have) = (0u64, 0usize);
        for &c in &self.counts {
            debug_assert!((c as u64) < 1u64 << bits);
            acc |= (c as u64) << have;
            have += bits;
            while have >= 8 {
                out.push(acc as u8);
                acc >>= 8;
                have -= 8;
            }
        }
        if have > 0 {
            out.push(acc as u8);
        }
        out
    }

    /// Decode the counts of a split `(l1, l2)`. `None` on a wrong length or nonzero padding bits;
    /// a count above `2^l1` decodes and is rejected by [`verify_bridge`].
    pub fn from_bytes(l1: usize, l2: usize, bytes: &[u8]) -> Option<Self> {
        let bits = l1 + 1;
        if !(6..=31).contains(&l1) || l2 > MAX_BRIDGE_L2 || bytes.len() != Self::byte_len_for(l1, l2) {
            return None;
        }
        let mask = (1u64 << bits) - 1;
        let mut counts = Vec::with_capacity(BIN_BITS << l2);
        let (mut acc, mut have) = (0u64, 0usize);
        let mut src = bytes.iter();
        for _ in 0..BIN_BITS << l2 {
            while have < bits {
                acc |= (*src.next()? as u64) << have;
                have += 8;
            }
            counts.push((acc & mask) as u32);
            acc >>= bits;
            have -= bits;
        }
        (acc == 0).then_some(Self { counts })
    }
}

/// The linear form the bridge leaves on the committed bit table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeClaim {
    /// `r[..l1]`, which fixes `alpha_u`.
    pub r_u: Vec<BinExt>,
    /// `eta^0 .. eta^319`.
    pub eta: Vec<Ext5>,
    /// `rho^(2^i)` for `i < l2`, with `rho = eta^320`: slice `v` is weighted by `rho^v`.
    pub rho_squares: Vec<Ext5>,
    /// `sum_{v,t} eta^(320 v + t) c[v][t]`.
    pub value: Ext5,
}

impl BridgeClaim {
    /// `rho^v` for every slice `v`.
    fn slice_weights(&self) -> Vec<Ext5> {
        let mut out = vec![Ext5::ONE];
        for &sq in &self.rho_squares {
            for k in 0..out.len() {
                out.push(out[k] * sq);
            }
        }
        out
    }

    /// `W~(z)` for `W(u, v) = rho^v sum_t eta^t bit_t(alpha_u)`: `2^l1` field operations. The
    /// extension of `v -> rho^v` is the product of `1 - z_i + z_i rho^(2^i)`.
    pub fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let l1 = self.r_u.len();
        assert_eq!(z.len(), l1 + self.rho_squares.len());
        let eq_u = poly::eq_table(&z[..l1]);
        let alphas = bin_eq_table(&self.r_u);
        let lut = build_nibble_lut(&self.eta);
        let a_at = par::fold_range(
            alphas.len(),
            1 << 10,
            || Ext5::ZERO,
            |acc, u| acc + eq_u[u] * eval_lut(&lut, alphas[u]),
            |a, b| a + b,
        );
        z[l1..].iter().zip(&self.rho_squares).fold(a_at, |acc, (&zi, &sq)| acc * (Ext5::ONE - zi + zi * sq))
    }

    /// The weight table `W` on the hypercube (index `u + 2^l1 v`), for the prover's opening.
    pub fn weights(&self) -> Vec<Ext5> {
        let l1 = self.r_u.len();
        let a = alpha_combined_table(&self.r_u, &self.eta);
        let rho_v = self.slice_weights();
        let mask = (1usize << l1) - 1;
        par::map_range(a.len() * rho_v.len(), 1 << 12, |x| a[x & mask] * rho_v[x >> l1])
    }
}

/// Counts of one `v`-slice (`2^(l1 - 6)` words): bit-sliced counters, one carry-save add of the
/// 320-bit `alpha_u` per set bit.
fn slice_counts(words: &[u64], alphas: &[BinExt], l1: usize) -> [u32; BIN_BITS] {
    let mut planes = vec![[0u64; 5]; l1 + 1];
    for (w, &word) in words.iter().enumerate() {
        let mut rest = word;
        while rest != 0 {
            let k = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let mut carry = alphas[64 * w + k].0.map(|g| g.0);
            for plane in planes.iter_mut() {
                let mut any = 0u64;
                for (p, c) in plane.iter_mut().zip(carry.iter_mut()) {
                    let next = *p & *c;
                    *p ^= *c;
                    *c = next;
                    any |= next;
                }
                if any == 0 {
                    break;
                }
            }
        }
    }
    let mut counts = [0u32; BIN_BITS];
    for (p, plane) in planes.iter().enumerate() {
        for (k, &word) in plane.iter().enumerate() {
            let mut rest = word;
            while rest != 0 {
                counts[64 * k + rest.trailing_zeros() as usize] |= 1 << p;
                rest &= rest - 1;
            }
        }
    }
    counts
}

/// Absorb the counts, draw `eta` and form the linear-form claim.
fn derive_claim(r: &[BinExt], l1: usize, proof: &BridgeProof, t: &mut BinTranscript) -> BridgeClaim {
    let l2 = r.len() - l1;
    let mut head = [0u8; 16];
    head[..8].copy_from_slice(&(l1 as u64).to_le_bytes());
    head[8..].copy_from_slice(&(l2 as u64).to_le_bytes());
    t.absorb(b"dsig-compress/bridge", &head);
    t.absorb(b"dsig-compress/bridge-counts", &proof.to_bytes(l1));
    let eta = powers_ext(t.inner_mut().challenge_ext(), BIN_BITS);
    let rho = eta[BIN_BITS - 1] * eta[1];
    let rho_squares: Vec<Ext5> = core::iter::successors(Some(rho), |s| Some(*s * *s)).take(l2).collect();
    let mut claim = BridgeClaim { r_u: r[..l1].to_vec(), eta, rho_squares, value: Ext5::ZERO };
    claim.value = proof
        .counts
        .chunks_exact(BIN_BITS)
        .zip(claim.slice_weights())
        .map(|(row, w)| {
            let inner: Ext5 = row.iter().zip(&claim.eta).map(|(&c, &p)| p.mul_base(Fp::new(c as u64))).sum();
            w * inner
        })
        .sum();
    claim
}

/// Prove the bridge for the claim `b~(r) = value` on the packed table `words`, with the low
/// `l1` index bits as `u`. Returns the counts and the linear form left on the commitment.
pub fn prove_bridge(
    words: &[u64],
    r: &[BinExt],
    l1: usize,
    t: &mut BinTranscript,
) -> Result<(BridgeProof, BridgeClaim), BridgeError> {
    let n = r.len();
    let l2 = check_split(n, l1)?;
    if words.len() != 1usize << (n - 6) {
        return Err(BridgeError::Shape);
    }
    let alphas = bin_eq_table(&r[..l1]);
    let slice_words = 1usize << (l1 - 6);
    let rows = par::map_range(1usize << l2, 1, |v| slice_counts(&words[v * slice_words..(v + 1) * slice_words], &alphas, l1));
    let proof = BridgeProof { counts: rows.into_iter().flatten().collect() };
    let claim = derive_claim(r, l1, &proof, t);
    Ok((proof, claim))
}

/// Verify the bridge for the claim `b~(r) = value`. On success the caller must still prove, on
/// the commitment of `b`, that `b` is a bit vector and that `sum_x b(x) W(x) = claim.value` for
/// `W~ = claim.weight_at`.
pub fn verify_bridge(
    r: &[BinExt],
    value: BinExt,
    l1: usize,
    proof: &BridgeProof,
    t: &mut BinTranscript,
) -> Result<BridgeClaim, BridgeError> {
    let l2 = check_split(r.len(), l1)?;
    if proof.counts.len() != BIN_BITS << l2 {
        return Err(BridgeError::Shape);
    }
    if proof.counts.iter().any(|&c| c > 1 << l1) {
        return Err(BridgeError::CountRange);
    }
    let betas = bin_eq_table(&r[l1..]);
    let mut acc = BinExt::ZERO;
    for (row, &beta) in proof.counts.chunks_exact(BIN_BITS).zip(&betas) {
        let mut s = [0u64; 5];
        for (tbit, &c) in row.iter().enumerate() {
            s[tbit >> 6] |= ((c & 1) as u64) << (tbit & 63);
        }
        acc ^= beta * BinExt(s.map(GF2_64));
    }
    if acc != value {
        return Err(BridgeError::Parity);
    }
    Ok(derive_claim(r, l1, proof, t))
}

#[cfg(test)]
mod tests {
    use dsig_binfield::poly::mle_eval_bits;

    use super::*;

    fn table(n: usize, seed: u64) -> Vec<u64> {
        let mut x = seed | 1;
        (0..1usize << (n - 6))
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            })
            .collect()
    }

    fn bit(words: &[u64], i: usize) -> bool {
        (words[i >> 6] >> (i & 63)) & 1 == 1
    }

    /// `sum_x b(x) W(x)` computed from the weight table.
    fn form(words: &[u64], weights: &[Ext5]) -> Ext5 {
        (0..weights.len()).filter(|&x| bit(words, x)).map(|x| weights[x]).sum()
    }

    #[test]
    fn counts_are_the_integer_lifts_and_the_form_is_the_table() {
        for (n, l1) in [(10usize, 6usize), (12, 8), (13, 13), (14, 9)] {
            let words = table(n, 5 + n as u64);
            let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
            let value = mle_eval_bits(&words, &r);
            let (proof, claim) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();

            // Every count against the definition.
            let alphas = bin_eq_table(&r[..l1]);
            for v in [0, (1usize << (n - l1)) - 1] {
                for tbit in [0, 63, 64, 200, 319] {
                    let direct = (0..1usize << l1).filter(|&u| bit(&words, u + (v << l1)) && alphas[u].bit(tbit) == 1).count();
                    assert_eq!(proof.counts[BIN_BITS * v + tbit] as usize, direct);
                }
            }
            let got = verify_bridge(&r, value, l1, &proof, &mut BinTranscript::new(b"bridge-test")).unwrap();
            assert_eq!(got, claim);

            // The linear form holds on the table, and `weight_at` is the extension of `weights`.
            let weights = claim.weights();
            assert_eq!(form(&words, &weights), claim.value);
            let z = BinTranscript::new(b"bridge-test/z").inner_mut().challenge_exts(n);
            assert_eq!(claim.weight_at(&z), poly::mle_eval(&weights, &z));

            let bytes = proof.to_bytes(l1);
            assert_eq!(bytes.len(), BridgeProof::byte_len_for(l1, n - l1));
            assert_eq!(BridgeProof::from_bytes(l1, n - l1, &bytes).unwrap(), proof);
            assert!(BridgeProof::from_bytes(l1, n - l1, &bytes[..bytes.len() - 1]).is_none());
        }
    }

    #[test]
    fn tooth_a_false_binary_claim_fails_the_parity_check() {
        let (n, l1) = (12, 8);
        let words = table(n, 21);
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
        let value = mle_eval_bits(&words, &r);
        let (proof, _) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();
        let verify = |value: BinExt, proof: &BridgeProof| verify_bridge(&r, value, l1, proof, &mut BinTranscript::new(b"bridge-test"));
        assert_eq!(verify(value ^ BinExt::ONE, &proof), Err(BridgeError::Parity));
        let mut high = proof.clone();
        high.counts[7] = (1 << l1) + 1;
        assert_eq!(verify(value, &high), Err(BridgeError::CountRange));
        let mut short = proof.clone();
        short.counts.pop();
        assert_eq!(verify(value, &short), Err(BridgeError::Shape));
        assert_eq!(verify_bridge(&r, value, 5, &proof, &mut BinTranscript::new(b"bridge-test")), Err(BridgeError::Shape));
    }

    /// A point with more high variables than the bridge supports is refused before any table is
    /// built from it: `320 << 61` wraps to zero, so an empty proof would otherwise pass the length
    /// check and send the verifier into a `2^61`-entry table.
    #[test]
    fn tooth_an_oversized_split_is_refused_before_any_allocation() {
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(67);
        let empty = BridgeProof { counts: Vec::new() };
        assert_eq!((BIN_BITS as u64) << 61, 0);
        assert_eq!(
            verify_bridge(&r, BinExt::ZERO, 6, &empty, &mut BinTranscript::new(b"bridge-test")),
            Err(BridgeError::Shape)
        );
        assert_eq!(check_split(6 + MAX_BRIDGE_L2, 6), Ok(MAX_BRIDGE_L2));
        assert_eq!(check_split(7 + MAX_BRIDGE_L2, 6), Err(BridgeError::Shape));
        assert!(BridgeProof::from_bytes(6, MAX_BRIDGE_L2 + 1, &[]).is_none());
    }

    /// Counts with the right parities and the wrong magnitudes pass the `GF(2^320)` check, and
    /// the linear form they define is false on the table. This test establishes that fact about
    /// the form; that the opening then rejects it is `tooth_tampered_outer_witness_is_rejected`
    /// in `tests/wrap.rs`, and the parity check itself is pinned by the test above.
    #[test]
    fn tooth_counts_with_honest_parities_but_wrong_values_break_the_linear_form() {
        let (n, l1) = (12, 8);
        let words = table(n, 22);
        let r = BinTranscript::new(b"bridge-test/r").challenge_exts(n);
        let value = mle_eval_bits(&words, &r);
        let (proof, _) = prove_bridge(&words, &r, l1, &mut BinTranscript::new(b"bridge-test")).unwrap();
        let mut forged = proof.clone();
        let slot = forged.counts.iter().position(|&c| c + 2 <= 1 << l1).unwrap();
        forged.counts[slot] += 2;
        let claim = verify_bridge(&r, value, l1, &forged, &mut BinTranscript::new(b"bridge-test")).unwrap();
        assert_ne!(form(&words, &claim.weights()), claim.value);

        // A false binary claim needs an odd change of some count, and then the form fails too.
        let flip_bit = 3;
        let mut wrong = value;
        wrong.0[0].0 ^= 1 << flip_bit;
        let mut forged = proof.clone();
        // Move the flip into `S_0`: `beta_0 S_0` changes by `beta_0 e_t`, so solve for `delta`
        // with `beta_0 delta = e_flip` and add its bits to the parities of slice 0.
        let betas = bin_eq_table(&r[l1..]);
        let mut e = BinExt::ZERO;
        e.0[0].0 = 1 << flip_bit;
        let delta = e * dsig_field::Field::inverse(betas[0]);
        for tbit in 0..BIN_BITS {
            if delta.bit(tbit) == 1 {
                let c = &mut forged.counts[tbit];
                *c = if *c == 0 { 1 } else { *c - 1 };
            }
        }
        let claim = verify_bridge(&r, wrong, l1, &forged, &mut BinTranscript::new(b"bridge-test")).unwrap();
        assert_ne!(form(&words, &claim.weights()), claim.value);
    }
}
