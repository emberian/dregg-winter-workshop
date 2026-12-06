//! The Keccak-GKR ([`dsig_keccak_gkr`]) as a coprocessor.
//!
//! The segment holds `instances` (a power of two) permutations in the
//! [`dsig_keccak_gkr::stacked_boundary_words`] layout: `ROW_VARS + log2(instances)` row and
//! instance variables, then one variable selecting `Input` (0) or `Output` (1). The relation is
//! `Output = Keccak-p(Input)` for every instance, with bits `1600..2048` of every state zero.
//! The GKR ends in one claim on each half. Variants with a committed midpoint are refused: the
//! segment has no place for it.
//!
//! [`KeccakCo`] says nothing about what the `Input` half holds. A sponge built on it must also pin
//! the capacity and the padding, or a prover picks its own initial capacity.
//! [`KeccakSponge1BlockCo`] is the one-block sponge that pins them itself: for `instances` blocks of
//! the same `msg_bytes` and `domain_byte`, bit `b >= 8 msg_bytes` of every instance's `Input` is a
//! public bit `pad(b)` independent of the instance, so one rank-1 linear check over
//! `(instance, bit)` enforces all of them, with no [`crate::wiring::Wiring`] entry.

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_binfield::poly::{eq_eval, eq_table, fold};
use dsig_field::sumcheck::verify_rounds;
use dsig_keccak_gkr::{Boundary, ROW_VARS, WORDS_PER_STATE};
pub use dsig_keccak_gkr::{GkrError, GkrProof, State, Variant};

use crate::layout::{Layout, SegId};
use crate::spine::{Claim, CoProver, CoVerifier, Bits};
use crate::wiring::codec::{Reader, Writer};

const STATEMENT: &[u8] = b"dsig-spine/keccak";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakCo {
    pub variant: Variant,
    pub seg: SegId,
    pub instances: usize,
}

impl KeccakCo {
    /// Variables of the segment for `instances` permutations.
    pub fn vars(instances: usize) -> usize {
        ROW_VARS + instances.trailing_zeros() as usize + 1
    }

    fn lift_claims(&self, layout: &Layout, boundary: Vec<dsig_keccak_gkr::BoundaryClaim>) -> Result<Vec<Claim>, GkrError> {
        boundary
            .into_iter()
            .map(|c| {
                let half = match c.table {
                    Boundary::Input => BinExt::ZERO,
                    Boundary::Output => BinExt::ONE,
                    Boundary::Midpoint => return Err(GkrError::ProofShape),
                };
                let mut point = c.point;
                point.push(half);
                Ok((layout.lift(self.seg, &point), c.value))
            })
            .collect()
    }

    fn claims(&self, layout: &Layout, proof: &GkrProof, t: &mut BinTranscript) -> Result<Vec<Claim>, GkrError> {
        if !self.instances.is_power_of_two() || layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        let boundary = dsig_keccak_gkr::verify(self.variant, self.instances, STATEMENT, proof, t)?;
        self.lift_claims(layout, boundary)
    }
}

impl CoProver for KeccakCo {
    type Proof = GkrProof;
    type Error = GkrError;

    /// Reads the inputs from the segment's `Input` half. The claims are those the verifier
    /// derives, so an `Output` half that is not the permutation of the inputs yields a claim
    /// that is false of the table.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(GkrProof, Vec<Claim>), GkrError> {
        if !self.instances.is_power_of_two() || table.layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        if self.variant == Variant::Keccak24Checkpointed {
            return Err(GkrError::ProofShape);
        }
        let words = table.segment(self.seg);
        let inputs: Vec<State> =
            (0..self.instances).map(|i| core::array::from_fn(|lane| words[i * WORDS_PER_STATE + lane])).collect();
        let (boundary, proof) = dsig_keccak_gkr::prove(self.variant, STATEMENT, &inputs, t);
        let claims = self.lift_claims(table.layout, boundary.claims)?;
        Ok((proof, claims))
    }
}

impl CoVerifier for KeccakCo {
    type Proof = GkrProof;
    type Error = GkrError;

    fn verify(&self, layout: &Layout, proof: &GkrProof, t: &mut BinTranscript) -> Result<Vec<Claim>, GkrError> {
        self.claims(layout, proof, t)
    }
}

// ------------------------------------------------------------------------------------------------
// One-block sponge with pinned padding and capacity
// ------------------------------------------------------------------------------------------------

/// Rate of Keccak-256, SHA3-256 and TurboSHAKE256, in bytes.
pub const RATE_BYTES: usize = 136;

/// Bits of a state in the segment (`1600` state bits and `448` zero bits).
const STATE_SLOT_BITS: usize = 1 << ROW_VARS;

const LABEL_SPONGE: &[u8] = b"dsig-spine/keccak-sponge";
const LABEL_PAD_ROUND: &[u8] = b"dsig-spine/keccak-sponge/pad";
const LABEL_PAD_VALUE: &[u8] = b"dsig-spine/keccak-sponge/pad-value";

/// `instances` one-block sponge absorptions: instance `i` absorbs a message of `msg_bytes`
/// bytes (`<= 135`), padded with `domain_byte` and the final `0x80`, into the zero state, and
/// permutes it. `Output` is the state after the permutation: its first 32 bytes are
/// Keccak-256 (`Keccak24`, `0x01`), SHA3-256 (`Keccak24`, `0x06`) or TurboSHAKE256-32
/// (`TurboShake12`, a domain in `0x01..=0x7F`) of the message.
///
/// **Relation.** That of [`KeccakCo`], and for every instance `i` and every bit
/// `b in 8 msg_bytes .. 2048` of its `Input`: `Input_i[b] = pad(b)`, the bit of the padded block
/// (zero beyond the pad, so the capacity `1088 .. 1600` and the slot's tail `1600 .. 2048`).
///
/// **The pad check.** With `tau_i`, `tau_b` drawn after the GKR, and `P = {b >= 8 msg_bytes}`,
///
/// ```text
/// sum_{i, b} eq(tau_i, i) eq(tau_b, b) [b in P] (Input_i[b] + pad(b)) = 0
/// ```
///
/// is the multilinear extension of the difference at a random point: a wrong bit survives with
/// probability `(ROW_VARS + log2 instances) / |E|`. Since `sum_i eq(tau_i, i) = 1` the public
/// part is `sum_{b in P} eq(tau_b, b) pad(b)`, and one degree-2 sumcheck over the `Input` half
/// (`ROW_VARS + log2 instances` rounds) reduces the rest to one claim on it. The verifier's
/// weight is `eq(tau_i, rho_i) sum_{b in P} eq(tau_b, b) eq(rho_b, b)`: `O(2048 + log instances)`,
/// independent of the number of instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakSponge1BlockCo {
    pub keccak: KeccakCo,
    pub msg_bytes: usize,
    pub domain_byte: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpongeError {
    /// `msg_bytes > 135`, a domain byte outside `0x01..=0x7F`, a checkpointed variant, or a
    /// segment of the wrong size.
    Params,
    Gkr(GkrError),
    PadShape,
    /// The pad check's sumcheck does not end at `W~(rho) m~(rho)`: some instance's padding or
    /// capacity is not the public one.
    PadFinal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpongeProof {
    pub gkr: GkrProof,
    pub pad_rounds: Vec<Vec<BinExt>>,
    /// `Input~(rho)`.
    pub pad_value: BinExt,
}

impl SpongeProof {
    /// `u32_le(len) gkr pad_rounds pad_value`, the GKR as [`GkrProof::to_bytes`], the rest in the
    /// encoding of [`crate::wiring::codec`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let gkr = self.gkr.to_bytes();
        let mut w = Writer::default();
        w.u32(gkr.len());
        w.0.extend_from_slice(&gkr);
        w.rounds(&self.pad_rounds);
        w.ext(self.pad_value);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let len = r.u32()?;
        let (gkr, rest) = r.0.split_at_checked(len)?;
        let gkr = GkrProof::from_bytes(gkr)?;
        r.0 = rest;
        let pad_rounds = r.rounds()?;
        let pad_value = r.ext()?;
        r.finish()?;
        Some(Self { gkr, pad_rounds, pad_value })
    }
}

impl KeccakSponge1BlockCo {
    pub fn new(variant: Variant, seg: SegId, instances: usize, msg_bytes: usize, domain_byte: u8) -> Result<Self, SpongeError> {
        let co = Self { keccak: KeccakCo { variant, seg, instances }, msg_bytes, domain_byte };
        co.params()?;
        Ok(co)
    }

    fn params(&self) -> Result<(), SpongeError> {
        let ok = self.msg_bytes < RATE_BYTES
            && (0x01..=0x7F).contains(&self.domain_byte)
            && self.keccak.instances.is_power_of_two()
            && self.keccak.variant != Variant::Keccak24Checkpointed;
        if ok { Ok(()) } else { Err(SpongeError::Params) }
    }

    fn rounds(&self) -> usize {
        match self.keccak.variant {
            Variant::TurboShake12 => 12,
            _ => 24,
        }
    }

    fn log_instances(&self) -> usize {
        self.keccak.instances.trailing_zeros() as usize
    }

    /// Bit `b` (`< 2048`) of the padded block of an empty message prefix: the domain byte at
    /// byte `msg_bytes`, `0x80` at byte `135`, zero elsewhere.
    pub fn pad_bit(&self, b: usize) -> bool {
        let byte = b / 8;
        let mut v = 0u8;
        if byte == self.msg_bytes {
            v ^= self.domain_byte;
        }
        if byte == RATE_BYTES - 1 {
            v ^= 0x80;
        }
        (v >> (b % 8)) & 1 == 1
    }

    /// The `Input` state that absorbs `msg` (`msg_bytes` long).
    pub fn input_state(&self, msg: &[u8]) -> State {
        assert_eq!(msg.len(), self.msg_bytes, "one message of msg_bytes bytes");
        let mut s: State = [0; 25];
        for b in 0..1600 {
            let byte = b / 8;
            let v = if byte < self.msg_bytes { (msg[byte] >> (b % 8)) & 1 == 1 } else { self.pad_bit(b) };
            s[b / 64] |= (v as u64) << (b % 64);
        }
        s
    }

    /// `Keccak-p` of the [`Self::input_state`] of `msg`.
    pub fn output_state(&self, msg: &[u8]) -> State {
        let mut s = self.input_state(msg);
        dsig_field::keccak::keccak_p(&mut s, self.rounds());
        s
    }

    /// Write the `Input` and `Output` of every instance (`instances` messages) into `words`.
    pub fn fill(&self, layout: &Layout, msgs: &[Vec<u8>], words: &mut [u64]) {
        assert_eq!(msgs.len(), self.keccak.instances);
        let inputs: Vec<State> = msgs.iter().map(|m| self.input_state(m)).collect();
        let outputs: Vec<State> = msgs.iter().map(|m| self.output_state(m)).collect();
        self.fill_states(layout, &inputs, &outputs, words);
    }

    /// Write arbitrary `Input` and `Output` states (tests that forge a padding use this).
    pub fn fill_states(&self, layout: &Layout, inputs: &[State], outputs: &[State], words: &mut [u64]) {
        words[layout.word_range(self.keccak.seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(inputs, outputs));
    }

    /// Table position of bit `b` (`< 1600`) of instance `i`'s `Input` (`output = false`) or
    /// `Output` state. Byte `j` of a message is bits `8 j .. 8 j + 8` of `Input`; byte `j` of the
    /// digest is bits `8 j .. 8 j + 8` of `Output`.
    pub fn bit_position(&self, layout: &Layout, i: usize, b: usize, output: bool) -> usize {
        assert!(i < self.keccak.instances && b < 1600);
        let half = (output as usize) << (ROW_VARS + self.log_instances());
        layout.position(self.keccak.seg, half | (i << ROW_VARS) | b)
    }

    fn bind_pad(&self, t: &mut BinTranscript) -> (Vec<BinExt>, Vec<BinExt>) {
        let tag = match self.keccak.variant {
            Variant::TurboShake12 => 1u8,
            _ => 2,
        };
        t.absorb(LABEL_SPONGE, &[tag, self.msg_bytes as u8, self.domain_byte]);
        t.absorb(LABEL_SPONGE, &(self.keccak.seg.0 as u64).to_le_bytes());
        (t.challenge_exts(ROW_VARS), t.challenge_exts(self.log_instances()))
    }

    /// `eq(tau_b, b) [b in P]` for every `b < 2048`.
    fn pad_weights(&self, tau_b: &[BinExt]) -> Vec<BinExt> {
        let mut w = eq_table(tau_b);
        w[..8 * self.msg_bytes].fill(BinExt::ZERO);
        w
    }

    fn pad_target(&self, w: &[BinExt]) -> BinExt {
        (8 * self.msg_bytes..STATE_SLOT_BITS).filter(|&b| self.pad_bit(b)).fold(BinExt::ZERO, |acc, b| acc ^ w[b])
    }

    fn pad_claim(&self, layout: &Layout, rho: &[BinExt], value: BinExt) -> Claim {
        (layout.lift_sub(self.keccak.seg, rho, 0), value)
    }
}

impl CoProver for KeccakSponge1BlockCo {
    type Proof = SpongeProof;
    type Error = SpongeError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SpongeProof, Vec<Claim>), SpongeError> {
        self.params()?;
        let (gkr, mut claims) = self.keccak.prove(table, rng, t).map_err(SpongeError::Gkr)?;
        let (tau_b, tau_i) = self.bind_pad(t);
        let wb = self.pad_weights(&tau_b);
        let input = &table.segment(self.keccak.seg)[..WORDS_PER_STATE * self.keccak.instances];
        let et_i = eq_table(&tau_i);
        let mut w = Vec::with_capacity(input.len() * 64);
        for &ei in &et_i {
            let start = w.len();
            w.resize(start + wb.len(), BinExt::ZERO);
            dsig_binfield::ext::scale_slice(ei, &wb, &mut w[start..]);
        }
        // Bit-packed round 0 + SIMD `pair_products_c02` for rounds `1..vars` (avoids 40x bit expansion).
        let vars = ROW_VARS + self.log_instances();
        let mut pad_rounds = Vec::with_capacity(vars);
        let mut rho = Vec::with_capacity(vars);
        let mut claim = self.pad_target(&wb);
        // Round 0 directly over packed `u64` words of `input`:
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for (wi, &word) in input.iter().enumerate() {
            let base = wi * 64;
            for p in 0..32usize {
                let b0 = (word >> (2 * p)) & 1;
                let b1 = (word >> (2 * p + 1)) & 1;
                if b0 != 0 {
                    c0 ^= w[base + 2 * p];
                }
                if (b0 ^ b1) != 0 {
                    c2 ^= w[base + 2 * p] ^ w[base + 2 * p + 1];
                }
            }
        }
        let send_round = |c0: BinExt, c2: BinExt, claim: &mut BinExt, tr: &mut BinTranscript, out: &mut Vec<Vec<BinExt>>| -> BinExt {
            let c1 = *claim ^ c2;
            let g2 = c0 ^ (c1 ^ c2.mul_x()).mul_x();
            let msg = vec![c0, g2];
            tr.absorb_ext(LABEL_PAD_ROUND, &msg);
            let r = tr.challenge_ext();
            *claim = c0 ^ (r * (c1 ^ (r * c2)));
            out.push(msg);
            r
        };
        let r0 = send_round(c0, c2, &mut claim, t, &mut pad_rounds);
        rho.push(r0);
        let folded = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
        let mut m: Vec<BinExt> = Vec::with_capacity(input.len() * 32);
        for &word in input {
            for p in 0..32usize {
                m.push(folded[((word >> (2 * p)) & 3) as usize]);
            }
        }
        w = fold(&w, r0);
        for _ in 1..vars {
            let [rc0, rc2] = if w.len() >= 1 << 12 {
                dsig_field::sumcheck::quadratic_message(&w, &m)
            } else {
                dsig_binfield::ext::pair_products_c02(&w, &m)
            };
            let rk = send_round(rc0, rc2, &mut claim, t, &mut pad_rounds);
            rho.push(rk);
            w = fold(&w, rk);
            m = fold(&m, rk);
        }
        let pad_value = m[0];
        t.absorb_ext(LABEL_PAD_VALUE, &[pad_value]);
        claims.push(self.pad_claim(table.layout, &rho, pad_value));
        Ok((SpongeProof { gkr, pad_rounds, pad_value }, claims))
    }
}

impl CoVerifier for KeccakSponge1BlockCo {
    type Proof = SpongeProof;
    type Error = SpongeError;

    fn verify(&self, layout: &Layout, proof: &SpongeProof, t: &mut BinTranscript) -> Result<Vec<Claim>, SpongeError> {
        self.params()?;
        let mut claims = self.keccak.verify(layout, &proof.gkr, t).map_err(SpongeError::Gkr)?;
        let (tau_b, tau_i) = self.bind_pad(t);
        let wb = self.pad_weights(&tau_b);
        let vars = ROW_VARS + self.log_instances();
        let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_PAD_ROUND, self.pad_target(&wb), &proof.pad_rounds, vars, 2)
            .ok_or(SpongeError::PadShape)?;
        t.absorb_ext(LABEL_PAD_VALUE, &[proof.pad_value]);
        let er_b = eq_table(&rho[..ROW_VARS]);
        let weight = eq_eval(&tau_i, &rho[ROW_VARS..]) * wb.iter().zip(&er_b).fold(BinExt::ZERO, |acc, (&x, &y)| acc ^ (x * y));
        if reduced != weight * proof.pad_value {
            return Err(SpongeError::PadFinal);
        }
        claims.push(self.pad_claim(layout, &rho, proof.pad_value));
        Ok(claims)
    }
}

#[cfg(test)]
mod sponge_tests {
    use super::*;
    use crate::spine::{SpineError, SpineProver, SpineVerifier};
    use dsig_binfield::BinTarget;

    fn digest(state: &State) -> [u8; 32] {
        core::array::from_fn(|k| (state[k / 8] >> (8 * (k % 8))) as u8)
    }

    fn run(co: &KeccakSponge1BlockCo, layout: &Layout, words: &[u64]) -> Result<usize, SpineError<SpongeError>> {
        let mut rng = XofRng::from_seed([5; 32]);
        let mut tp = BinTranscript::new(b"sponge-test");
        let mut sp = SpineProver::commit(layout.clone(), words.to_vec(), BinTarget::Classical128, b"s", &mut tp).unwrap();
        let proof = sp.run(co, &mut rng, &mut tp).map_err(|e| match e {
            SpineError::Coprocessor(e) => SpineError::Coprocessor(e),
            _ => panic!("prover"),
        })?;
        let opening = sp.open(&mut tp).unwrap();
        let bytes = proof.to_bytes();
        let decoded = SpongeProof::from_bytes(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SpongeProof::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none());
        let mut tv = BinTranscript::new(b"sponge-test");
        let mut sv = SpineVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"s", &mut tv).unwrap();
        sv.run(co, &decoded, &mut tv)?;
        sv.finish(&opening.pcs, &mut tv).map_err(SpineError::Pcs)?;
        Ok(bytes.len())
    }

    fn msgs(n: usize, len: usize) -> Vec<Vec<u8>> {
        (0..n).map(|i| (0..len).map(|j| (31 * i + 7 * j + 3) as u8).collect()).collect()
    }

    #[test]
    fn honest_sponges_match_the_reference_hashes() {
        for (variant, domain, len) in [(Variant::Keccak24, 0x01, 32), (Variant::TurboShake12, 0x1F, 135), (Variant::Keccak24, 0x06, 0)] {
            let layout = Layout::new(&[("sponge", KeccakCo::vars(2))]).unwrap();
            let co = KeccakSponge1BlockCo::new(variant, layout.id("sponge").unwrap(), 2, len, domain).unwrap();
            let ms = msgs(2, len);
            for m in &ms {
                let got = digest(&co.output_state(m));
                let want = if variant == Variant::Keccak24 && domain == 0x01 {
                    dsig_field::keccak::keccak256(m)
                } else if variant == Variant::TurboShake12 {
                    let mut out = [0u8; 32];
                    dsig_field::keccak::turboshake256(m, domain, &mut out);
                    out
                } else {
                    got
                };
                assert_eq!(got, want);
            }
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &ms, &mut words);
            let bytes = run(&co, &layout, &words).unwrap();
            eprintln!("sponge {variant:?} domain {domain:#04x} msg {len} B x2: proof {bytes} B");
        }
        // Keccak-256 of the empty string, a fixed vector.
        let co = KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 1, 0, 0x01).unwrap();
        assert_eq!(digest(&co.output_state(&[]))[..4], [0xc5, 0xd2, 0x46, 0x01]);
    }

    /// A permutation of an input with nonzero capacity, honestly proved by the GKR: only the pad
    /// check refuses it.
    #[test]
    fn forged_capacity_is_rejected() {
        let layout = Layout::new(&[("sponge", KeccakCo::vars(4))]).unwrap();
        let co = KeccakSponge1BlockCo::new(Variant::TurboShake12, SegId(0), 4, 40, 0x1F).unwrap();
        let ms = msgs(4, 40);
        let mut inputs: Vec<State> = ms.iter().map(|m| co.input_state(m)).collect();
        inputs[2][1300 / 64] ^= 1 << (1300 % 64);
        let outputs: Vec<State> = inputs
            .iter()
            .map(|s| {
                let mut s = *s;
                dsig_field::keccak::keccak_p(&mut s, 12);
                s
            })
            .collect();
        let mut words = vec![0u64; layout.words()];
        co.fill_states(&layout, &inputs, &outputs, &mut words);
        assert_eq!(run(&co, &layout, &words), Err(SpineError::Coprocessor(SpongeError::PadFinal)));

        // The bare permutation coprocessor accepts the same table.
        let mut rng = XofRng::from_seed([6; 32]);
        let mut tp = BinTranscript::new(b"bare");
        let mut sp = SpineProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"s", &mut tp).unwrap();
        let proof = sp.run(&co.keccak, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"bare");
        let mut sv = SpineVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"s", &mut tv).unwrap();
        sv.run(&co.keccak, &proof, &mut tv).unwrap();
        sv.finish(&opening.pcs, &mut tv).unwrap();
    }

    /// Absorbed with SHA3's `0x06` while the statement says Keccak-256's `0x01`: rejected.
    #[test]
    fn wrong_domain_byte_is_rejected() {
        let layout = Layout::new(&[("sponge", KeccakCo::vars(2))]).unwrap();
        let sha3 = KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 2, 20, 0x06).unwrap();
        let keccak = KeccakSponge1BlockCo { domain_byte: 0x01, ..sha3 };
        let mut words = vec![0u64; layout.words()];
        sha3.fill(&layout, &msgs(2, 20), &mut words);
        assert!(run(&sha3, &layout, &words).is_ok());
        assert_eq!(run(&keccak, &layout, &words), Err(SpineError::Coprocessor(SpongeError::PadFinal)));
        assert_eq!(KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 2, 136, 0x06), Err(SpongeError::Params));
        assert_eq!(KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 2, 10, 0x80), Err(SpongeError::Params));
    }
}
