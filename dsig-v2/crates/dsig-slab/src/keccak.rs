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

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::rng::XofRng;
use dsig_binfield::poly::{eq_eval, eq_table, fold};
use dsig_field::sumcheck::verify_rounds;
use dsig_keccak_gkr::{
    Boundary, ROW_VARS, WORDS_PER_STATE, bind_and_draw_r0, gkr_element_count, prove_with_r0, verify_with_r0,
};
use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, Tx};
use crate::keccak_in_place::{AlgGkrWrap, TxGkrChannel};
pub use dsig_keccak_gkr::{GkrError, GkrField, GkrProof, State, Variant};

use crate::layout::{Layout, SegId};
use crate::slab::{Claim, CoProver, CoVerifier, Bits};
use dsig_binfield::wire::{Reader, Writer};

/// The GKR statement, Lean `PanZk.Zkvm.SemVmLabels.keccakStatement`.
pub const STATEMENT: &[u8] = b"dsig-spine/keccak";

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

    fn lift_claims<V, E: ChallengeField>(&self, layout: &Layout, boundary: Vec<dsig_keccak_gkr::BoundaryClaim<V, E>>) -> Result<Vec<(Vec<E>, V)>, GkrError> {
        boundary
            .into_iter()
            .map(|c| {
                let half = match c.table {
                    Boundary::Input => E::ZERO,
                    Boundary::Output => E::ONE,
                    Boundary::Midpoint => return Err(GkrError::ProofShape),
                };
                let mut point = c.point;
                point.push(half);
                Ok((layout.lift(self.seg, &point), c.value))
            })
            .collect()
    }

    fn claims<E: ChallengeField>(&self, layout: &Layout, proof: &GkrProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, GkrError> {
        if !self.instances.is_power_of_two() || layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        let boundary = dsig_keccak_gkr::verify_in(self.variant, self.instances, STATEMENT, proof, t)?;
        self.lift_claims(layout, boundary)
    }
}

/// Over either challenge field: the GKR is [`dsig_keccak_gkr::prove_in`]'s.
impl<E: GkrField> CoProver<E> for KeccakCo {
    type Proof = GkrProof<E>;
    type Error = GkrError;

    /// Reads the inputs from the segment's `Input` half. The claims are those the verifier
    /// derives, so an `Output` half that is not the permutation of the inputs yields a claim
    /// that is false of the table.
    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(GkrProof<E>, Vec<Claim<E>>), GkrError> {
        if !self.instances.is_power_of_two() || table.layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        if self.variant == Variant::Keccak24Checkpointed {
            return Err(GkrError::ProofShape);
        }
        let words = table.segment(self.seg);
        let inputs: Vec<State> =
            (0..self.instances).map(|i| core::array::from_fn(|lane| words[i * WORDS_PER_STATE + lane])).collect();
        let (boundary, proof) = dsig_keccak_gkr::prove_in::<E>(self.variant, STATEMENT, &inputs, t);
        let claims = self.lift_claims(table.layout, boundary.claims)?;
        Ok((proof, claims))
    }
}

impl<E: GkrField> CoVerifier<E> for KeccakCo {
    type Proof = GkrProof<E>;
    type Error = GkrError;

    fn verify(&self, layout: &Layout, proof: &GkrProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, GkrError> {
        self.claims(layout, proof, t)
    }
}

/// The same relation in either mode. The transparent [`CoProver`] above is unchanged: in the
/// transparent mode this binds, draws and sends exactly what `dsig_keccak_gkr::prove` does.
impl Coprocessor for KeccakCo {
    type Proof = GkrProof;
    type Error = GkrError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: gkr_element_count(self.variant, self.instances.trailing_zeros() as usize),
            products: self.variant.gkr_rounds(),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(GkrProof, Vec<Claim>), GkrError> {
        if !self.instances.is_power_of_two() || table.layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        if self.variant.mixed() {
            return Err(GkrError::ProofShape);
        }
        let log = self.instances.trailing_zeros() as usize;
        let r0 = tx.bind_public_header(|h| {
            h.absorb_small(b"keccak-bin-gkr/params", &[self.variant.tag(), log as u8]);
            h.absorb_header(b"keccak-bin-gkr/statement-boundary", STATEMENT);
            h.draw_challenges(ROW_VARS + log)
        });
        let mut phase = crate::slab::PhaseTimer::start();
        let words = table.segment(self.seg);
        let inputs: Vec<State> =
            (0..self.instances).map(|i| core::array::from_fn(|lane| words[i * WORDS_PER_STATE + lane])).collect();
        let (boundary, proof) = prove_with_r0(self.variant, &inputs, &r0, &mut TxGkrChannel(tx));
        phase.lap("keccak: GKR");
        Ok((proof, self.lift_claims(table.layout, boundary.claims)?))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &GkrProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, GkrError> {
        if !self.instances.is_power_of_two() || layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(GkrError::InstanceCount);
        }
        if self.variant.mixed() {
            return Err(GkrError::ProofShape);
        }
        let r0 = bind_and_draw_r0(self.variant, self.instances, STATEMENT, t)?;
        let boundary = verify_with_r0(self.variant, self.instances, &r0, proof, &mut AlgGkrWrap(a), t)?;
        self.lift_claims(layout, boundary)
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
/// (`ROW_VARS + log2 instances` rounds, the instance variables first) reduces the rest to one
/// claim on it. Binding the instances first, the prover's tables are `F(i) = sum_b w(b)
/// Input_i[b]` (`instances` elements) and then the `Input` half folded at the instance point
/// (2048 elements): the weight table `eq(tau_i, i) w(b)` is never formed. The verifier's weight
/// is `eq(tau_i, rho_i) sum_{b in P} eq(tau_b, b) eq(rho_b, b)`: `O(2048 + log instances)`,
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
pub struct SpongeProof<E: ChallengeField = BinExt> {
    pub gkr: GkrProof<E>,
    pub pad_rounds: Vec<Vec<E>>,
    /// `Input~(rho)`.
    pub pad_value: E,
}

impl<E: ChallengeField> SpongeProof<E> {
    /// `u32_le(len) gkr pad_rounds pad_value`, the GKR as [`GkrProof::to_bytes`], the rest in the
    /// encoding of [`dsig_binfield::wire`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let gkr = self.gkr.to_bytes();
        let mut w = Writer::new();
        w.count(gkr.len());
        w.part(&gkr);
        w.rounds(&self.pad_rounds);
        w.ext(self.pad_value);
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`SpongeProof::from_bytes`] is its form at
    /// `GF(2^320)`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let len = r.count()?;
        let gkr = GkrProof::decode(r.part(len)?)?;
        let pad_rounds = r.field_rounds()?;
        let pad_value = r.field()?;
        r.finish()?;
        Some(Self { gkr, pad_rounds, pad_value })
    }
}

impl SpongeProof {
    /// [`SpongeProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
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

    /// The shape a transparent verifier of this sponge reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentHash.parseSponge` takes: the layout's `bit_vars`, the segment's
    /// index (which `bind_pad` absorbs), its `vars` and `sel = offset >> vars` (the bits
    /// [`Layout::lift`] appends), the variant's tag ([`Variant::tag`]), `msg_bytes` and the domain
    /// byte. The instances are `2^(vars - ROW_VARS - 1)`.
    pub fn transparent_shape(&self, layout: &Layout) -> Vec<u64> {
        let s = &layout.segments()[self.keccak.seg.0];
        vec![
            layout.bit_vars() as u64,
            self.keccak.seg.0 as u64,
            s.vars as u64,
            (s.offset >> s.vars) as u64,
            u64::from(self.keccak.variant.tag()),
            self.msg_bytes as u64,
            u64::from(self.domain_byte),
        ]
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
        // One permutation per instance for its output: in parallel.
        let inputs: Vec<State> = dsig_field::par::map_range(msgs.len(), 64, |i| self.input_state(&msgs[i]));
        let outputs: Vec<State> = dsig_field::par::map_range(msgs.len(), 64, |i| self.output_state(&msgs[i]));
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

    fn bind_pad<E: ChallengeField>(&self, t: &mut BinTranscript) -> (Vec<E>, Vec<E>) {
        let tag = match self.keccak.variant {
            Variant::TurboShake12 => 1u8,
            _ => 2,
        };
        t.absorb_small(LABEL_SPONGE, &[tag, self.msg_bytes as u8, self.domain_byte]);
        t.absorb_word(LABEL_SPONGE, self.keccak.seg.0 as u64);
        (t.challenge_fields(ROW_VARS), t.challenge_fields(self.log_instances()))
    }

    /// `eq(tau_b, b) [b in P]` for every `b < 2048`.
    fn pad_weights<E: ChallengeField>(&self, tau_b: &[E]) -> Vec<E> {
        let mut w = eq_table(tau_b);
        w[..8 * self.msg_bytes].fill(E::ZERO);
        w
    }

    fn pad_target<E: ChallengeField>(&self, w: &[E]) -> E {
        (8 * self.msg_bytes..STATE_SLOT_BITS).filter(|&b| self.pad_bit(b)).fold(E::ZERO, |acc, b| acc ^ w[b])
    }

    fn pad_claim<E: ChallengeField>(&self, layout: &Layout, rho: &[E], value: E) -> Claim<E> {
        (layout.lift_sub(self.keccak.seg, rho, 0), value)
    }
}

/// Over either challenge field, as [`KeccakCo`]'s.
impl<E: GkrField> CoProver<E> for KeccakSponge1BlockCo {
    type Proof = SpongeProof<E>;
    type Error = SpongeError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SpongeProof<E>, Vec<Claim<E>>), SpongeError> {
        self.params()?;
        let (gkr, mut claims): (GkrProof<E>, Vec<Claim<E>>) = self.keccak.prove(table, rng, t).map_err(SpongeError::Gkr)?;
        let (tau_b, tau_i) = self.bind_pad(t);
        let wb = self.pad_weights(&tau_b);
        let input = &table.segment(self.keccak.seg)[..WORDS_PER_STATE * self.keccak.instances];
        let first = 8 * self.msg_bytes;
        // `F(i) = sum_{b >= first} w(b) Input_i[b]`, over the set bits of each instance's input.
        let mut f: Vec<E> = dsig_field::par::map_range(self.keccak.instances, 64, |i| {
            let words = &input[i * WORDS_PER_STATE..(i + 1) * WORDS_PER_STATE];
            let mut acc = E::ZERO;
            for (k, &word) in words.iter().enumerate() {
                let lo = 64 * k;
                let mut v = if lo + 64 <= first { 0 } else if lo >= first { word } else { word & !((1u64 << (first - lo)) - 1) };
                while v != 0 {
                    acc ^= wb[lo + v.trailing_zeros() as usize];
                    v &= v - 1;
                }
            }
            acc
        });
        let mut e = eq_table(&tau_i);
        let log_n = self.log_instances();
        let mut pad_rounds = Vec::with_capacity(ROW_VARS + log_n);
        let mut rho_i = Vec::with_capacity(log_n);
        let mut claim = self.pad_target(&wb);
        let send_round = |c0: E, c2: E, claim: &mut E, tr: &mut BinTranscript, out: &mut Vec<Vec<E>>| -> E {
            let c1 = *claim ^ c2;
            let g2 = c0 ^ (c1 ^ c2.mul_x()).mul_x();
            let msg = vec![c0, g2];
            tr.absorb_ext(LABEL_PAD_ROUND, &msg);
            let r: E = tr.challenge_field();
            *claim = c0 ^ (r * (c1 ^ (r * c2)));
            out.push(msg);
            r
        };
        // The instance variables, on `eq(tau_i, i)` and `F`.
        for _ in 0..log_n {
            let [c0, c2] = dsig_binfield::ext::pair_products_c02(&e, &f);
            let r = send_round(c0, c2, &mut claim, t, &mut pad_rounds);
            rho_i.push(r);
            e = fold(&e, r);
            f = fold(&f, r);
        }
        // The positions, on `eq(tau_i, rho_i) w(b)` and `Input~(rho_i, b)`.
        let eq_i = eq_table(&rho_i);
        let mut m = vec![E::ZERO; STATE_SLOT_BITS];
        dsig_field::par::for_each_aligned_chunk_mut(&mut m, 64, 4, |off, chunk| {
            let (k0, k1) = (off / 64, (off + chunk.len()) / 64);
            for (i, &ei) in eq_i.iter().enumerate() {
                for k in k0..k1 {
                    let mut v = input[i * WORDS_PER_STATE + k];
                    while v != 0 {
                        chunk[64 * k + v.trailing_zeros() as usize - off] ^= ei;
                        v &= v - 1;
                    }
                }
            }
        });
        let mut w = vec![E::ZERO; STATE_SLOT_BITS];
        dsig_binfield::ext::scale_slice(e[0], &wb, &mut w);
        let mut rho = Vec::with_capacity(ROW_VARS + log_n);
        for _ in 0..ROW_VARS {
            let [c0, c2] = dsig_binfield::ext::pair_products_c02(&w, &m);
            let r = send_round(c0, c2, &mut claim, t, &mut pad_rounds);
            rho.push(r);
            w = fold(&w, r);
            m = fold(&m, r);
        }
        rho.extend_from_slice(&rho_i);
        let pad_value = m[0];
        t.absorb_ext(LABEL_PAD_VALUE, &[pad_value]);
        claims.push(self.pad_claim(table.layout, &rho, pad_value));
        Ok((SpongeProof { gkr, pad_rounds, pad_value }, claims))
    }
}

impl<E: GkrField> CoVerifier<E> for KeccakSponge1BlockCo {
    type Proof = SpongeProof<E>;
    type Error = SpongeError;

    fn verify(&self, layout: &Layout, proof: &SpongeProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, SpongeError> {
        self.params()?;
        let mut claims: Vec<Claim<E>> = self.keccak.verify(layout, &proof.gkr, t).map_err(SpongeError::Gkr)?;
        let (tau_b, tau_i) = self.bind_pad(t);
        let wb = self.pad_weights(&tau_b);
        let vars = ROW_VARS + self.log_instances();
        let (bound, reduced) = verify_rounds(t, LABEL_PAD_ROUND, self.pad_target(&wb), &proof.pad_rounds, vars, 2)
            .ok_or(SpongeError::PadShape)?;
        t.absorb_ext(LABEL_PAD_VALUE, &[proof.pad_value]);
        // Bound instances first, then positions; the claim's point is positions first.
        let (rho_i, rho_b) = bound.split_at(self.log_instances());
        let rho: Vec<E> = rho_b.iter().chain(rho_i).copied().collect();
        let er_b = eq_table(rho_b);
        let weight = eq_eval(&tau_i, rho_i) * wb.iter().zip(&er_b).fold(E::ZERO, |acc, (&x, &y)| acc ^ (x * y));
        if reduced != weight * proof.pad_value {
            return Err(SpongeError::PadFinal);
        }
        claims.push(self.pad_claim(layout, &rho, proof.pad_value));
        Ok(claims)
    }
}

// ------------------------------------------------------------------------------------------------
// Compact I/O-only one-block 64-byte -> 32-byte sponge (12 committed words/instance, no pad sumcheck)
// ------------------------------------------------------------------------------------------------

/// Message words committed per instance in [`KeccakSpongeIoCo`] (64 bytes, words `0..8`).
pub const IO_IN_WORDS: usize = 8;
/// Digest words committed per instance in [`KeccakSpongeIoCo`] (32 bytes, words `8..12`).
pub const IO_OUT_WORDS: usize = 4;
/// Logical words per instance slot in [`KeccakSpongeIoCo`] (`16 = 2^4`; words `12..16` are zero).
pub const IO_SLOT_WORDS: usize = 16;
/// Index variables of one [`KeccakSpongeIoCo`] instance slot (`6` bit-in-word + `4` word-in-slot).
pub const IO_SLOT_VARS: usize = 10;
/// Row variables of the 4-word output digest (`6` bit-in-word + `2` digest-word).
const IO_OUT_ROW_VARS: usize = 8;

const LABEL_IO_PARAMS: &[u8] = b"dsig-spine/keccak-io/params";
const LABEL_IO_SEG: &[u8] = b"dsig-spine/keccak-io/seg";
const LABEL_IO_IN_VAL: &[u8] = b"dsig-spine/keccak-io/in-val";

/// `instances` one-block 64-byte -> 32-byte Keccak sponges storing only I/O words in the segment:
/// each instance occupies a 16-word slot (`IO_SLOT_VARS = 10` variables) with the 8 message words
/// in `0..8`, the 4 digest words in `8..12`, and zeros in `12..16` (omitted when tiled with
/// `Axis::zero(4, 12)` — 768 committed bits per permutation instead of 3,200).
///
/// **Relation and soundness (`Dsig.Piop.KeccakSpongeIoSound.keccakSpongeIo_sound`).**
/// Define the virtual 1600-bit padded input state `inT[i]` of instance `i` by taking bits
/// `0..512` from words `0..8` of slot `i` and bits `512..1600` as the public sponge padding
/// (`domain_byte` at byte 64, `0x80` at byte 135, zero capacity). The GKR starts at
/// `r0 = (r_out_row[0..8], 0, 0, 0, r_inst)` so `top` evaluates only the first 4 output words
/// (`256` bits), matching `Seg~(r_out_row, 0, 1, r_inst)`. At the GKR bottom point
/// `in_pt = (r_b[0..6], r_w[0..5], r_i)`, the virtual input MLE satisfies the exact identity
///
/// ```text
/// inT~(in_pt) = (1 + r_w[3]) (1 + r_w[4]) Seg~(r_b, r_w[0..3], 0, r_i) + pad_eval(domain_byte, r_b, r_w)
/// ```
///
/// for every `(r_b, r_w, r_i)`, with no pad sum-check and no extra soundness error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakSpongeIoCo {
    pub variant: Variant,
    pub seg: SegId,
    pub instances: usize,
    pub domain_byte: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpongeIoProof<E: ChallengeField = BinExt> {
    pub gkr: GkrProof<E>,
    /// `Seg~(in_pt[0..9], 0, in_pt[11..])`: the committed 8-word input prefix evaluated at the GKR bottom point.
    pub input_val: E,
}

impl<E: ChallengeField> SpongeIoProof<E> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let gkr = self.gkr.to_bytes();
        let mut w = Writer::new();
        w.count(gkr.len());
        w.part(&gkr);
        w.ext(self.input_val);
        w.finish()
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let len = r.count()?;
        let gkr = GkrProof::decode(r.part(len)?)?;
        let input_val = r.field()?;
        r.finish()?;
        Some(Self { gkr, input_val })
    }
}

impl SpongeIoProof {
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

impl KeccakSpongeIoCo {
    /// Logical variables of one instance slot (`10`, i.e., `16` words of `64` bits).
    pub const SLOT_VARS: usize = IO_SLOT_VARS;

    /// Variables of the segment for `instances` (a power of two) permutations: `10 + log2(instances)`.
    pub fn vars(instances: usize) -> usize {
        IO_SLOT_VARS + instances.trailing_zeros() as usize
    }

    pub fn new(variant: Variant, seg: SegId, instances: usize, domain_byte: u8) -> Result<Self, SpongeError> {
        let co = Self { variant, seg, instances, domain_byte };
        co.params()?;
        Ok(co)
    }

    fn params(&self) -> Result<(), SpongeError> {
        let ok = (0x01..=0x7F).contains(&self.domain_byte)
            && self.instances.is_power_of_two()
            && self.variant != Variant::Keccak24Checkpointed;
        if ok { Ok(()) } else { Err(SpongeError::Params) }
    }

    fn check_layout(&self, layout: &Layout) -> Result<(), SpongeError> {
        self.params()?;
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != Self::vars(self.instances)) {
            return Err(SpongeError::Params);
        }
        Ok(())
    }

    fn rounds(&self) -> usize {
        match self.variant {
            Variant::TurboShake12 => 12,
            _ => 24,
        }
    }

    fn log_instances(&self) -> usize {
        self.instances.trailing_zeros() as usize
    }

    /// Shape parameters read by `PanZk.Zkvm.TransparentHash.parseSpongeIo`:
    /// `bit_vars seg_index seg_vars seg_sel variant_tag domain_byte`.
    pub fn transparent_shape(&self, layout: &Layout) -> Vec<u64> {
        let s = &layout.segments()[self.seg.0];
        vec![
            layout.bit_vars() as u64,
            self.seg.0 as u64,
            s.vars as u64,
            (s.offset >> s.vars) as u64,
            u64::from(self.variant.tag()),
            u64::from(self.domain_byte),
        ]
    }

    /// Full 25-word Keccak input state for an 8-word (64-byte) message under `self.domain_byte`.
    pub fn input_state(&self, msg: &[u64; IO_IN_WORDS]) -> State {
        let mut s: State = [0; 25];
        s[..IO_IN_WORDS].copy_from_slice(msg);
        s[8] = u64::from(self.domain_byte);
        s[16] = 1u64 << 63;
        s
    }

    /// 4-word (32-byte) digest of an 8-word message under `self.variant` and `self.domain_byte`.
    pub fn digest_words(&self, msg: &[u64; IO_IN_WORDS]) -> [u64; IO_OUT_WORDS] {
        let mut s = self.input_state(msg);
        dsig_field::keccak::keccak_p(&mut s, self.rounds());
        [s[0], s[1], s[2], s[3]]
    }

    /// Populate `self.seg` with `[msg[0..8], digest[0..4], 0, 0, 0, 0]` per instance.
    pub fn fill(&self, layout: &Layout, msgs: &[[u64; IO_IN_WORDS]], words: &mut [u64]) {
        assert_eq!(msgs.len(), self.instances);
        let seg_words = &mut words[layout.word_range(self.seg)];
        let (slots, tail) = seg_words.as_chunks_mut::<IO_SLOT_WORDS>();
        assert!(tail.is_empty() && slots.len() == self.instances);
        dsig_field::par::for_each_chunk_mut(slots, 64, |first, chunk| {
            for (k, slot) in chunk.iter_mut().enumerate() {
                let msg = &msgs[first + k];
                slot[..IO_IN_WORDS].copy_from_slice(msg);
                let out = self.digest_words(msg);
                slot[IO_IN_WORDS..IO_IN_WORDS + IO_OUT_WORDS].copy_from_slice(&out);
                slot[IO_IN_WORDS + IO_OUT_WORDS..].fill(0);
            }
        });
    }

    /// Evaluate `sum_{512 <= b < 1600, pad(b) = 1} eq(row_pt, b)` for a 64-byte message with
    /// `domain_byte` at byte 64 (word 8, bits `0..7`) and `0x80` at byte 135 (word 16, bit 63).
    pub fn pad_eval<E: ChallengeField>(domain_byte: u8, row_pt: &[E]) -> E {
        debug_assert_eq!(row_pt.len(), ROW_VARS);
        let r_b = &row_pt[..6];
        let r_w = &row_pt[6..ROW_VARS];
        let w_low0 = (E::ONE ^ r_w[0]) * (E::ONE ^ r_w[1]) * (E::ONE ^ r_w[2]);
        let eq_w8 = w_low0 * r_w[3] * (E::ONE ^ r_w[4]);
        let b_hi0 = (E::ONE ^ r_b[3]) * (E::ONE ^ r_b[4]) * (E::ONE ^ r_b[5]);
        let eq_b3 = eq_table(&r_b[..3]);
        let dom_sum = (0..8).filter(|&k| (domain_byte >> k) & 1 == 1).fold(E::ZERO, |acc, k| acc ^ eq_b3[k]);
        let term_dom = eq_w8 * b_hi0 * dom_sum;
        let eq_w16 = w_low0 * (E::ONE ^ r_w[3]) * r_w[4];
        let eq_b63 = r_b[0] * r_b[1] * r_b[2] * r_b[3] * r_b[4] * r_b[5];
        term_dom ^ (eq_w16 * eq_b63)
    }

    fn bind_and_draw_r0<E: ChallengeField>(&self, t: &mut BinTranscript) -> (Vec<E>, Vec<E>, Vec<E>) {
        let log = self.log_instances();
        t.absorb_small(LABEL_IO_PARAMS, &[self.variant.tag(), log as u8, self.domain_byte]);
        t.absorb_word(LABEL_IO_SEG, self.seg.0 as u64);
        let r_out_row: Vec<E> = t.challenge_fields(IO_OUT_ROW_VARS);
        let r_inst: Vec<E> = t.challenge_fields(log);
        let mut r0 = Vec::with_capacity(ROW_VARS + log);
        r0.extend_from_slice(&r_out_row);
        r0.extend_from_slice(&[E::ZERO, E::ZERO, E::ZERO]);
        r0.extend_from_slice(&r_inst);
        (r_out_row, r_inst, r0)
    }

    fn lift_io_claims<E: ChallengeField>(
        &self,
        layout: &Layout,
        r_out_row: &[E],
        r_inst: &[E],
        out_val: E,
        in_pt: &[E],
        input_val: E,
    ) -> Vec<Claim<E>> {
        let log = self.log_instances();
        let mut out_pt = Vec::with_capacity(IO_SLOT_VARS + log);
        out_pt.extend_from_slice(r_out_row);
        out_pt.push(E::ZERO);
        out_pt.push(E::ONE);
        out_pt.extend_from_slice(r_inst);

        let mut in_seg_pt = Vec::with_capacity(IO_SLOT_VARS + log);
        in_seg_pt.extend_from_slice(&in_pt[..9]);
        in_seg_pt.push(E::ZERO);
        in_seg_pt.extend_from_slice(&in_pt[ROW_VARS..]);

        vec![(layout.lift(self.seg, &out_pt), out_val), (layout.lift(self.seg, &in_seg_pt), input_val)]
    }

    /// Direct MLE of the 8-word input prefix `words[i*16..i*16+8]` at `(r_b[0..6], r_w[0..3], r_i)`
    /// (used only in the negligible `< 2^-191` event where `r_w[3] = 1` or `r_w[4] = 1`).
    fn eval_input_prefix<E: ChallengeField>(&self, seg_words: &[u64], in_pt: &[E]) -> E {
        let eq_b = eq_table(&in_pt[..6]);
        let eq_w = eq_table(&in_pt[6..9]);
        let eq_i = eq_table(&in_pt[ROW_VARS..]);
        let mut acc = E::ZERO;
        for (i, &ei) in eq_i.iter().enumerate() {
            let slot = &seg_words[i * IO_SLOT_WORDS..i * IO_SLOT_WORDS + IO_IN_WORDS];
            let mut inst_acc = E::ZERO;
            for (w, &word) in slot.iter().enumerate() {
                let mut v = word;
                let mut w_acc = E::ZERO;
                while v != 0 {
                    w_acc ^= eq_b[v.trailing_zeros() as usize];
                    v &= v - 1;
                }
                inst_acc ^= eq_w[w] * w_acc;
            }
            acc ^= ei * inst_acc;
        }
        acc
    }
}

impl<E: GkrField> CoProver<E> for KeccakSpongeIoCo {
    type Proof = SpongeIoProof<E>;
    type Error = SpongeError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SpongeIoProof<E>, Vec<Claim<E>>), SpongeError> {
        self.check_layout(table.layout)?;
        let (r_out_row, r_inst, r0) = self.bind_and_draw_r0::<E>(t);
        let seg_words = table.segment(self.seg);
        let inputs: Vec<State> = dsig_field::par::map_range(self.instances, 64, |i| {
            let mut s: State = [0; 25];
            s[..IO_IN_WORDS].copy_from_slice(&seg_words[i * IO_SLOT_WORDS..i * IO_SLOT_WORDS + IO_IN_WORDS]);
            s[8] = u64::from(self.domain_byte);
            s[16] = 1u64 << 63;
            s
        });
        let (boundary, gkr) = prove_with_r0(self.variant, &inputs, &r0, t);
        let out_val = boundary.claims[0].value;
        let in_pt = &boundary.claims[1].point;
        let in_val = boundary.claims[1].value;
        let denom = (E::ONE ^ in_pt[9]) * (E::ONE ^ in_pt[10]);
        let pad = Self::pad_eval(self.domain_byte, &in_pt[..ROW_VARS]);
        let input_val = if denom != E::ZERO {
            (in_val ^ pad) * dsig_field::Field::inverse(denom)
        } else {
            self.eval_input_prefix(seg_words, in_pt)
        };
        t.absorb_ext(LABEL_IO_IN_VAL, &[input_val]);
        let claims = self.lift_io_claims(table.layout, &r_out_row, &r_inst, out_val, in_pt, input_val);
        Ok((SpongeIoProof { gkr, input_val }, claims))
    }
}

impl<E: GkrField> CoVerifier<E> for KeccakSpongeIoCo {
    type Proof = SpongeIoProof<E>;
    type Error = SpongeError;

    fn verify(&self, layout: &Layout, proof: &SpongeIoProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, SpongeError> {
        self.check_layout(layout)?;
        let (r_out_row, r_inst, r0) = self.bind_and_draw_r0::<E>(t);
        let boundary = verify_with_r0(self.variant, self.instances, &r0, &proof.gkr, &mut AlgGkrWrap(&mut Plain), t)
            .map_err(SpongeError::Gkr)?;
        t.absorb_ext(LABEL_IO_IN_VAL, &[proof.input_val]);
        let out_val = boundary[0].value;
        let in_pt = &boundary[1].point;
        let in_val = boundary[1].value;
        let denom = (E::ONE ^ in_pt[9]) * (E::ONE ^ in_pt[10]);
        let pad = Self::pad_eval(self.domain_byte, &in_pt[..ROW_VARS]);
        if in_val != (denom * proof.input_val) ^ pad {
            return Err(SpongeError::PadFinal);
        }
        Ok(self.lift_io_claims(layout, &r_out_row, &r_inst, out_val, in_pt, proof.input_val))
    }
}

#[cfg(test)]
mod hidden_tests {
    use super::*;
    use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinZkProfile;

    fn table(instances: usize) -> (Layout, KeccakCo, Vec<u64>) {
        table_from(instances, 0)
    }

    // `instances` permutations whose inputs depend on `salt`, outputs beside them.
    fn table_from(instances: usize, salt: u64) -> (Layout, KeccakCo, Vec<u64>) {
        let layout = Layout::new(&[("k", KeccakCo::vars(instances))]).unwrap();
        let seg = layout.id("k").unwrap();
        let co = KeccakCo { variant: Variant::TurboShake12, seg, instances };
        let mut words = vec![0; layout.words()];
        let range = layout.word_range(seg);
        let half = range.len() / 2;
        for i in 0..instances {
            let mut state: State =
                core::array::from_fn(|j| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ j as u64 ^ salt.rotate_left(j as u32));
            words[range.start + i * WORDS_PER_STATE..][..25].copy_from_slice(&state);
            dsig_field::keccak::keccak_p12(&mut state);
            words[range.start + half + i * WORDS_PER_STATE..][..25].copy_from_slice(&state);
        }
        (layout, co, words)
    }

    // The transparent mode of the hidden implementation sends exactly the
    // bytes of the transparent prover.
    #[test]
    fn plain_mode_matches_the_transparent_prover() {
        let (layout, co, words) = table(4);
        let bits = Bits { layout: &layout, words: &words };
        let mut rng = XofRng::from_seed([1; 32]);
        let mut a = BinTranscript::new(b"keccak-modes");
        let mut b = a.clone();
        let (pa, ca) = CoProver::prove(&co, &bits, &mut rng, &mut a).unwrap();
        let (pb, cb) = co.prove_in(&bits, &mut rng, &mut Tx::plain(&mut b)).unwrap();
        assert_eq!(pa.to_bytes(), pb.to_bytes());
        assert_eq!(ca, cb);
        assert_eq!(a.challenge_ext(), b.challenge_ext());
    }

    fn hidden(words: &[u64], layout: &Layout, co: &KeccakCo, seed: u8) -> Result<(), String> {
        let shapes = vec![co.hidden_shape(layout).mask_shape()];
        let mut rng = XofRng::from_seed([seed; 32]);
        for _ in 0..16 {
            let mut t = BinTranscript::new(b"keccak-hidden");
            let mut p = ZkSlabProver::commit_uniform(layout.clone(), words, &shapes, b"stmt", BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                .map_err(|e| format!("{e:?}"))?;
            let proof = p.run_hidden(co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
            let opening = match p.open_uniform(&mut t) {
                Ok(o) => o,
                Err(ZkSlabError::GeneralPosition) => continue,
                Err(e) => return Err(format!("{e:?}")),
            };
            let mut t = BinTranscript::new(b"keccak-hidden");
            let mut v = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t)
                .map_err(|e| format!("{e:?}"))?;
            v.run_hidden(co, &proof, &mut t).map_err(|e| format!("{e:?}"))?;
            return v.finish_uniform(&opening, &mut t).map_err(|e| format!("{e:?}"));
        }
        Err("general position retries exhausted".into())
    }

    // The field elements of a proof in the order the prover sends them: the top, each layer's
    // product, pack rounds, position rounds and values, the input reduction's rounds, the
    // boundary below (`dsig_keccak_gkr::prove_with_r0`).
    fn sent_in_order(p: &GkrProof) -> Vec<BinExt> {
        let mut out = p.top().to_vec();
        for l in p.layers() {
            out.extend(l.product.iter().chain(&l.packs).chain(&l.positions).chain(&l.values));
        }
        out.extend(p.bottom());
        out.extend(p.below());
        out
    }

    // The hiding run of the Keccak permutations shows one view for two tables: the second
    // table's pads are the first's shifted (`PanZk.Zkvm.CycleSeal.sealed_view_hiding`'s `clear`
    // for `KeccakCo`, `Dsig.Crypto.HiddenAlgebra.view_shift`).
    #[test]
    fn two_tables_show_one_view() {
        let (layout, co, wa) = table_from(4, 0);
        let (_, _, wb) = table_from(4, 0x5bd1_e995);
        crate::hidden::harness::one_view_two_witnesses(&layout, &co, &wa, &wb, &sent_in_order);
    }

    #[test]
    fn hidden_mode_proves_the_permutation_relation() {
        let (layout, co, mut words) = table(4);
        hidden(&words, &layout, &co, 7).unwrap();
        // An output word that is not the permutation of its input.
        let at = layout.word_range(co.seg).start + layout.word_range(co.seg).len() / 2 + WORDS_PER_STATE + 3;
        words[at] ^= 1;
        assert!(hidden(&words, &layout, &co, 7).is_err());
    }
}

#[cfg(test)]
mod sponge_tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    fn digest(state: &State) -> [u8; 32] {
        core::array::from_fn(|k| (state[k / 8] >> (8 * (k % 8))) as u8)
    }

    fn run(co: &KeccakSponge1BlockCo, layout: &Layout, words: &[u64]) -> Result<usize, SlabError<SpongeError>> {
        run_in::<BinExt>(co, layout, words)
    }

    /// Prove and verify `co` on `words` over the challenge field `E`, the opening with it; the
    /// proof's bytes.
    fn run_in<E: GkrField + crate::intmul::MulField>(co: &KeccakSponge1BlockCo, layout: &Layout, words: &[u64]) -> Result<usize, SlabError<SpongeError>> {
        let mut rng = XofRng::from_seed([5; 32]);
        let mut tp = BinTranscript::new(b"sponge-test");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp).unwrap().over::<E>();
        let proof: SpongeProof<E> = sp.run(co, &mut rng, &mut tp).map_err(|e| match e {
            SlabError::Coprocessor(e) => SlabError::Coprocessor(e),
            _ => panic!("prover"),
        })?;
        let opening = sp.open(&mut tp).unwrap();
        let bytes = proof.to_bytes();
        let decoded = SpongeProof::<E>::decode(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SpongeProof::<E>::decode(&[bytes.as_slice(), &[0]].concat()).is_none());
        let opening = crate::slab::SlabOpening::<E>::decode(&opening.to_bytes()).expect("the opening decodes");
        let mut tv = BinTranscript::new(b"sponge-test");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv).unwrap().over::<E>();
        sv.run(co, &decoded, &mut tv)?;
        sv.finish(&opening, &mut tv).map_err(SlabError::from)?;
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
        assert_eq!(run(&co, &layout, &words), Err(SlabError::Coprocessor(SpongeError::PadFinal)));

        // The bare permutation coprocessor accepts the same table.
        let mut rng = XofRng::from_seed([6; 32]);
        let mut tp = BinTranscript::new(b"bare");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp).unwrap();
        let proof = sp.run(&co.keccak, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"bare");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv).unwrap();
        sv.run(&co.keccak, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();
    }

    /// Many instances: honest sponges pass, and one wrong padding or capacity bit in any one
    /// instance (the pad check binds the instance variables first) is refused.
    #[test]
    fn a_wrong_bit_in_one_of_many_instances_is_rejected() {
        let n = 64;
        let layout = Layout::new(&[("sponge", KeccakCo::vars(n))]).unwrap();
        let co = KeccakSponge1BlockCo::new(Variant::TurboShake12, SegId(0), n, 64, 0x1F).unwrap();
        let ms = msgs(n, 64);
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &ms, &mut words);
        assert!(run(&co, &layout, &words).is_ok());
        for (inst, bit) in [(0usize, 8 * 64), (37, 1087), (63, 1599), (21, 1300)] {
            let mut inputs: Vec<State> = ms.iter().map(|m| co.input_state(m)).collect();
            inputs[inst][bit / 64] ^= 1 << (bit % 64);
            let outputs: Vec<State> = inputs
                .iter()
                .map(|s| {
                    let mut s = *s;
                    dsig_field::keccak::keccak_p(&mut s, 12);
                    s
                })
                .collect();
            let mut forged = vec![0u64; layout.words()];
            co.fill_states(&layout, &inputs, &outputs, &mut forged);
            assert_eq!(run(&co, &layout, &forged), Err(SlabError::Coprocessor(SpongeError::PadFinal)), "instance {inst} bit {bit}");
        }
    }

    /// The sponge over `GF(2^192)` as over `GF(2^320)`, the claim batch and the opening with it:
    /// honest sponges of each variant pass; a wrong capacity bit in one instance, another domain
    /// byte and an output that is not the permutation are refused. The proof at three words an
    /// element is shorter.
    #[test]
    fn the_sponge_runs_over_192_bits_as_over_320() {
        use dsig_binfield::BinExt192;
        for (variant, domain, len, n) in [(Variant::Keccak24, 0x01, 32, 2), (Variant::TurboShake12, 0x1F, 135, 64), (Variant::Keccak24, 0x06, 0, 1), (Variant::TurboShake12, 0x1F, 64, 512)] {
            let layout = Layout::new(&[("sponge", KeccakCo::vars(n))]).unwrap();
            let co = KeccakSponge1BlockCo::new(variant, SegId(0), n, len, domain).unwrap();
            let ms = msgs(n, len);
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &ms, &mut words);
            let (wide, narrow) = (run_in::<BinExt>(&co, &layout, &words).unwrap(), run_in::<BinExt192>(&co, &layout, &words).unwrap());
            assert!(narrow < wide && 5 * narrow > 3 * wide, "{variant:?} x{n}: {narrow} against {wide}");
            // A capacity bit of the last instance.
            let rounds = if variant == Variant::TurboShake12 { 12 } else { 24 };
            let mut inputs: Vec<State> = ms.iter().map(|m| co.input_state(m)).collect();
            inputs[n - 1][1300 / 64] ^= 1 << (1300 % 64);
            let outputs: Vec<State> = inputs
                .iter()
                .map(|s| {
                    let mut s = *s;
                    dsig_field::keccak::keccak_p(&mut s, rounds);
                    s
                })
                .collect();
            let mut forged = vec![0u64; layout.words()];
            co.fill_states(&layout, &inputs, &outputs, &mut forged);
            assert_eq!(run_in::<BinExt192>(&co, &layout, &forged), Err(SlabError::Coprocessor(SpongeError::PadFinal)), "{variant:?} x{n}: capacity");
            // Another domain byte.
            let other = KeccakSponge1BlockCo { domain_byte: domain ^ 0x08, ..co };
            assert_eq!(run_in::<BinExt192>(&other, &layout, &words), Err(SlabError::Coprocessor(SpongeError::PadFinal)), "{variant:?} x{n}: domain");
            // An output word that is not the permutation's: the opening refuses the claim on it.
            let mut wrong = words.clone();
            let range = layout.word_range(SegId(0));
            wrong[range.start + range.len() / 2 + 3] ^= 1 << 9;
            assert!(run_in::<BinExt192>(&co, &layout, &wrong).is_err(), "{variant:?} x{n}: output");
        }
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
        assert_eq!(run(&keccak, &layout, &words), Err(SlabError::Coprocessor(SpongeError::PadFinal)));
        assert_eq!(KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 2, 136, 0x06), Err(SpongeError::Params));
        assert_eq!(KeccakSponge1BlockCo::new(Variant::Keccak24, SegId(0), 2, 10, 0x80), Err(SpongeError::Params));
    }
}

#[cfg(test)]
mod sponge_io_tests {
    use super::*;
    use crate::layout::Axis;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::{BinExt192, BinTarget};

    fn run_in<E: GkrField + crate::intmul::MulField>(
        co: &KeccakSpongeIoCo,
        layout: &Layout,
        words: &[u64],
    ) -> Result<usize, SlabError<SpongeError>> {
        let mut rng = XofRng::from_seed([9; 32]);
        let mut tp = BinTranscript::new(b"sponge-io-test");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp)
            .unwrap()
            .over::<E>();
        let proof: SpongeIoProof<E> = sp.run(co, &mut rng, &mut tp).map_err(|e| match e {
            SlabError::Coprocessor(e) => SlabError::Coprocessor(e),
            _ => panic!("prover"),
        })?;
        let opening = sp.open(&mut tp).unwrap();
        let bytes = proof.to_bytes();
        let decoded = SpongeIoProof::<E>::decode(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SpongeIoProof::<E>::decode(&[bytes.as_slice(), &[0]].concat()).is_none());
        let opening = crate::slab::SlabOpening::<E>::decode(&opening.to_bytes()).expect("opening decodes");
        let mut tv = BinTranscript::new(b"sponge-io-test");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv)
            .unwrap()
            .over::<E>();
        sv.run(co, &decoded, &mut tv)?;
        sv.finish(&opening, &mut tv).map_err(SlabError::from)?;
        Ok(bytes.len())
    }

    fn msgs(n: usize) -> Vec<[u64; IO_IN_WORDS]> {
        (0..n)
            .map(|i| core::array::from_fn(|j| ((i * 8 + j + 1) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            .collect()
    }

    #[test]
    fn pad_eval_matches_bruteforce_sum() {
        let mut rng = XofRng::from_seed([42; 32]);
        for dom in [0x01u8, 0x06, 0x1F, 0x7F] {
            let ref_co = KeccakSponge1BlockCo::new(Variant::TurboShake12, SegId(0), 1, 64, dom).unwrap();
            let row_pt: Vec<BinExt192> = (0..ROW_VARS)
                .map(|_| BinExt192::from_words(&core::array::from_fn::<_, 3, _>(|_| dsig_binfield::GF2_64(rng.next_u64()))))
                .collect();
            let eq_all = eq_table(&row_pt);
            let brute = (512..STATE_SLOT_BITS).filter(|&b| ref_co.pad_bit(b)).fold(BinExt192::ZERO, |acc, b| acc ^ eq_all[b]);
            assert_eq!(KeccakSpongeIoCo::pad_eval(dom, &row_pt), brute, "dom {dom:#04x}");
        }
    }

    #[test]
    fn io_sponge_accepts_tiled_and_untiled_and_refuses_forgeries() {
        for (variant, dom, n, live) in [
            (Variant::TurboShake12, 0x1F, 1usize, 1),
            (Variant::Keccak24, 0x01, 4, 3),
            (Variant::TurboShake12, 0x1F, 64, 37),
        ] {
            let log = n.trailing_zeros() as usize;
            let mut ms = msgs(n);
            for m in &mut ms[live..] {
                *m = [0; IO_IN_WORDS];
            }
            // Reference digest check.
            for m in &ms[..live] {
                let bytes: Vec<u8> = m.iter().flat_map(|w| w.to_le_bytes()).collect();
                let co_ref = KeccakSpongeIoCo::new(variant, SegId(0), n, dom).unwrap();
                let got: Vec<u8> = co_ref.digest_words(m).iter().flat_map(|w| w.to_le_bytes()).collect();
                let want = if variant == Variant::Keccak24 && dom == 0x01 {
                    dsig_field::keccak::keccak256(&bytes)
                } else {
                    let mut out = [0u8; 32];
                    dsig_field::keccak::turboshake256(&bytes, dom, &mut out);
                    out
                };
                assert_eq!(got.as_slice(), &want[..]);
            }
            // 1. Tiled I/O-only layout: commits 12 words/live instance instead of 50!
            let axes = if log == 0 {
                vec![Axis::zero(4, 12)]
            } else {
                vec![Axis::zero(4, 12), Axis::repeat(log, live)]
            };
            let layout = Layout::tiled(&[("keccak", &axes)]).unwrap();
            assert_eq!(layout.segment_data_bits(SegId(0)), 64 * 12 * (live + usize::from(live < n)));
            let co = KeccakSpongeIoCo::new(variant, SegId(0), n, dom).unwrap();
            let mut words = vec![0u64; layout.words()];
            co.fill(&layout, &ms, &mut words);
            run_in::<BinExt>(&co, &layout, &words).unwrap();
            run_in::<BinExt192>(&co, &layout, &words).unwrap();

            // 2. Uncut layout: still sound with zero pad sum-check!
            let uncut = Layout::new(&[("keccak", KeccakSpongeIoCo::vars(n))]).unwrap();
            let mut uwords = vec![0u64; uncut.words()];
            co.fill(&uncut, &ms, &mut uwords);
            run_in::<BinExt192>(&co, &uncut, &uwords).unwrap();

            // Negative 1: wrong output digest bit in a live instance.
            let mut bad_out = words.clone();
            bad_out[layout.word_range(SegId(0)).start + (live - 1) * IO_SLOT_WORDS + IO_IN_WORDS + 2] ^= 1 << 17;
            assert!(run_in::<BinExt192>(&co, &layout, &bad_out).is_err());

            // Negative 2: wrong input bit without updating output.
            let mut bad_in = words.clone();
            bad_in[layout.word_range(SegId(0)).start + 3] ^= 1 << 5;
            assert!(run_in::<BinExt192>(&co, &layout, &bad_in).is_err());

            // Negative 3: wrong domain byte.
            let other = KeccakSpongeIoCo { domain_byte: dom ^ 0x08, ..co };
            assert!(run_in::<BinExt192>(&other, &layout, &words).is_err());

            // Negative 4: tampered `input_val` fails immediately with `PadFinal`.
            let mut rng = XofRng::from_seed([11; 32]);
            let mut tp = BinTranscript::new(b"tamper");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tp)
                .unwrap()
                .over::<BinExt192>();
            let mut proof: SpongeIoProof<BinExt192> = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            proof.input_val ^= BinExt192::ONE;
            let mut tv = BinTranscript::new(b"tamper");
            let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"s", &mut tv)
                .unwrap()
                .over::<BinExt192>();
            assert_eq!(sv.run(&co, &proof, &mut tv), Err(SlabError::Coprocessor(SpongeError::PadFinal)));

            // Direct input prefix fallback matches algebraic identity even when denom == 0.
            let mut in_pt = vec![BinExt192::ZERO; ROW_VARS + log];
            in_pt[0] = BinExt192::ONE;
            in_pt[9] = BinExt192::ONE; // denom = (1 + 1)(1 + 0) = 0
            let direct = co.eval_input_prefix(&uwords[uncut.word_range(SegId(0))], &in_pt);
            let bit0 = (ms[0][0] >> 1) & 1 == 1;
            assert_eq!(direct, if bit0 { BinExt192::ONE } else { BinExt192::ZERO });
        }
    }
}
