//! A sidecar proof whose circuit's linked bits are tied to another prover by a MAC instead of
//! being public: the linked mode of [`Sidecar`] for any Lean-emitted circuit whose `linkRange`
//! lies in its `pubBits`, for `n` copies. The MAC covers the copies' linked bits copy after copy
//! (copy `i`'s bit `t` at position `i · linkCount + t`), zero-padded to `2^g` groups of
//! [`SHARED_BITS`] bits ([`mac_link::shape_g`]); for secp256k1 that string is
//! `Dsig.Sidecar.Secp256k1.linkString` and `Linked` the equality it binds.
//!
//! The protocol has three phases, so the binary prover can commit between them:
//! 1. [`Sidecar::commit_linked`] commits `V_D`: the copies' slots, the 384 MAC mask bits `b` the
//!    caller supplies, and the masks of the GKR and of the MAC link;
//! 2. [`SidecarLinkedCommitted::draw_phase2`] absorbs the other prover's root (`external`) after
//!    this one and squeezes the 40-byte link challenge, which seeds the MAC challenges `a`; the
//!    MAC `m_r = b_r + Σ_j a_rj X_j` over `GF(2^128)` of the linked bits `X` is then fixed;
//! 3. [`SidecarLinkedPhase2::finish`] proves the circuit (GKR) and the MAC relation on the
//!    committed bits ([`crate::mac_link`]) in one linear claim and one BaseFold opening.
//!
//! [`Sidecar::verify_linked`] returns the link challenge, which the caller compares with the one
//! the other prover's verifier derives.
//!
//! What covers each part of the claim:
//! * the circuit holds on every copy: the GKR and the slot-0 pins, by `Dsig.Sidecar.QuadCircuit.
//!   stack_holds` and the circuit's own soundness theorem (`Dsig.Sidecar.Secp256k1.
//!   secp256k1Sidecar_batch_sound`, `Dsig.Sidecar.P256`);
//! * the linked slots are bits: they are `pubBits` of the circuit ([`Sidecar::new_linked`] checks
//!   the range lies inside them), and the circuit's `pubBits_bits` theorem makes every public slot
//!   a bit whenever it holds, pinned or not;
//! * the public bits outside the linked range are pinned as in standalone mode;
//! * the MAC's mask bits are bits: the MAC link's last product layer;
//! * the MAC binds the linked bits to the other prover's: with `a` drawn after both roots, two bit
//!   strings that differ give equal MACs with probability `2^-128` per repetition. That counting
//!   bound is Lean (`PanZk.Passkey.MacLink.mac_reps_sound`; for the passkey, case (b) of
//!   `PanZk.Passkey.SidecarPasskeySound.sidecar_passkey_rbr_sound`). That the revealed MACs are
//!   the MACs of the committed linked bits (the MAC link's product arguments here, the binary
//!   prover's linear coprocessor there) is not stated in Lean; `Dsig.Sidecar.Link` states what the
//!   equality of the bits gives (`Link.Linked`, `linked_verifyStrict`), and for the passkey
//!   `sidecar_passkey_sound` composes it with the binary half into `Relation`.

use dsig_field::Transcript;
use dsig_field::rng::XofRng;

use crate::basefold::{self, CircleBaseFoldProof, CircleCommitment, CircleProverState};
use crate::field::{PrimeField, Scalar};
use crate::mac_link::{
    self, MAC_BITS, MacLinkError, MacLinkMaskLayout, MacLinkMasks, MacLinkProof, MacLinkWitnessSlots,
    REPS, SHARED_BITS,
};
use crate::quad_gkr::{self, QuadGkrMasks, QuadGkrProof};
use crate::sidecar::{Opening, Sidecar, SidecarError};
use crate::template::{build_z_powers, eval_all, make_layer_views};
use crate::basefold::CircleP256Profile;

impl From<MacLinkError> for SidecarError {
    fn from(e: MacLinkError) -> Self {
        Self::MacLink(e)
    }
}

/// Where linked mode keeps its own slots in `V_D`, below the copies' regions and above the GKR
/// masks: the 384 mask bits `b`, then the MAC link's masks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkedSlots {
    pub b_bits: usize,
    pub mac_mask_base: usize,
    /// `2^g` groups of [`SHARED_BITS`] linked bits.
    pub g: usize,
    /// The first slot past them.
    pub end: usize,
}

impl LinkedSlots {
    /// The slots for a MAC over `2^g` groups.
    pub(crate) fn after<S: Scalar>(base: usize, g: usize) -> Self {
        let mac_mask_base = base + MAC_BITS;
        let masks = MacLinkMaskLayout::compute::<S>(mac_mask_base, g);
        Self { b_bits: base, mac_mask_base, g, end: mac_mask_base + masks.total_base_slots }
    }
}

/// A linked proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidecarLinkedProof<S: Scalar> {
    pub commitment: CircleCommitment,
    pub gkr: QuadGkrProof<S>,
    pub mac_link: MacLinkProof<S>,
    pub basefold: CircleBaseFoldProof<S>,
}

/// Phase 1: `V_D` committed.
pub struct SidecarLinkedCommitted<'a, B: PrimeField, S: Scalar<Base = B>> {
    sidecar: &'a Sidecar<B>,
    v_d: Vec<B>,
    v_in: Vec<B>,
    pub_bits: Vec<bool>,
    shared: Vec<bool>,
    mac_masks: [u128; REPS],
    gkr_masks: QuadGkrMasks<S>,
    ml_masks: MacLinkMasks<S>,
    commitment: CircleCommitment,
    state: CircleProverState<S>,
}

/// Phase 2: the other prover's root absorbed, the link challenge and the MACs fixed.
pub struct SidecarLinkedPhase2<'a, B: PrimeField, S: Scalar<Base = B>> {
    committed: SidecarLinkedCommitted<'a, B, S>,
    link_challenge: [u8; 40],
    challenges_a: [Vec<u128>; REPS],
    macs: [u128; REPS],
    transcript: Transcript,
}

impl<B: PrimeField> Sidecar<B> {
    /// `n` copies of `circuit` in linked mode at `profile`: its `linkRange` must be nonempty and
    /// all `pubBits` (so the circuit makes them bits); the other public bits stay pinned
    /// ([`Sidecar::pins`]). `opening` is the schedule the layout is built for.
    pub fn new_linked<S: Scalar<Base = B>>(
        qcr1: &[u8],
        n: usize,
        profile: CircleP256Profile,
        opening: Opening,
    ) -> Result<Self, SidecarError> {
        let sc = Self::build::<S>(qcr1, n, profile, true, opening)?;
        let c = &sc.circuit;
        if c.link_count == 0 || !(c.link_start..c.link_start + c.link_count).all(|s| c.pub_bits.contains(&s)) {
            return Err(SidecarError::Layout);
        }
        Ok(sc)
    }

    /// `2^g` groups of linked bits for this batch.
    pub fn link_groups(&self) -> Option<usize> {
        self.linked.map(|l| l.g)
    }

    /// The MAC link's slots in `V_D`: the linked bits where the copy's slots sit, the mask bits
    /// and masks below the regions.
    fn mac_slots(&self) -> Result<MacLinkWitnessSlots, SidecarError> {
        let ls = self.linked.ok_or(SidecarError::Layout)?;
        let l = &self.layout;
        let (count, start) = (self.circuit.link_count, self.circuit.link_start);
        Ok(MacLinkWitnessSlots {
            x_slots: (0..SHARED_BITS << ls.g)
                .map(|j| (j < self.n * count).then(|| l.slot(j / count, start + j % count)))
                .collect(),
            b_bits_start: ls.b_bits,
            one_wire: l.slot(0, 0),
            mask_base_slot: ls.mac_mask_base,
            input_len: 1usize << l.log_len,
        })
    }

    fn linked_transcript(&self, pub_bits: &[bool], root: &[u8], external: &[u8]) -> Transcript {
        let mut t = self.transcript(pub_bits, &[]);
        t.absorb(b"root", root);
        t.absorb(b"external", external);
        t
    }

    /// Phase 1: commit the copies (each its slots `1 .. inSize`) and the MAC's mask bits
    /// `mac_masks`.
    pub fn commit_linked<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        mac_masks: &[u128; REPS],
        rng: &mut XofRng,
    ) -> Result<SidecarLinkedCommitted<'_, B, S>, SidecarError> {
        let ls = self.linked.ok_or(SidecarError::Layout)?;
        let (mut v_d, v_in) = self.input(copies, &[], rng)?;
        let (start, count) = (self.circuit.link_start, self.circuit.link_count);
        let mut shared = Vec::with_capacity(copies.len() * count);
        for copy in copies {
            for t in 0..count {
                let v = copy[start + t - 1];
                if v != B::ONE && !v.is_zero() {
                    return Err(SidecarError::Witness("a linked slot is not a bit"));
                }
                shared.push(v == B::ONE);
            }
        }
        for m in 0..MAC_BITS {
            v_d[ls.b_bits + m] = if (mac_masks[m / 128] >> (m % 128)) & 1 == 1 { B::ONE } else { B::ZERO };
        }
        let gkr_masks = QuadGkrMasks::<S>::sample_and_write_log_ins(self.template.log_ins(), self.gkr_mask_base, &mut v_d, rng)?;
        let ml_masks = MacLinkMasks::<S>::sample_and_write(ls.mac_mask_base, ls.g, &mut v_d, rng)?;
        let pub_bits = self.public_bits(copies);
        let (commitment, state) = basefold::commit::<S>(&self.params, v_d.clone(), rng)?;
        Ok(SidecarLinkedCommitted {
            sidecar: self,
            v_d,
            v_in,
            pub_bits,
            shared,
            mac_masks: *mac_masks,
            gkr_masks,
            ml_masks,
            commitment,
            state,
        })
    }

    /// Verify a linked proof against the pinned public bits, the other prover's root and the
    /// MACs; returns the link challenge for the caller to compare with the other verifier's.
    pub fn verify_linked<S: Scalar<Base = B>>(
        &self,
        pub_bits: &[bool],
        external: &[u8],
        macs: &[u128; REPS],
        proof: &SidecarLinkedProof<S>,
    ) -> Result<[u8; 40], SidecarError> {
        let ml_slots = self.mac_slots()?;
        let g = self.linked.ok_or(SidecarError::Layout)?.g;
        if pub_bits.len() != self.n * self.pins.len() {
            return Err(SidecarError::PublicInput("public bit count"));
        }
        let mut t = self.linked_transcript(pub_bits, &proof.commitment.root, external);
        let link_challenge = mac_link::link_challenge(&mut t);
        let challenges_a = mac_link::mac_challenges(&link_challenge, g);
        for m in macs {
            t.absorb(b"mac", &m.to_le_bytes());
        }
        let z1 = B::sample_transcript(&mut t);
        let z2 = B::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
        let layers = make_layer_views(&self.template, &z1p, &z2p);
        let lin = quad_gkr::verify_layers(&self.input_map(pub_bits, &[]), &layers, self.gkr_mask_base, &proof.gkr, &mut t)?;
        let lin_ml = mac_link::verify_mac_link(&ml_slots, &challenges_a, macs, &proof.mac_link, &mut t)?;
        let gamma = S::sample_transcript(&mut t);
        let mut form = lin.form;
        form.add_scaled(gamma, lin_ml.form);
        basefold::verify(&self.params, &proof.commitment, &form, lin.claim + gamma * lin_ml.claim, &proof.basefold, &mut t)?;
        Ok(link_challenge)
    }

    /// A linked proof's bytes: the root, the GKR and MAC link proofs (each length-prefixed), the
    /// opening.
    pub fn linked_proof_bytes<S: Scalar<Base = B>>(&self, proof: &SidecarLinkedProof<S>) -> Vec<u8> {
        let mut out = proof.commitment.root.clone();
        for part in [proof.gkr.to_bytes(), proof.mac_link.to_bytes()] {
            out.extend_from_slice(&(part.len() as u32).to_le_bytes());
            out.extend_from_slice(&part);
        }
        out.extend_from_slice(&proof.basefold.to_bytes(&self.params));
        out
    }

    pub fn linked_proof_from_bytes<S: Scalar<Base = B>>(&self, bytes: &[u8]) -> Option<SidecarLinkedProof<S>> {
        let d = self.params.digest_bytes;
        let mut rest = bytes.get(d..)?;
        let root = bytes[..d].to_vec();
        let mut part = || -> Option<&[u8]> {
            let len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
            let p = rest.get(4..4 + len)?;
            rest = &rest[4 + len..];
            Some(p)
        };
        let mut gkr_sl = part()?;
        let mut ml_sl = part()?;
        let gkr = QuadGkrProof::<S>::read_bytes_log_ins(&mut gkr_sl, self.template.log_ins())?;
        let mac_link = MacLinkProof::<S>::read_bytes(&mut ml_sl, self.linked?.g)?;
        if !gkr_sl.is_empty() || !ml_sl.is_empty() {
            return None;
        }
        let basefold = CircleBaseFoldProof::<S>::from_bytes(rest, &self.params)?;
        Some(SidecarLinkedProof { commitment: CircleCommitment { root }, gkr, mac_link, basefold })
    }
}

impl<'a, B: PrimeField, S: Scalar<Base = B>> SidecarLinkedCommitted<'a, B, S> {
    /// The pinned public bits ([`Sidecar::pins`]) the verifier needs.
    pub fn public_bits(&self) -> &[bool] {
        &self.pub_bits
    }

    pub fn commitment(&self) -> &CircleCommitment {
        &self.commitment
    }

    /// Phase 2: absorb the other prover's root and fix the link challenge and the MACs.
    pub fn draw_phase2(self, external: &[u8]) -> SidecarLinkedPhase2<'a, B, S> {
        let mut t = self.sidecar.linked_transcript(&self.pub_bits, &self.commitment.root, external);
        let link_challenge = mac_link::link_challenge(&mut t);
        let challenges_a = mac_link::mac_challenges(&link_challenge, self.sidecar.linked.map_or(0, |l| l.g));
        let macs = mac_link::compute_macs(&challenges_a, &self.shared, &self.mac_masks);
        for m in &macs {
            t.absorb(b"mac", &m.to_le_bytes());
        }
        SidecarLinkedPhase2 { committed: self, link_challenge, challenges_a, macs, transcript: t }
    }
}

impl<B: PrimeField, S: Scalar<Base = B>> SidecarLinkedPhase2<'_, B, S> {
    pub fn macs(&self) -> &[u128; REPS] {
        &self.macs
    }

    pub fn link_challenge(&self) -> [u8; 40] {
        self.link_challenge
    }

    pub fn public_bits(&self) -> &[bool] {
        &self.committed.pub_bits
    }

    /// Phase 3: the GKR of the circuit and the MAC link, in one opening.
    pub fn finish(self) -> Result<SidecarLinkedProof<S>, SidecarError> {
        let Self { committed: c, challenges_a, macs, mut transcript, .. } = self;
        let sc = c.sidecar;
        let t = &mut transcript;
        let z1 = B::sample_transcript(t);
        let z2 = B::sample_transcript(t);
        let (z1p, z2p) = build_z_powers(sc.template.num_checks(), z1, z2);
        let layers = make_layer_views(&sc.template, &z1p, &z2p);
        let vals = eval_all(&layers, c.v_in);
        if vals[0].iter().any(|v| !v.is_zero()) {
            return Err(SidecarError::Witness("the circuit does not hold on this witness"));
        }
        let (gkr, lin) = quad_gkr::prove_layers(&sc.input_map(&c.pub_bits, &[]), &layers, &vals, &c.gkr_masks, t)?;
        drop(vals);
        let (mac_link, lin_ml) = mac_link::prove_mac_link(&sc.mac_slots()?, &c.v_d, &challenges_a, &macs, &c.ml_masks, t)?;
        let gamma = S::sample_transcript(t);
        let mut form = lin.form;
        form.add_scaled(gamma, lin_ml.form);
        let basefold = basefold::open(&c.state, &form.materialize(), lin.claim + gamma * lin_ml.claim, t)?;
        Ok(SidecarLinkedProof { commitment: c.commitment, gkr, mac_link, basefold })
    }
}
