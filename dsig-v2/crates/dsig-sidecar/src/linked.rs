//! A sidecar proof whose circuit's linked bits are tied to another prover by a MAC instead of
//! being public: the linked mode of [`Sidecar`] for any Lean-emitted circuit whose `linkRange`
//! lies in its `pubBits`, for `n` copies. Two links, by opening:
//! * one-round openings (the passkey's one P-256 signature, whose bits stay hidden): the product
//!   link ([`crate::mac_link`]), three masked MACs of the copy's `768` bits proved by grand
//!   products, its masks inside `V_D`;
//! * batch openings (`n` copies of public data, an EVM block's signatures): the parity link
//!   ([`crate::parity_link`]), [`parity_link::reps`] MACs with tensor challenges over the string
//!   with copy `c`'s slot `s` at position `c · 2^lb + s`, proved by one linear claim on `V_D` and a
//!   second vector `V_aux` of quotient bits committed after the MACs. Its verifier's work is
//!   `O(log n)` vectors of 128 entries.
//!
//! The protocol has three phases, so the binary prover can commit between them:
//! 1. [`Sidecar::commit_linked`] commits `V_D`: the copies' slots and, for the product link, the
//!    384 MAC mask bits `b` the caller supplies and the link's masks;
//! 2. [`SidecarLinkedCommitted::draw_phase2`] absorbs the other prover's root (`external`) after
//!    this one and squeezes the 40-byte link challenge, which seeds the MAC challenges; the MACs
//!    of the linked bits are then fixed (and absorbed); the parity link commits `V_aux`;
//! 3. [`SidecarLinkedPhase2::finish`] proves the circuit (GKR) and the MAC relation on the
//!    committed bits in one linear claim on `V_D` and one BaseFold opening (and `V_aux`'s).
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
//! * the MAC binds the linked bits to the other prover's: with the challenges drawn after both
//!   roots, two different strings give equal MACs for few challenges. Product link:
//!   `PanZk.Passkey.MacLink.mac_reps_sound` (`2^-128` per repetition); its revealed MACs being the
//!   MACs of the committed bits (the grand products) is not stated in Lean. Parity link:
//!   `Dsig.Sidecar.ParityLink` (`mac_reps_count`: `(k + 1) 2^-128` per repetition; the parities
//!   and the quotient bits give the MACs of the committed bits, `parity_mac`, `parity_of_eq`);
//!   `Dsig.Sidecar.Secp256k1.linked_of_bits_eq` reads equal strings as `Linked`.

use dsig_field::Transcript;
use dsig_field::rng::XofRng;

use crate::basefold::{self, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment, CircleP256Profile, CircleProverState};
use crate::field::{PrimeField, Scalar};
use crate::mac_link::{self, MAC_BITS, MacLinkError, MacLinkMaskLayout, MacLinkMasks, MacLinkProof, MacLinkWitnessSlots, REPS, SHARED_BITS};
use crate::parity_link::{self, ParityCommitted, ParityLinkProof, ParityShape};
use crate::quad_gkr::{self, QuadGkrMasks, QuadGkrProof};
use crate::sidecar::{Opening, Sidecar, SidecarError};
use crate::template::{build_z_powers, eval_all, make_layer_views};

impl From<MacLinkError> for SidecarError {
    fn from(e: MacLinkError) -> Self {
        Self::MacLink(e)
    }
}

/// Which link a linked layout uses, and its room.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkedSlots {
    /// The product link: the 384 mask bits `b`, then its masks, below the copies' regions and
    /// above the GKR masks, for `2^g` groups of [`SHARED_BITS`] linked bits.
    Product { b_bits: usize, mac_mask_base: usize, g: usize, end: usize },
    /// The parity link: nothing in `V_D`; `V_aux` opened with `aux`.
    Parity { shape: ParityShape, aux: CircleBaseFoldParams },
}

impl LinkedSlots {
    /// The link for `n` copies under `opening`, with its `V_D` slots from `base`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new<S: Scalar>(
        base: usize,
        n: usize,
        log_block: usize,
        log_copies: usize,
        link: (usize, usize),
        opening: Opening,
        profile: CircleP256Profile,
    ) -> Result<Self, SidecarError> {
        match opening {
            Opening::OneRound => {
                let g = mac_link::shape_g(n * link.1);
                let mac_mask_base = base + MAC_BITS;
                let masks = MacLinkMaskLayout::compute::<S>(mac_mask_base, g);
                Ok(Self::Product { b_bits: base, mac_mask_base, g, end: mac_mask_base + masks.total_base_slots })
            }
            Opening::Batch(rate) => {
                let shape = ParityShape::new(profile, log_block, log_copies, n, link.0, link.1).ok_or(SidecarError::Layout)?;
                let aux = shape.aux_params::<S>(profile, rate)?;
                Ok(Self::Parity { shape, aux })
            }
        }
    }

    /// The first `V_D` slot past the link's own.
    pub(crate) fn end(&self, base: usize) -> usize {
        match self {
            Self::Product { end, .. } => *end,
            Self::Parity { .. } => base,
        }
    }

    /// MACs (and, for the product link, masks) the link reveals.
    pub fn reps(&self) -> usize {
        match self {
            Self::Product { .. } => REPS,
            Self::Parity { shape, .. } => shape.reps,
        }
    }
}

/// The link's part of a linked proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkProof<S: Scalar> {
    Product(MacLinkProof<S>),
    Parity(ParityLinkProof<S>),
}

/// A linked proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidecarLinkedProof<S: Scalar> {
    pub commitment: CircleCommitment,
    pub gkr: QuadGkrProof<S>,
    pub link: LinkProof<S>,
    pub basefold: CircleBaseFoldProof<S>,
}

/// Phase 1: `V_D` committed.
pub struct SidecarLinkedCommitted<'a, B: PrimeField, S: Scalar<Base = B>> {
    sidecar: &'a Sidecar<B>,
    v_d: Vec<B>,
    v_in: Vec<B>,
    pub_bits: Vec<bool>,
    /// The linked bits, copy after copy.
    shared: Vec<bool>,
    mac_masks: Vec<u128>,
    gkr_masks: QuadGkrMasks<S>,
    ml_masks: Option<MacLinkMasks<S>>,
    aux_seed: [u8; 32],
    commitment: CircleCommitment,
    state: CircleProverState<S>,
}

enum Phase2Link<S: Scalar> {
    Product { challenges_a: [Vec<u128>; REPS] },
    Parity { betas: Vec<Vec<u128>>, aux: Box<ParityCommitted<S>> },
}

/// Phase 2: the other prover's root absorbed, the link challenge and the MACs fixed.
pub struct SidecarLinkedPhase2<'a, B: PrimeField, S: Scalar<Base = B>> {
    committed: SidecarLinkedCommitted<'a, B, S>,
    link_challenge: [u8; 40],
    link: Phase2Link<S>,
    macs: Vec<u128>,
    transcript: Transcript,
}

impl<B: PrimeField> Sidecar<B> {
    /// `n` copies of `circuit` in linked mode at `profile`: its `linkRange` must be nonempty and
    /// all `pubBits` (so the circuit makes them bits); the other public bits stay pinned
    /// ([`Sidecar::pins`]). `opening` is the schedule the layout is built for, and picks the link.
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

    /// The link this layout uses.
    pub fn link(&self) -> Option<&LinkedSlots> {
        self.linked.as_ref()
    }

    /// The product link's slots in `V_D`: the linked bits where the copy's slots sit, the mask
    /// bits and masks below the regions.
    fn mac_slots(&self) -> Result<MacLinkWitnessSlots, SidecarError> {
        let Some(LinkedSlots::Product { b_bits, mac_mask_base, g, .. }) = self.linked else { return Err(SidecarError::Layout) };
        let l = &self.layout;
        let (count, start) = (self.circuit.link_count, self.circuit.link_start);
        Ok(MacLinkWitnessSlots {
            x_slots: (0..SHARED_BITS << g).map(|j| (j < self.n * count).then(|| l.slot(j / count, start + j % count))).collect(),
            b_bits_start: b_bits,
            one_wire: l.slot(0, 0),
            mask_base_slot: mac_mask_base,
            input_len: 1usize << l.log_len,
        })
    }

    /// The parity link's string: copy `c`'s slot `s` from the linked bits, copy after copy.
    fn parity_blocks(&self, shape: &ParityShape, shared: &[bool]) -> Vec<u128> {
        let (start, count) = (self.circuit.link_start, self.circuit.link_count);
        shape.blocks(|c, s| shared[c * count + s - start])
    }

    fn linked_transcript(&self, pub_bits: &[bool], root: &[u8], external: &[u8]) -> Transcript {
        let mut t = self.transcript(pub_bits, &[]);
        t.absorb(b"root", root);
        t.absorb(b"external", external);
        t
    }

    /// Phase 1: commit the copies (each its slots `1 .. inSize`) and, for the product link, the
    /// MAC's mask bits `mac_masks` (one per repetition; empty for the parity link).
    pub fn commit_linked<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        mac_masks: &[u128],
        rng: &mut XofRng,
    ) -> Result<SidecarLinkedCommitted<'_, B, S>, SidecarError> {
        let ls = self.linked.as_ref().ok_or(SidecarError::Layout)?;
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
        let ml_masks = match ls {
            LinkedSlots::Product { b_bits, mac_mask_base, g, .. } => {
                if mac_masks.len() != REPS {
                    return Err(SidecarError::Witness("one MAC mask per repetition"));
                }
                for m in 0..MAC_BITS {
                    v_d[b_bits + m] = if (mac_masks[m / 128] >> (m % 128)) & 1 == 1 { B::ONE } else { B::ZERO };
                }
                Some((*mac_mask_base, *g))
            }
            LinkedSlots::Parity { .. } => {
                if !mac_masks.is_empty() {
                    return Err(SidecarError::Witness("the parity link has no masks"));
                }
                None
            }
        };
        let gkr_masks = QuadGkrMasks::<S>::sample_and_write_log_ins(self.template.log_ins(), self.gkr_mask_base, &mut v_d, rng)?;
        let ml_masks = match ml_masks {
            Some((base, g)) => Some(MacLinkMasks::<S>::sample_and_write(base, g, &mut v_d, rng)?),
            None => None,
        };
        let mut aux_seed = [0u8; 32];
        rng.fill(&mut aux_seed);
        let pub_bits = self.public_bits(copies);
        let (commitment, state) = basefold::commit::<S>(&self.params, v_d.clone(), rng)?;
        Ok(SidecarLinkedCommitted {
            sidecar: self,
            v_d,
            v_in,
            pub_bits,
            shared,
            mac_masks: mac_masks.to_vec(),
            gkr_masks,
            ml_masks,
            aux_seed,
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
        macs: &[u128],
        proof: &SidecarLinkedProof<S>,
    ) -> Result<[u8; 40], SidecarError> {
        let ls = self.linked.as_ref().ok_or(SidecarError::Layout)?;
        if pub_bits.len() != self.n * self.pins.len() {
            return Err(SidecarError::PublicInput("public bit count"));
        }
        if macs.len() != ls.reps() {
            return Err(SidecarError::PublicInput("MAC count"));
        }
        let mut t = self.linked_transcript(pub_bits, &proof.commitment.root, external);
        let link_challenge = mac_link::link_challenge(&mut t);
        for m in macs {
            t.absorb(b"mac", &m.to_le_bytes());
        }
        let betas = match (ls, &proof.link) {
            (LinkedSlots::Parity { shape, .. }, LinkProof::Parity(p)) => {
                t.absorb(b"aux root", &p.aux_root.root);
                Some(parity_link::challenges(&link_challenge, shape.reps, shape.k))
            }
            (LinkedSlots::Product { .. }, LinkProof::Product(_)) => None,
            _ => return Err(SidecarError::Layout),
        };
        let z1 = B::sample_transcript(&mut t);
        let z2 = B::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
        let layers = make_layer_views(&self.template, &z1p, &z2p);
        let lin = quad_gkr::verify_layers(&self.input_map(pub_bits, &[]), &layers, self.gkr_mask_base, &proof.gkr, &mut t)?;
        let (form_l, claim_l) = match (ls, &proof.link) {
            (LinkedSlots::Product { g, .. }, LinkProof::Product(p)) => {
                let macs: [u128; REPS] = macs.try_into().map_err(|_| SidecarError::PublicInput("MAC count"))?;
                let l = mac_link::verify_mac_link(&self.mac_slots()?, &mac_link::mac_challenges(&link_challenge, *g), &macs, p, &mut t)?;
                (l.form, l.claim)
            }
            (LinkedSlots::Parity { shape, aux }, LinkProof::Parity(p)) => {
                parity_link::verify(shape, &self.layout, aux, betas.as_ref().expect("parity"), macs, p, &mut t)?
            }
            _ => return Err(SidecarError::Layout),
        };
        let gamma = S::sample_transcript(&mut t);
        let mut form = lin.form;
        form.add_scaled(gamma, form_l);
        basefold::verify(&self.params, &proof.commitment, &form, lin.claim + gamma * claim_l, &proof.basefold, &mut t)?;
        Ok(link_challenge)
    }

    /// A linked proof's bytes: the root, the GKR and link proofs (each length-prefixed), the
    /// opening.
    pub fn linked_proof_bytes<S: Scalar<Base = B>>(&self, proof: &SidecarLinkedProof<S>) -> Vec<u8> {
        let link = match (&proof.link, &self.linked) {
            (LinkProof::Product(p), _) => p.to_bytes(),
            (LinkProof::Parity(p), Some(LinkedSlots::Parity { aux, .. })) => p.to_bytes(aux),
            (LinkProof::Parity(_), _) => Vec::new(),
        };
        let mut out = proof.commitment.root.clone();
        for part in [proof.gkr.to_bytes(), link] {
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
        let link_sl = part()?;
        let gkr = QuadGkrProof::<S>::read_bytes_log_ins(&mut gkr_sl, self.template.log_ins())?;
        if !gkr_sl.is_empty() {
            return None;
        }
        let link = match self.linked.as_ref()? {
            LinkedSlots::Product { g, .. } => {
                let mut sl = link_sl;
                let p = MacLinkProof::<S>::read_bytes(&mut sl, *g)?;
                if !sl.is_empty() {
                    return None;
                }
                LinkProof::Product(p)
            }
            LinkedSlots::Parity { shape, aux } => LinkProof::Parity(ParityLinkProof::read_bytes(link_sl, shape, aux)?),
        };
        let basefold = CircleBaseFoldProof::<S>::from_bytes(rest, &self.params)?;
        Some(SidecarLinkedProof { commitment: CircleCommitment { root }, gkr, link, basefold })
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

    /// Phase 2: absorb the other prover's root and fix the link challenge and the MACs (and, for
    /// the parity link, commit `V_aux`).
    pub fn draw_phase2(self, external: &[u8]) -> Result<SidecarLinkedPhase2<'a, B, S>, SidecarError> {
        let sc = self.sidecar;
        let mut t = sc.linked_transcript(&self.pub_bits, &self.commitment.root, external);
        let link_challenge = mac_link::link_challenge(&mut t);
        let (link, macs) = match sc.linked.as_ref().ok_or(SidecarError::Layout)? {
            LinkedSlots::Product { g, .. } => {
                let challenges_a = mac_link::mac_challenges(&link_challenge, *g);
                let masks: [u128; REPS] = self.mac_masks.as_slice().try_into().map_err(|_| SidecarError::Layout)?;
                let macs = mac_link::compute_macs(&challenges_a, &self.shared, &masks).to_vec();
                for m in &macs {
                    t.absorb(b"mac", &m.to_le_bytes());
                }
                (Phase2Link::Product { challenges_a }, macs)
            }
            LinkedSlots::Parity { shape, aux } => {
                let betas = parity_link::challenges(&link_challenge, shape.reps, shape.k);
                let blocks = sc.parity_blocks(shape, &self.shared);
                let macs = parity_link::macs(&betas, &blocks);
                for m in &macs {
                    t.absorb(b"mac", &m.to_le_bytes());
                }
                let mut rng = XofRng::from_seed(self.aux_seed);
                let aux = parity_link::commit_aux::<S>(shape, *aux, &betas, &blocks, &macs, &mut rng)?;
                t.absorb(b"aux root", &aux.commitment.root);
                (Phase2Link::Parity { betas, aux: Box::new(aux) }, macs)
            }
        };
        Ok(SidecarLinkedPhase2 { committed: self, link_challenge, link, macs, transcript: t })
    }
}

impl<B: PrimeField, S: Scalar<Base = B>> SidecarLinkedPhase2<'_, B, S> {
    pub fn macs(&self) -> &[u128] {
        &self.macs
    }

    pub fn link_challenge(&self) -> [u8; 40] {
        self.link_challenge
    }

    pub fn public_bits(&self) -> &[bool] {
        &self.committed.pub_bits
    }

    /// Phase 3: the GKR of the circuit and the link, in one opening of `V_D`.
    pub fn finish(self) -> Result<SidecarLinkedProof<S>, SidecarError> {
        let Self { committed: c, link, macs, mut transcript, .. } = self;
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
        let (link, form_l, claim_l) = match link {
            Phase2Link::Product { challenges_a } => {
                let macs: [u128; REPS] = macs.as_slice().try_into().map_err(|_| SidecarError::Layout)?;
                let masks = c.ml_masks.as_ref().ok_or(SidecarError::Layout)?;
                let (p, l) = mac_link::prove_mac_link(&sc.mac_slots()?, &c.v_d, &challenges_a, &macs, masks, t)?;
                (LinkProof::Product(p), l.form, l.claim)
            }
            Phase2Link::Parity { betas, aux } => {
                let Some(LinkedSlots::Parity { shape, .. }) = &sc.linked else { return Err(SidecarError::Layout) };
                let (p, form, u) = parity_link::prove(shape, &sc.layout, &aux, &betas, &macs, t)?;
                (LinkProof::Parity(p), form, u)
            }
        };
        let gamma = S::sample_transcript(t);
        let mut form = lin.form;
        form.add_scaled(gamma, form_l);
        let basefold = basefold::open(&c.state, &form.materialize(), lin.claim + gamma * claim_l, t)?;
        Ok(SidecarLinkedProof { commitment: c.commitment, gkr, link, basefold })
    }
}
