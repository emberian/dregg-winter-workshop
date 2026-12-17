//! Proving a Lean-emitted circuit ([`crate::qcir`]) over its own prime field: `n` copies side by
//! side in one committed input, one GKR, one BaseFold opening.
//!
//! Input layout (`2^log_deg` base-field slots): `[0, pad_slots)` uniform pads (they hide the opened
//! fibers, [`CircleBaseFoldParams::pad_slots`]), `pad_slots` the one, then the copies' slots as
//! Lean's `replicate` lays them out, then the GKR masks.
//!
//! Standalone mode pins every copy's `pubBits` to public values the verifier supplies; the
//! transcript binds the circuit's bytes, `n`, the profile and the public bits before the
//! commitment root, and the zero-check weights `z1, z2` are drawn after it.

use dsig_field::Transcript;
use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;

use crate::basefold::{
    self, BaseFoldError, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment, CircleP256Profile,
};
use crate::field::{PrimeField, Scalar};
use crate::qcir::QCircuit;
use crate::quad_gkr::{self, GkrError, MaskLayout, QuadGkrMasks, QuadGkrProof};
use crate::template::{Template, build_z_powers, eval_all, make_layer_views};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SidecarError {
    Witness(&'static str),
    PublicInput(&'static str),
    Gkr(GkrError),
    BaseFold(BaseFoldError),
    Layout,
}

impl From<GkrError> for SidecarError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}
impl From<BaseFoldError> for SidecarError {
    fn from(e: BaseFoldError) -> Self {
        Self::BaseFold(e)
    }
}

/// A circuit batch ready to prove: `n` copies under one profile.
pub struct Sidecar<B: PrimeField> {
    pub circuit: QCircuit<B>,
    pub n: usize,
    pub params: CircleBaseFoldParams,
    pub template: Template<B>,
    pub one_wire: usize,
    pub gkr_mask_base: usize,
    digest: [u8; 32],
}

/// A standalone proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidecarProof<S: Scalar> {
    pub commitment: CircleCommitment,
    pub gkr: QuadGkrProof<S>,
    pub basefold: CircleBaseFoldProof<S>,
}

impl<S: Scalar> SidecarProof<S> {
    pub fn byte_len(&self, params: &CircleBaseFoldParams) -> usize {
        self.commitment.root.len() + self.gkr.to_bytes().len() + self.basefold.to_bytes(params).len()
    }
}

impl<B: PrimeField> Sidecar<B> {
    /// Lay out `n` copies of `circuit` (from its `QCR1` bytes) at `profile`, choosing the smallest
    /// `log_deg` that holds the pads, the copies and the GKR masks of scalar field `S`. The opening
    /// is the multi-round batch schedule ([`CircleBaseFoldParams::batch`], checked in Lean by
    /// `Dsig.Crypto.EcfftSchedules` for every admitted size).
    pub fn new<S: Scalar<Base = B>>(qcr1: &[u8], n: usize, profile: CircleP256Profile) -> Result<Self, SidecarError> {
        let circuit = QCircuit::<B>::from_bytes(qcr1).map_err(|_| SidecarError::Layout)?;
        let digest = keccak256(qcr1);
        let mut log_deg = 12;
        loop {
            let params = CircleBaseFoldParams::batch(profile, log_deg);
            let one_wire = params.pad_slots();
            let gkr_mask_base = one_wire + circuit.batch_input_slots(n);
            if gkr_mask_base < 1usize << log_deg {
                let template = circuit.compile(n, one_wire, log_deg, true);
                let layout = MaskLayout::compute_from_log_ins::<S>(template.log_ins(), gkr_mask_base);
                if gkr_mask_base + layout.total_base_slots <= 1usize << log_deg {
                    params.validate()?;
                    if B::domain(params.log_domain()).tw0.len() < log_deg {
                        return Err(SidecarError::Layout);
                    }
                    return Ok(Self { circuit, n, params, template, one_wire, gkr_mask_base, digest });
                }
            }
            log_deg += 1;
            if log_deg > 26 {
                return Err(SidecarError::Layout);
            }
        }
    }

    fn transcript(&self, pub_bits: &[bool]) -> Transcript {
        let mut t = Transcript::with_domain(b"dsig-sidecar/qcir/v1", self.params.profile.name().as_bytes());
        t.absorb(b"circuit", &self.digest);
        t.absorb(b"copies", &(self.n as u64).to_le_bytes());
        let mut packed = vec![0u8; pub_bits.len().div_ceil(8)];
        for (i, &b) in pub_bits.iter().enumerate() {
            packed[i / 8] |= (b as u8) << (i % 8);
        }
        t.absorb(b"public", &packed);
        t
    }

    /// The committed input for `copies` (each the copy's slots `1 .. inSize`), pads from `rng`.
    pub fn input(&self, copies: &[Vec<B>], rng: &mut XofRng) -> Result<Vec<B>, SidecarError> {
        let c = &self.circuit;
        if copies.len() != self.n || copies.iter().any(|v| v.len() + 1 != c.in_size) {
            return Err(SidecarError::Witness("copy count or slot count"));
        }
        let mut input = vec![B::ZERO; 1usize << self.params.log_deg];
        for pad in &mut input[..self.one_wire] {
            *pad = B::sample_rng(rng);
        }
        input[self.one_wire] = B::ONE;
        for (i, slots) in copies.iter().enumerate() {
            for (s, &v) in slots.iter().enumerate() {
                input[self.one_wire + c.shift(c.in_size, i, s + 1)] = v;
            }
        }
        Ok(input)
    }

    /// The public bits of every copy, in the order the verifier pins them.
    pub fn public_bits(&self, input: &[B]) -> Vec<bool> {
        let c = &self.circuit;
        let mut out = Vec::with_capacity(self.n * c.pub_bits.len());
        for i in 0..self.n {
            for &s in &c.pub_bits {
                out.push(input[self.one_wire + c.shift(c.in_size, i, s)] == B::ONE);
            }
        }
        out
    }

    pub fn prove<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>), SidecarError> {
        let mut input = self.input(copies, rng)?;
        let pub_bits = self.public_bits(&input);
        let masks = QuadGkrMasks::<S>::sample_and_write_log_ins(
            self.template.log_ins(),
            self.gkr_mask_base,
            &mut input,
            rng,
        )?;
        let (z1_pows, z2_pows, layers_vals, commitment, state, mut t) = {
            let (com, state) = basefold::commit::<S>(&self.params, input.clone(), rng)?;
            let mut t = self.transcript(&pub_bits);
            t.absorb(b"root", &com.root);
            let z1 = B::sample_transcript(&mut t);
            let z2 = B::sample_transcript(&mut t);
            let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
            (z1p, z2p, input, com, state, t)
        };
        let layers = make_layer_views(&self.template, &z1_pows, &z2_pows, Some(&pub_bits[..]));
        let vals = eval_all(&layers, layers_vals);
        if vals[0].iter().any(|v| !v.is_zero()) {
            return Err(SidecarError::Witness("the circuit does not hold on this witness"));
        }
        let (gkr, lin) = quad_gkr::prove_layers(self.one_wire, &layers, &vals, &masks, &mut t)?;
        let bf = basefold::open(&state, &lin.weights, lin.claim, &mut t)?;
        Ok((pub_bits, SidecarProof { commitment, gkr, basefold: bf }))
    }

    pub fn verify<S: Scalar<Base = B>>(&self, pub_bits: &[bool], proof: &SidecarProof<S>) -> Result<(), SidecarError> {
        if pub_bits.len() != self.n * self.circuit.pub_bits.len() {
            return Err(SidecarError::PublicInput("public bit count"));
        }
        let mut t = self.transcript(pub_bits);
        t.absorb(b"root", &proof.commitment.root);
        let z1 = B::sample_transcript(&mut t);
        let z2 = B::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
        let layers = make_layer_views(&self.template, &z1p, &z2p, Some(pub_bits));
        let lin = quad_gkr::verify_layers(self.one_wire, &layers, self.gkr_mask_base, &proof.gkr, &mut t)?;
        basefold::verify(&self.params, &proof.commitment, &lin.weights, lin.claim, &proof.basefold, &mut t)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Fp25519, Fp25519Ext2};
    use crate::qcir::tests::toy_bytes;

    fn roundtrip<S: Scalar<Base = Fp25519>>(profile: CircleP256Profile) {
        let n = 5;
        let sc = Sidecar::<Fp25519>::new::<S>(&toy_bytes(), n, profile).unwrap();
        let copies: Vec<Vec<Fp25519>> = (0..n).map(|_| vec![Fp25519::from_u64(2), Fp25519::from_u64(3)]).collect();
        let mut rng = XofRng::from_seed([0x5c; 32]);
        let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
        sc.verify(&pubs, &proof).unwrap();
        let mut bad = copies.clone();
        bad[3][1] = Fp25519::from_u64(4);
        assert!(matches!(sc.prove::<S>(&bad, &mut rng), Err(SidecarError::Witness(_))));
    }

    #[test]
    fn qcr1_sidecar_roundtrip_over_ecfft_25519() {
        roundtrip::<Fp25519>(CircleP256Profile::Everyday80);
        roundtrip::<Fp25519Ext2>(CircleP256Profile::Standard128);
    }
}
