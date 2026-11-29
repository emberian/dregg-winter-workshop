//! A bare prime-field claim as a coprocessor: `seg~(r_p) = v_p` over `Ext5` for the bits of one
//! segment, by the BitZ bridge ([`dsig_ring_switch::bitz_bridge`]). The bridge reduces the claim
//! to one `GF(2^320)` claim on the same segment, which joins the table's opening. Its mask table
//! is committed and opened inside the bridge proof.

use dsig_binfield::BinTranscript;
use dsig_field::Ext5;
use dsig_field::rng::XofRng;
use dsig_ring_switch::bitz_bridge::{self, BitzError, BitzParams, BitzProof};

use crate::layout::{Layout, SegId};
use crate::spine::{Claim, CoProver, CoVerifier, Bits};

/// The claim `seg~(r_p) = v_p` (`r_p[i]` binds index bit `i` of the segment).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ext5Claim {
    pub seg: SegId,
    pub r_p: Vec<Ext5>,
    pub v_p: Ext5,
}

impl Ext5Claim {
    /// The true claim at `r_p` for the bits in `table`.
    pub fn of(table: &Bits<'_>, seg: SegId, r_p: Vec<Ext5>) -> Result<Self, BitzError> {
        let params = BitzParams::new(table.layout.segment(seg).vars)?;
        if r_p.len() != params.log_n {
            return Err(BitzError::Shape);
        }
        let v_p = bitz_bridge::ext5_eval(&params, table.segment(seg), &r_p);
        Ok(Self { seg, r_p, v_p })
    }
}

/// Run the bridge for `seg~(r_p)` and return the value it proves with the lifted claim.
pub(crate) fn bridge_prove(
    table: &Bits<'_>,
    seg: SegId,
    r_p: &[Ext5],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(Ext5, BitzProof, Claim), BitzError> {
    let params = BitzParams::new(table.layout.segment(seg).vars)?;
    let (v_p, proof, (z, value)) = bitz_bridge::prove(&params, table.segment(seg), r_p, rng, t)?;
    Ok((v_p, proof, (table.layout.lift(seg, &z), value)))
}

pub(crate) fn bridge_verify(
    layout: &Layout,
    seg: SegId,
    r_p: &[Ext5],
    v_p: Ext5,
    proof: &BitzProof,
    t: &mut BinTranscript,
) -> Result<Claim, BitzError> {
    let params = BitzParams::new(layout.segment(seg).vars)?;
    let (z, value) = bitz_bridge::verify(&params, r_p, v_p, proof, t)?;
    Ok((layout.lift(seg, &z), value))
}

impl CoProver for Ext5Claim {
    type Proof = BitzProof;
    type Error = BitzError;

    /// Proves the segment's true value at `r_p`; if `self.v_p` is not that value the verifier
    /// rejects the result.
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(BitzProof, Vec<Claim>), BitzError> {
        let (_, proof, claim) = bridge_prove(table, self.seg, &self.r_p, rng, t)?;
        Ok((proof, vec![claim]))
    }
}

impl CoVerifier for Ext5Claim {
    type Proof = BitzProof;
    type Error = BitzError;

    fn verify(&self, layout: &Layout, proof: &BitzProof, t: &mut BinTranscript) -> Result<Vec<Claim>, BitzError> {
        Ok(vec![bridge_verify(layout, self.seg, &self.r_p, self.v_p, proof, t)?])
    }
}
