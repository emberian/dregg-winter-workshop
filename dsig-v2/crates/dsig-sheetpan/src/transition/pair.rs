//! The binary join ends in a single PCS claim. Both child reductions
//! and the four shared boundary claims precede fresh mixing challenges.
//! The selector is the last coordinate of the joint table.
use super::*;
use crate::structured::verify_quad_inner;
use crate::unified::{LABEL_UNI_INNER, LABEL_UNI_VAL, inner_stream};
use dsig_binfield::poly::eq_eval;

pub(super) struct Binary<'a> {
    pub views: &'a [View<'a>],
    pub boundary: Vec<Claim>,
}
impl Binary<'_> {
    fn mix(&self, t: &mut BinTranscript) -> (BinExt, Vec<BinExt>) {
        t.absorb_count(b"sheetpan/fan-in", self.boundary.len());
        for (point, value) in &self.boundary {
            t.absorb_ext(b"sheetpan/boundary-point", point);
            t.absorb_ext(b"sheetpan/boundary-value", &[*value]);
        }
        (t.challenge_ext(), t.challenge_exts(self.boundary.len()))
    }
}

impl CoProver for Binary<'_> {
    type Proof = Vec<UnifiedStepProof>;
    type Error = String;
    fn prove(
        &self,
        table: &Bits<'_>,
        _: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(Self::Proof, Vec<Claim>), String> {
        let (mut proofs, (rounds, point, value)) = inner_stream::binary_inner(
            table.words,
            &self.boundary,
            t,
            |i, words, t, w| {
                let view = &self.views[i];
                let layout = &view.vk.layout;
                view.unified(&[])
                    .prove_prefix(&Bits { layout, words }, t, w)
                    .map_err(reason)
            },
            |t| self.mix(t),
        )?;
        t.absorb_ext(LABEL_UNI_VAL, &[value]);
        proofs[0].inner = rounds;
        proofs[0].table_val = value;
        Ok((proofs, vec![(point, value)]))
    }
}

impl CoVerifier for Binary<'_> {
    type Proof = Vec<UnifiedStepProof>;
    type Error = String;
    fn verify(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, String> {
        let [left, right] = proof.as_slice() else {
            return Err("expected two reductions".into());
        };
        if !right.inner.is_empty() || right.table_val != BinExt::ZERO {
            return Err("second inner proof".into());
        }
        let a = self.views[0].unified(&[]);
        let b = self.views[1].unified(&[]);
        let (x, w0) = a
            .verify_prefix(&self.views[0].vk.layout, left, t)
            .map_err(reason)?;
        let (y, w1) = b
            .verify_prefix(&self.views[1].vk.layout, right, t)
            .map_err(reason)?;
        let (mix, coeffs) = self.mix(t);
        let mut target = x ^ (mix * y);
        for ((_, v), c) in self.boundary.iter().zip(&coeffs) {
            target ^= *v * *c;
        }
        let (rho, final_value) =
            verify_quad_inner(target, &left.inner, layout.bit_vars(), LABEL_UNI_INNER, t)
                .ok_or("joint round count")?;
        t.absorb_ext(LABEL_UNI_VAL, &[left.table_val]);
        let (&s, low) = rho.split_last().ok_or("empty point")?;
        let mut weight = (BinExt::ONE ^ s) * w0(low) ^ (mix * s) * w1(low);
        for ((z, _), c) in self.boundary.iter().zip(coeffs) {
            weight ^= eq_eval(z, &rho) * c;
        }
        if weight * left.table_val != final_value {
            return Err("joint inner equation".into());
        }
        Ok(vec![(rho, left.table_val)])
    }
}
