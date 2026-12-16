//! The binary join ends in a single PCS claim. Both child reductions
//! and the four shared boundary claims precede fresh mixing challenges.
//! The selector is the last coordinate of the joint table.
use super::*;
use crate::structured::verify_quad_inner;
use crate::unified::{LABEL_UNI_INNER, LABEL_UNI_VAL, add_prior_claim, prove_quad_bits_par};
use dsig_binfield::{ext::scale_slice, poly::eq_eval};
use dsig_field::par;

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
        let width = 1usize << self.views[0].vk.layout.bit_vars();
        let mut w = vec![BinExt::ZERO; 2 * width];
        let mut proofs = Vec::with_capacity(2);
        for (i, view) in self.views.iter().enumerate() {
            let layout = &view.vk.layout;
            let words = &table.words[i * layout.words()..(i + 1) * layout.words()];
            proofs.push(
                view.unified(&[])
                    .prove_prefix(
                        &Bits { layout, words },
                        t,
                        &mut w[i * width..(i + 1) * width],
                    )
                    .map_err(reason)?,
            );
        }
        let (mix, coeffs) = self.mix(t);
        par::for_each_aligned_chunk_mut(&mut w[width..], 4096, 4, |_, chunk| {
            let mut scratch = vec![BinExt::ZERO; 4096];
            for block in chunk.chunks_exact_mut(4096) {
                scale_slice(mix, block, &mut scratch);
                block.copy_from_slice(&scratch);
            }
        });
        for ((z, _), c) in self.boundary.iter().zip(coeffs) {
            add_prior_claim(&mut w, z, c);
        }
        let (rounds, point, value) = prove_quad_bits_par(w, table.words, LABEL_UNI_INNER, t);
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
