//! Wire format of an [`AkitaProof`] (`wire.rs`).
//!
//! The encoding carries no lengths: every count is fixed by the public shape, the column kind
//! and the `LaBRADOR` schedule, so [`AkitaProof::from_bytes`] takes the parameters and rejects any
//! string whose length is not exactly the one they imply. The only self-describing part is the
//! final `LaBRADOR` witness, whose first byte is its coefficient width
//! ([`crate::labrador::pack_final_witness`]). [`AkitaProof::to_bytes`] produces exactly
//! [`AkitaProof::wire_bytes`] bytes.

use dsig_field::ext5::{EXT_BYTES, Ext5};

use crate::commit::AkitaCommitment;
use crate::labrador::{LAB_ARITY, LIN_LANES, LabradorProof, LabradorRoundProof, default_schedule};
use crate::params::{AkitaParams, COMMIT_WIRE_BYTES, ColumnKind};
use crate::prover::AkitaProof;
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Ntt};
use crate::sumcheck::{Deg3RoundMsg, FOLD_LANES};

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n)?;
        self.0 = tail;
        Some(head)
    }

    fn ext(&mut self) -> Option<Ext5> {
        Ext5::from_bytes(self.take(EXT_BYTES)?.try_into().ok()?)
    }

    fn e4(&mut self) -> Option<[Ext5; 4]> {
        Some([self.ext()?, self.ext()?, self.ext()?, self.ext()?])
    }

    fn ring(&mut self) -> Option<Ring64Ntt> {
        Ring64Ntt::from_wire_bytes(self.take(RING_WIRE_BYTES)?.try_into().ok()?)
    }

    fn commitment(&mut self) -> Option<AkitaCommitment> {
        AkitaCommitment::from_wire_bytes(self.take(COMMIT_WIRE_BYTES)?.try_into().ok()?)
    }

    fn commitments<const K: usize>(&mut self) -> Option<[AkitaCommitment; K]> {
        let mut out = [AkitaCommitment::ZERO; K];
        for c in &mut out {
            *c = self.commitment()?;
        }
        Some(out)
    }
}

fn put_exts(out: &mut Vec<u8>, xs: &[Ext5]) {
    for x in xs {
        out.extend_from_slice(&x.to_bytes());
    }
}

impl AkitaProof {
    /// The proof's wire encoding ([`Self::wire_bytes`] bytes).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.push(self.kind.tag());
        if let Some(w) = self.weight {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for m in &self.sumcheck_msgs {
            put_exts(&mut out, &m.0);
        }
        put_exts(&mut out, &self.sumcheck_p4);
        put_exts(&mut out, &[self.sumcheck_final]);
        for e4 in &self.tier0_e4 {
            put_exts(&mut out, e4);
        }
        for c in &self.t2_folded {
            out.extend_from_slice(&c.to_wire_bytes());
        }
        for e4 in self.tier1_e4.iter().flatten() {
            put_exts(&mut out, e4);
        }
        for c in &self.t1_folded {
            out.extend_from_slice(&c.to_wire_bytes());
        }
        for ring in self.eval_rings.iter().flatten() {
            out.extend_from_slice(&ring.to_wire_bytes());
        }
        let lab = &self.labrador;
        for c in &lab.initial_blocks {
            out.extend_from_slice(&c.to_wire_bytes());
        }
        for round in &lab.rounds {
            for ring in round.laurent_cross.iter().flatten() {
                out.extend_from_slice(&ring.to_wire_bytes());
            }
            for c in round.next_blocks.iter().flatten() {
                out.extend_from_slice(&c.to_wire_bytes());
            }
        }
        out.extend_from_slice(&lab.final_witness);
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    /// Decode a proof for a column of `kind` under `params`. `None` unless `bytes` is exactly one
    /// well-formed encoding: canonical field elements, and the length the shape implies. The
    /// final witness is kept as bytes; its width and norm are checked by the verifier.
    pub fn from_bytes(params: &AkitaParams, kind: ColumnKind, bytes: &[u8]) -> Option<Self> {
        let shape = params.shape;
        if !shape.supports(kind) {
            return None;
        }
        let mut r = Reader(bytes);
        if r.take(1)? != [kind.tag()] {
            return None;
        }
        let weight = if kind.has_weight_claim() {
            Some(u128::from_le_bytes(r.take(16)?.try_into().ok()?))
        } else {
            None
        };
        let sumcheck_msgs = (0..shape.num_vars)
            .map(|_| Some(Deg3RoundMsg([r.ext()?, r.ext()?, r.ext()?])))
            .collect::<Option<Vec<_>>>()?;
        let p4 = if kind == ColumnKind::Ternary { shape.num_vars } else { 0 };
        let sumcheck_p4 = (0..p4).map(|_| r.ext()).collect::<Option<Vec<_>>>()?;
        let sumcheck_final = r.ext()?;
        let tier0_e4 = (0..shape.d0).map(|_| r.e4()).collect::<Option<Vec<_>>>()?;
        let t2_folded = r.commitments::<FOLD_LANES>()?;
        let mut tier1_e4: [Vec<[Ext5; 4]>; FOLD_LANES] = core::array::from_fn(|_| Vec::with_capacity(shape.d1));
        for lane in &mut tier1_e4 {
            for _ in 0..shape.d1 {
                lane.push(r.e4()?);
            }
        }
        let t1_folded = r.commitments::<FOLD_LANES>()?;
        let mut eval_rings = [[Ring64Ntt::ZERO; 3]; FOLD_LANES];
        for ring in eval_rings.iter_mut().flatten() {
            *ring = r.ring()?;
        }

        let schedule = default_schedule(shape.labrador_witness_len(kind));
        let initial_blocks = r.commitments::<LAB_ARITY>()?.to_vec();
        let mut rounds = Vec::with_capacity(schedule.len());
        for rnd in 0..schedule.len() {
            let mut laurent_cross: [Vec<Ring64Ntt>; LIN_LANES] =
                core::array::from_fn(|_| Vec::with_capacity(2 * LAB_ARITY - 2));
            for lane in &mut laurent_cross {
                for _ in 0..2 * LAB_ARITY - 2 {
                    lane.push(r.ring()?);
                }
            }
            let next_blocks =
                if rnd + 1 == schedule.len() { None } else { Some(r.commitments::<LAB_ARITY>()?.to_vec()) };
            rounds.push(LabradorRoundProof { laurent_cross, next_blocks });
        }
        // Width byte, then `bw` rings of `64 * width` bits each.
        let bw = *schedule.last()?;
        let width = *r.0.first()? as usize;
        let final_witness = r.take(1 + bw * RING_DIM * width / 8)?.to_vec();
        if !r.0.is_empty() {
            return None;
        }
        Some(Self {
            kind,
            weight,
            sumcheck_msgs,
            sumcheck_p4,
            sumcheck_final,
            tier0_e4,
            t2_folded,
            tier1_e4,
            t1_folded,
            eval_rings,
            labrador: LabradorProof { initial_blocks, rounds, final_witness },
        })
    }
}

#[cfg(test)]
mod tests {
    use dsig_field::fp::Fp;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;
    use crate::commit::{commit_bits_packed, commit_fp};
    use crate::prover::prove_open;
    use crate::verifier::verify_open;

    #[test]
    fn proof_bytes_roundtrip_and_malformed_strings_are_rejected() {
        let mut rng = SplitMix64::new(31);
        for kind in [ColumnKind::Bit, ColumnKind::GeneralFp] {
            let nv = 13;
            let params = AkitaParams::setup(nv, [9u8; 32]).unwrap();
            let st = if kind == ColumnKind::Bit {
                let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
                commit_bits_packed(&params, &words, [1u8; 32])
            } else {
                let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
                commit_fp(&params, &evals, [1u8; 32])
            };
            let point: Vec<Ext5> = (0..nv).map(|_| rng.ext5()).collect();
            let (v, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"wire"));
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), proof.wire_bytes());
            let back = AkitaProof::from_bytes(&params, kind, &bytes).unwrap();
            assert_eq!(back, proof);
            verify_open(&params, &st.root, &point, v, kind, None, &back, &mut Transcript::new(b"wire")).unwrap();

            // One byte short, one byte long, the other kind's tag, and a non-canonical field
            // element (all ones in the first sumcheck limb) do not decode.
            assert!(AkitaProof::from_bytes(&params, kind, &bytes[..bytes.len() - 1]).is_none());
            let mut long = bytes.clone();
            long.push(0);
            assert!(AkitaProof::from_bytes(&params, kind, &long).is_none());
            let other = if kind == ColumnKind::Bit { ColumnKind::GeneralFp } else { ColumnKind::Bit };
            assert!(AkitaProof::from_bytes(&params, other, &bytes).is_none());
            let off = 1 + if kind.has_weight_claim() { 16 } else { 0 };
            let mut bad = bytes.clone();
            bad[off..off + 8].fill(0xff);
            assert!(AkitaProof::from_bytes(&params, kind, &bad).is_none());
            // A flipped byte that still decodes is a different proof, and it does not verify.
            let mut flipped = bytes.clone();
            let last = flipped.len() - 1;
            flipped[last] ^= 1;
            if let Some(p) = AkitaProof::from_bytes(&params, kind, &flipped) {
                assert_ne!(p, proof);
                assert!(verify_open(&params, &st.root, &point, v, kind, None, &p, &mut Transcript::new(b"wire")).is_err());
            }
        }
    }
}
