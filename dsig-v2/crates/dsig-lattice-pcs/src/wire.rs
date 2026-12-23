//! Wire format of a 2-tier `Ring71` [`OuterLab71Proof`] (`wire.rs`).
//!
//! Every count is fixed by the public parameters and [`ColumnKind`], so [`OuterLab71Proof::from_bytes`]
//! rejects any string with wrong length, non-canonical field elements, or malformed encodings.

use alloc::vec::Vec;

use dsig_field::ext5::{EXT_BYTES, Ext5};

use crate::fastbool::FastBoolProjectionProof;
use crate::outer_lab::OuterLabProof;
use crate::params::{OuterLab71Params, ColumnKind};
use crate::prover::OuterLab71Proof;
use crate::ring71::{CHAL71_MAX_TRIALS, RING71_WIRE_BYTES, Ring71Coeff};
use crate::sumcheck::OpeningSumcheckMsgs;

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

    fn ring71(&mut self) -> Option<Ring71Coeff> {
        Ring71Coeff::from_wire_bytes(self.take(RING71_WIRE_BYTES)?.try_into().ok()?)
    }
}

fn put_exts(out: &mut Vec<u8>, xs: &[Ext5]) {
    for x in xs {
        out.extend_from_slice(&x.to_bytes());
    }
}

impl OuterLab71Proof {
    /// The proof's wire encoding ([`Self::wire_bytes`] bytes).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.push(self.kind.tag());
        if let Some(w) = self.weight {
            out.extend_from_slice(&w.to_le_bytes());
        }
        if let Some(ref fb) = self.fastbool_proj {
            out.extend_from_slice(&fb.to_bytes());
        }
        match &self.sumcheck_msgs {
            OpeningSumcheckMsgs::Deg2(rounds) => {
                for m in rounds {
                    put_exts(&mut out, m);
                }
            }
            OpeningSumcheckMsgs::Deg4(rounds) => {
                for m in rounds {
                    put_exts(&mut out, m);
                }
            }
        }
        put_exts(&mut out, &[self.sumcheck_final]);
        put_exts(&mut out, &self.row_evals);
        for e in &self.u_v {
            out.extend_from_slice(&e.to_wire_bytes());
        }
        out.push(self.row_fold_nonce);
        out.extend_from_slice(&self.outer_lab.to_bytes());
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    /// Decode a proof for a column of `kind` under `params`.
    pub fn from_bytes(params: &OuterLab71Params, kind: ColumnKind, bytes: &[u8]) -> Option<Self> {
        let s = &params.shape;
        if !s.supports(kind) {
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
        let fastbool_proj = if kind == ColumnKind::Bit {
            Some(FastBoolProjectionProof::from_bytes(r.take(FastBoolProjectionProof::WIRE_BYTES)?)?)
        } else {
            None
        };
        let sumcheck_msgs = if kind == ColumnKind::Ternary {
            let rounds = (0..s.num_vars)
                .map(|_| Some([r.ext()?, r.ext()?, r.ext()?, r.ext()?]))
                .collect::<Option<Vec<_>>>()?;
            OpeningSumcheckMsgs::Deg4(rounds)
        } else {
            let rounds = (0..s.num_vars)
                .map(|_| Some([r.ext()?, r.ext()?]))
                .collect::<Option<Vec<_>>>()?;
            OpeningSumcheckMsgs::Deg2(rounds)
        };
        let sumcheck_final = r.ext()?;
        let row_evals = (0..s.m_rows).map(|_| r.ext()).collect::<Option<Vec<_>>>()?;
        let u_v = (0..s.kappa_v).map(|_| r.ring71()).collect::<Option<Vec<_>>>()?;
        let row_fold_nonce = *r.take(1)?.first()?;
        if row_fold_nonce >= CHAL71_MAX_TRIALS {
            return None;
        }
        let (plan, _) = params.lab_for(kind);
        let outer_lab = OuterLabProof::from_bytes(plan, r.0)?;
        Some(Self {
            kind,
            weight,
            fastbool_proj,
            sumcheck_msgs,
            sumcheck_final,
            row_evals,
            u_v,
            row_fold_nonce,
            outer_lab,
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
    use crate::fastbool::FASTBOOL_MAX_RETRIES;
    use crate::prover::prove_open;
    use crate::verifier::verify_open;
    use crate::ring71::SecurityTier;

    #[test]
    fn proof_bytes_roundtrip_and_malformed_strings_are_rejected() {
        let mut rng = SplitMix64::new(31);
        for kind in [ColumnKind::Bit, ColumnKind::GeneralFp] {
            let nv = 13;
            let params = OuterLab71Params::setup_for_tier(nv, SecurityTier::Everyday80, [9u8; 32]).unwrap();
            let st = if kind == ColumnKind::Bit {
                let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
                commit_bits_packed(&params, &words, [1u8; 32])
            } else {
                let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
                commit_fp(&params, &evals, [1u8; 32])
            };
            let point: Vec<Ext5> = (0..nv).map(|_| rng.ext5()).collect();
            let (v, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"wire")).unwrap();
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), proof.wire_bytes());
            let back = OuterLab71Proof::from_bytes(&params, kind, &bytes).unwrap();
            assert_eq!(back, proof);
            verify_open(&params, &st.root, &point, v, kind, None, &back, &mut Transcript::new(b"wire")).unwrap();

            assert!(OuterLab71Proof::from_bytes(&params, kind, &bytes[..bytes.len() - 1]).is_none());
            let mut long = bytes.clone();
            long.push(0);
            assert!(OuterLab71Proof::from_bytes(&params, kind, &long).is_none());
            let other = if kind == ColumnKind::Bit { ColumnKind::GeneralFp } else { ColumnKind::Bit };
            assert!(OuterLab71Proof::from_bytes(&params, other, &bytes).is_none());
            let off = 1
                + if kind.has_weight_claim() { 16 } else { 0 }
                + if kind == ColumnKind::Bit { FastBoolProjectionProof::WIRE_BYTES } else { 0 };
            let mut bad = bytes.clone();
            bad[off..off + 8].fill(0xff);
            assert!(OuterLab71Proof::from_bytes(&params, kind, &bad).is_none());

            if kind == ColumnKind::Bit {
                let mut bad_retry = proof.clone();
                bad_retry.fastbool_proj.as_mut().unwrap().retry = FASTBOOL_MAX_RETRIES;
                assert!(OuterLab71Proof::from_bytes(&params, kind, &bad_retry.to_bytes()).is_none());
            }

            let mut bad_row_nonce = proof.clone();
            bad_row_nonce.row_fold_nonce = CHAL71_MAX_TRIALS;
            assert!(OuterLab71Proof::from_bytes(&params, kind, &bad_row_nonce.to_bytes()).is_none());
        }
    }
}
