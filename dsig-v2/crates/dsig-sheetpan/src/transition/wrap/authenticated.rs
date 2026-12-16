//! Prove the entire ThreeStage PCS opening. The prefix must supply
//! the aligned state, commitment root and evaluation claim.
use super::super::prefix::FoldProfile;
use super::{
    TREE_BASE, branch, fold_arith, leaves,
    opening::Key,
    pathdata, selector,
    successor::{self, Scope},
    sumcheck,
    transcript::Ports,
    twiddle,
};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinDigest, BinExt as E, BinPcsParams};
use dsig_slab::{Claim, Layout, SlabOpening, word_ops::ShiftOp};

pub(super) const SEGMENTS: [(&str, usize); 4] = [
    ("route", 18),
    ("branches", 20),
    ("affine", 24),
    ("twiddles", 18),
];
const PROFILE: FoldProfile = FoldProfile::ThreeStage;
use super::{DEPTHS, DRAWS as N, HEIGHTS};

pub struct AuthenticatedOpening {
    key: Key,
    params: BinPcsParams,
}
fn pins(state: [u64; 25], root: &BinDigest, claim: &Claim) -> Result<Vec<u64>, String> {
    if claim.0.len() != 29 {
        return Err("expected 29 coordinates".into());
    }
    let mut out = state.to_vec();
    out.extend(
        root.chunks_exact(8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap())),
    );
    out.extend(sumcheck::pins(&claim.0, claim.1));
    Ok(out)
}
impl AuthenticatedOpening {
    pub fn register() -> Result<Self, String> {
        let params = PROFILE.params(29)?;
        let key = successor::assemble(
            PROFILE,
            &params,
            [0; 25],
            &(vec![E::ZERO; 29], E::ZERO),
            &successor::dummy(&params),
            Scope::Register,
        )?
        .key;
        Ok(Self { key, params })
    }
    pub fn prove(
        &self,
        state: [u64; 25],
        claim: &Claim,
        op: &SlabOpening,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        let a = successor::assemble(PROFILE, &self.params, state, claim, op, Scope::Authenticate)?;
        if !self.key.same_registration(&a.key) {
            return Err("SFA1 wiring drift".into());
        }
        self.key
            .prove_values(&pins(state, &op.commitment.root, claim)?, a.words, seed)
    }
    pub fn verify(
        &self,
        state: [u64; 25],
        root: &BinDigest,
        claim: &Claim,
        packet: &[u8],
    ) -> Result<(), String> {
        self.key.verify_values(&pins(state, root, claim)?, packet)
    }
}

pub(super) fn wire(
    layout: &Layout,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    p: &BinPcsParams,
    op: &SlabOpening,
    t: &Ports,
    registration: bool,
) -> Result<(), String> {
    if p.queries != N
        || p.fold_schedule != DEPTHS
        || p.stage_leaf_bits() != HEIGHTS
        || p.word_vars + p.log_inv_rate != 27
    {
        return Err("ThreeStage profile does not fit the opening circuit".into());
    }
    if t.calls > TREE_BASE
        || t.folds.len() != 14
        || t.raw_queries.len() != N
        || op.pcs.inner_roots.len() != 2
    {
        return Err("invalid ThreeStage ports".into());
    }
    let id = |s: &str| layout.id(s).unwrap();
    let route = id("route");
    let affine = id("affine");
    let data = layout.word_range(t.seg).start;
    // Drop only the inner roots. Each is absorbed in the transcript
    // and constrained against the corresponding tree at all draws.
    let inner = (0..2).flat_map(|i| {
        let off = data + t.inner_root_word + 8 * i;
        off..off + 6
    });
    let prefix = (data + t.state_word..data + t.state_word + 25)
        .chain(data + t.root_word..data + t.root_word + 6);
    let claim = (0..29)
        .flat_map(|i| {
            let start = data + sumcheck::POINT_WORD + 8 * i;
            start..start + 5
        })
        .chain(data + sumcheck::VALUE_WORD..data + sumcheck::VALUE_WORD + 5);
    if spec.dynamic_positions.len() != 193
        || !spec.dynamic_positions[..31].iter().copied().eq(prefix)
        || !spec.dynamic_positions[43..].iter().copied().eq(claim)
        || !spec.dynamic_positions[31..43].iter().copied().eq(inner)
    {
        return Err("unexpected root pin layout".into());
    }
    spec.dynamic_positions.drain(31..43);
    let mut link = |src_seg,
                    src_word_base,
                    src_stride_log,
                    dst_seg,
                    dst_word_base,
                    dst_stride_log,
                    count,
                    width| {
        spec.link_ranges.push(LinkRangeRule {
            src_seg,
            src_word_base,
            src_stride_log,
            dst_seg,
            dst_word_base,
            dst_stride_log,
            count,
            word_pairs: (0..width).map(|i| (i, i)).collect(),
        });
    };
    link(t.seg, t.query_word, 0, route, 0, 5, N, 1);
    link(t.seg, t.alpha_word, 6, affine, fold_arith::ALPHA, 3, 14, 5);
    link(t.seg, t.beta_word, 3, affine, fold_arith::BETA, 3, 14, 5);
    link(
        affine,
        fold_arith::OUT[2] * 8,
        fold_arith::STRIDE,
        id("reads"),
        0,
        3,
        N,
        5,
    );
    let mut indices = StructWordRegion::new(route, 7, 5);
    let start = layout.word_range(route).start;
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        words[start + q * 32] = raw;
    }
    for (stage, height) in HEIGHTS.into_iter().enumerate() {
        let shift = HEIGHTS[0] - height;
        let mask = (1u64 << height) - 1;
        let root = if stage == 0 {
            t.root_word
        } else {
            t.inner_root_word + (stage - 1) * 8
        };
        let dst = 4 + 6 * stage;
        link(t.seg, root, 0, route, dst, 0, 1, 6);
        link(route, dst, 5, route, dst + 32, 5, N - 1, 6);
        indices.push_and(
            0,
            N,
            L::from_const(mask),
            L::zero().with_term(T::same(
                0,
                if shift == 0 {
                    ShiftOp::Id
                } else {
                    ShiftOp::Srl(shift as u8)
                },
            )),
            L::same(1 + stage as u32),
        );
        for (q, &raw) in t.raw_queries.iter().enumerate() {
            let lane = start + q * 32;
            words[lane + 1 + stage] = (raw >> shift) & mask;
            words.copy_within(data + root..data + root + 6, lane + dst);
        }
    }
    spec.word_regions.push(indices);
    let paths = if registration {
        pathdata::dummy()
    } else {
        pathdata::build(layout, words, p, &op.pcs, &t.raw_queries, &t.folds)?
    };
    leaves::build(layout, words, spec)?;
    branch::build(layout, words, spec, &paths)?;
    twiddle::build(layout, words, spec)?;
    fold_arith::build(layout, words, spec, &t.folds)?;
    selector::build(layout, words, spec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::wire::Reader;
    use dsig_slab::Bits;
    #[test]
    #[ignore = "DWW_SFX_DIR native differential"]
    fn actual_authenticated_opening() {
        let path = std::path::PathBuf::from(std::env::var_os("DWW_SFX_DIR").unwrap());
        let bytes = std::fs::read(path.join("three.sfx")).unwrap();
        let mut r = Reader::new(&bytes);
        r.tag(b"SFX1").unwrap();
        let state = std::array::from_fn(|_| r.word().unwrap());
        let claim = (r.exts(29).unwrap(), r.ext().unwrap());
        let op = SlabOpening::from_bytes(r.rest()).unwrap();
        let root = op.commitment.root;
        let key = AuthenticatedOpening::register().unwrap();
        let a = successor::assemble(
            PROFILE,
            &key.params,
            state,
            &claim,
            &op,
            Scope::Authenticate,
        )
        .unwrap();
        assert!(key.key.same_registration(&a.key));
        let spec = &a.key.spec;
        let layout = &a.key.layout;
        eprintln!(
            "SFA1 vars={} pins={} ranges={} triples={}",
            layout.bit_vars(),
            spec.dynamic_positions.len(),
            spec.link_ranges.len(),
            spec.link_triples.len()
        );
        let values = pins(state, &root, &claim).unwrap();
        spec.check_witness(
            &Bits {
                layout,
                words: &a.words,
            },
            &values,
        )
        .unwrap();
        let start = std::time::Instant::now();
        let packet = key.key.prove_values(&values, a.words, [63; 32]).unwrap();
        let prove = start.elapsed();
        key.verify(state, &root, &claim, &packet).unwrap();
        eprintln!(
            "SFA1 {} B issue {prove:?} verify {:?}",
            packet.len(),
            start.elapsed() - prove
        );
        let mut wrong = state;
        wrong[24] ^= 1;
        assert!(key.verify(wrong, &root, &claim, &packet).is_err());
        let mut wrong = root;
        wrong[0] ^= 1;
        assert!(key.verify(state, &wrong, &claim, &packet).is_err());
        assert!(
            key.verify(state, &root, &(claim.0.clone(), claim.1 ^ E::ONE), &packet)
                .is_err()
        );
        let mut bad = op.clone();
        bad.pcs.openings.clear();
        assert!(key.prove(state, &claim, &bad, [64; 32]).is_err());
        // Mutate each stage separately, then reorder a correctly sized
        // frontier, and modify a base leaf.
        // No failed conversion counts as a verifier refusal.
        for stage in 0..3 {
            let mut bad = op.clone();
            bad.pcs.openings[stage].siblings[0][0] ^= 1;
            let proof = key
                .prove(state, &claim, &bad, [65 + stage as u8; 32])
                .unwrap();
            let err = key.verify(state, &root, &claim, &proof).unwrap_err();
            eprintln!("stage {stage} sibling, {} B refused {err}", proof.len());
        }
        let mut swapped = op.clone();
        swapped.pcs.openings[1].siblings.swap(0, 1);
        let mut leaf = op.clone();
        leaf.pcs.openings[0].base_fibers[0].0 ^= 1;
        for (case, bad) in [("swapped", swapped), ("base", leaf)] {
            let proof = key.prove(state, &claim, &bad, [68; 32]).unwrap();
            let err = key.verify(state, &root, &claim, &proof).unwrap_err();
            eprintln!("{case} {} B refused {err}", proof.len());
        }
        // A different nonce changes all query shapes, so exercise the
        // regenerated work check in the terminal proof's dedicated test.
    }
}
