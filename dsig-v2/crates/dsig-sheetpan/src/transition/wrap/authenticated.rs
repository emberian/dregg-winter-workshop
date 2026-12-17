//! Prove the entire ThreeStage PCS opening. The prefix must supply
//! the aligned state, commitment root and evaluation claim.
use super::super::prefix::FoldProfile;
use super::{
    branch, fold_arith, leaves,
    opening::Key,
    pathdata, selector,
    successor::{self, Scope},
    sumcheck,
    transcript::Ports,
    twiddle,
};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinDigest, BinExt as E, BinPcsParams, BinTarget};
use dsig_slab::{Claim, Layout, SlabOpening, word_ops::ShiftOp};

pub(super) const SEGMENTS: [(&str, usize); 4] = [
    ("route", 18),
    ("branches", 20),
    ("affine", 24),
    ("twiddles", 18),
];
const PROFILE: FoldProfile = FoldProfile::ThreeStage;
use super::INSTANCES;
#[cfg(test)]
use super::{DRAWS, HEIGHTS};

/// Registered parameters fix every row before assigning a witness.
/// Hash the packed base payload or all five limbs of each extension.
/// Each payload is followed by the address and sponge padding.
#[derive(Clone, Copy)]
pub(super) struct PathLayout {
    pub heights: [usize; 3],
    pub depths: [usize; 3],
    pub widths: [usize; 3],
    pub last: [usize; 3],
    pub draws: usize,
    pub compact: bool,
}

impl PathLayout {
    #[cfg(test)]
    pub fn new(compact: bool) -> Self {
        let heights = if compact { [19, 16, 13] } else { HEIGHTS };
        let depths = super::depths(compact);
        Self::build(heights, depths, DRAWS, compact)
    }

    pub fn for_params(p: &BinPcsParams) -> Result<Self, String> {
        let depths: [usize; 3] = p
            .fold_schedule
            .as_slice()
            .try_into()
            .map_err(|_| "expected three PCS folds")?;
        let heights = p
            .stage_leaf_bits()
            .try_into()
            .map_err(|_| "expected three PCS heights")?;
        Ok(Self::build(heights, depths, p.queries, p.bit_vars != 29))
    }

    fn build(heights: [usize; 3], depths: [usize; 3], draws: usize, compact: bool) -> Self {
        let widths = [1 << depths[0], 5 << depths[1], 5 << depths[2]];
        let mut blocks = 0;
        let last = widths.map(|width| {
            blocks += (width + 1) / leaves::RATE + 1;
            blocks - 1
        });
        Self {
            heights,
            depths,
            widths,
            last,
            draws,
            compact,
        }
    }

    fn fits(self, base: usize, calls: usize) -> bool {
        let per_draw = self.last[2] + 1 + self.heights.into_iter().sum::<usize>();
        calls <= base && self.draws * per_draw <= INSTANCES.saturating_sub(base)
    }
}

pub struct AuthenticatedOpening {
    key: Key,
    params: BinPcsParams,
}
fn pins(
    state: [u64; 25],
    root: &BinDigest,
    claim: &Claim,
    bits: usize,
) -> Result<Vec<u64>, String> {
    if claim.0.len() != bits {
        return Err("opening coordinate width".into());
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
        Self::register_params(params)
    }

    /// Register the complete leaf/path argument for an explicit fixed
    /// ThreeStage plan, including the 26-bit forest outer opening.
    pub fn register_params(params: BinPcsParams) -> Result<Self, String> {
        let key = successor::assemble(
            PROFILE,
            &params,
            [0; 25],
            &(vec![E::ZERO; params.bit_vars], E::ZERO),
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
        let public = pins(state, &op.commitment.root, claim, self.params.bit_vars)?;
        if std::env::var_os("DWW_SFO1_DIAG").is_some() {
            let result = a.key.spec.check_witness(
                &dsig_slab::Bits { layout: &a.key.layout, words: &a.words }, &public,
            );
            eprintln!("SFO1 witness diagnostic {result:?}");
        }
        self.key.prove_values(&public, a.words, seed)
    }
    pub fn verify(
        &self,
        state: [u64; 25],
        root: &BinDigest,
        claim: &Claim,
        packet: &[u8],
    ) -> Result<(), String> {
        self.key
            .verify_values(&pins(state, root, claim, self.params.bit_vars)?, packet)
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
    let shape = PathLayout::for_params(p)?;
    let compact = shape.compact;
    let heights = shape.heights;
    let expected = if p.bit_vars == 26 {
        BinPcsParams::for_target(26, BinTarget::Classical128).map_err(|e| format!("{e:?}"))?
    } else if compact {
        super::compact_params()?
    } else {
        PROFILE.params(29)?
    };
    if *p != expected
        || p.queries != shape.draws
        || p.fold_schedule != shape.depths
        || p.stage_leaf_bits() != heights
    {
        return Err("unregistered directed opening shape".into());
    }
    let calls = spec.transcript.as_ref().map_or(t.calls, |rec| rec.t_calls);
    if !shape.fits(super::tree_base(spec), calls)
        || t.folds.len() != p.total_folds()
        || t.raw_queries.len() != shape.draws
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
    let claim = (0..p.bit_vars)
        .flat_map(|i| {
            let start = data + sumcheck::POINT_WORD + 8 * i;
            start..start + 5
        })
        .chain(data + sumcheck::VALUE_WORD..data + sumcheck::VALUE_WORD + 5);
    if spec.dynamic_positions.len() != 43 + (p.bit_vars + 1) * 5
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
    link(t.seg, t.query_word, 0, route, 0, 5, shape.draws, 1);
    link(
        t.seg,
        t.alpha_word,
        6,
        affine,
        fold_arith::ALPHA,
        3,
        p.total_folds(),
        5,
    );
    link(
        t.seg,
        t.beta_word,
        3,
        affine,
        fold_arith::BETA,
        3,
        p.total_folds(),
        5,
    );
    link(
        affine,
        fold_arith::OUT[2] * 8,
        fold_arith::STRIDE,
        id("reads"),
        0,
        3,
        shape.draws,
        5,
    );
    let mut indices = StructWordRegion::new(route, 7, 5);
    let start = layout.word_range(route).start;
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        words[start + q * 32] = raw;
    }
    for (stage, height) in heights.into_iter().enumerate() {
        let shift = heights[0] - height;
        let mask = (1u64 << height) - 1;
        let root = if stage == 0 {
            t.root_word
        } else {
            t.inner_root_word + (stage - 1) * 8
        };
        let dst = 4 + 6 * stage;
        link(t.seg, root, 0, route, dst, 0, 1, 6);
        link(route, dst, 5, route, dst + 32, 5, shape.draws - 1, 6);
        indices.push_and(
            0,
            shape.draws,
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
        pathdata::dummy(shape)
    } else {
        pathdata::build(layout, words, p, &op.pcs, &t.raw_queries, &t.folds, shape)?
    };
    leaves::build(layout, words, spec, shape)?;
    branch::build(layout, words, spec, &paths, shape)?;
    twiddle::build_for(layout, words, spec, shape)?;
    fold_arith::build_for(layout, words, spec, &t.folds, shape)?;
    selector::build_for(layout, words, spec, shape)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::wire::Reader;
    use dsig_slab::Bits;
    #[test]
    fn path_reservation_matches_both_registered_profiles() {
        for (compact, heights, last, room) in [
            (false, [21, 17, 13], [3, 8, 13], 2537),
            (true, [19, 16, 13], [3, 6, 9], 3146),
        ] {
            let shape = PathLayout::new(compact);
            assert_eq!(shape.heights, heights);
            assert_eq!(shape.last, last);
            assert!(shape.fits(room, room));
            assert!(!shape.fits(room + 1, room));
            assert!(!shape.fits(room, room + 1));
        }
    }

    #[test]
    fn forest_outer_26_bit_path_registration() {
        let params = BinPcsParams::for_target(26, BinTarget::Classical128).unwrap();
        let shape = PathLayout::for_params(&params).unwrap();
        assert_eq!(shape.depths, [5, 3, 3]);
        assert_eq!(shape.heights, [19, 16, 13]);
        assert_eq!(shape.last, [1, 4, 7]);
        assert_eq!(shape.draws, 88);
        assert!(shape.fits(2304, 2304));
        assert!(!shape.fits(3265, 3265));
        AuthenticatedOpening::register_params(params).unwrap();
    }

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
        let values = pins(state, &root, &claim, 29).unwrap();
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
