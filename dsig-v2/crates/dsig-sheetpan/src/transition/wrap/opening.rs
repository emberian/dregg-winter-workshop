//! SDW1 opening authentication from an aligned transcript and two roots.
//! This component verifies sampling, paths, both folds and the final
//! codeword plus the ring and sumcheck equations. The prefix verifier
//! must supply the joint claim, aligned transcript and commitment roots.
use super::{sumcheck, transcript};
use crate::circuit_layout::{SW_Q_LANE_BASE, SW_W_POS1};
use crate::fft_gkr::{Radix4FftGkrSpec, eval_additive_fft_layers, write_planar_cw};
use crate::gadgets::wrap_fiber::auth;
use crate::structured::{
    CrossSegMask, LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T,
};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinDigest;
use dsig_slab::Claim;
use dsig_slab::{
    KeccakCo, Layout, SelfShoutCo, ShoutDigitBase, SlabOpening, keccak::Variant, word_ops::ShiftOp,
};

pub(in crate::transition::join) enum Protocol {
    Standalone,
    Folded,
    Successor,
    Authenticated,
    Projected,
}

/// Fixed wiring for one schedule. Supply the pins from the enclosing
/// transcript, never from an untrusted assignment.
pub struct Key {
    pub(in crate::transition::join) protocol: Protocol,
    pub(in crate::transition::join) layout: Layout,
    pub(in crate::transition::join) spec: UnifiedStepSpec,
    pub(in crate::transition::join) keccak: Vec<KeccakCo>,
    pub(in crate::transition::join) lookup: SelfShoutCo,
    pub(in crate::transition::join) pcs: dsig_binfield::BinPcsParams,
}

pub fn pins(state: &[u64; 25], roots: &[BinDigest; 2], claim: &Claim) -> Vec<u64> {
    let mut result = state.to_vec();
    for root in roots {
        result.extend(
            root.chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap())),
        );
    }
    result.extend(sumcheck::pins(&claim.0, claim.1));
    result
}

/// Offsets of exactly the public opening arguments inside the data
/// segment. An enclosing circuit replaces these pins with typed links.
pub(in crate::transition::join) struct Inputs {
    pub data: dsig_slab::SegId,
    pub state: usize,
    pub root: usize,
    pub inner: usize,
    pub point: usize,
    pub value: usize,
}
impl Inputs {
    pub fn internalize(
        &self,
        layout: &Layout,
        spec: &mut UnifiedStepSpec,
        start: usize,
    ) -> Result<(), String> {
        let base = layout.word_range(self.data).start;
        let expected = (self.state..self.state + 25)
            .chain(self.root..self.root + 6)
            .chain(self.inner..self.inner + 6)
            .chain((0..29).flat_map(|i| self.point + 8 * i..self.point + 8 * i + 5))
            .chain(self.value..self.value + 5)
            .map(|offset| base + offset);
        if !spec
            .dynamic_positions
            .get(start..)
            .is_some_and(|p| p.iter().copied().eq(expected))
        {
            return Err("inconsistent opening boundary".into());
        }
        spec.dynamic_positions.truncate(start);
        Ok(())
    }
}

/// Compile the merged opening into a single table. All links are static,
/// including those between the two Keccak invocations and the FFT.
pub(in crate::transition::join) fn compile(
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
    trees: &[Vec<BinDigest>; 2],
) -> Result<(Key, Vec<u64>), String> {
    if op.pcs.openings.len() != 2
        || !op.pcs.canopies.is_empty()
        || trees.iter().any(|tree| tree.len() != 256)
    {
        return Err("unexpected opening or canopy shape".into());
    }
    build(state, claim, op, trees, false)
}

fn build(
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
    trees: &[Vec<BinDigest>; 2],
    wiring_only: bool,
) -> Result<(Key, Vec<u64>), String> {
    let layout = Layout::new(&segments()).map_err(reason)?;
    let words = vec![0; layout.words()];
    build_in(
        layout,
        words,
        empty(),
        transcript::Origin::Standalone(state),
        claim,
        op,
        trees,
        wiring_only,
    )
    .map(|(key, words, _)| (key, words))
}

pub(in crate::transition::join) fn segments() -> Vec<(&'static str, usize)> {
    let mut segments = auth::SEGMENTS.to_vec();
    segments.extend([
        ("sponge", 23),
        ("tape", 22),
        ("data", 22),
        ("cw", 24),
        ("mle", 23),
        ("reads", 17),
    ]);
    segments
}
pub(in crate::transition::join) fn empty() -> UnifiedStepSpec {
    UnifiedStepSpec {
        word_regions: vec![],
        binext_regions: vec![],
        link_ranges: vec![],
        link_triples: vec![],
        dynamic_positions: vec![],
        min_link_dims: [0; 3],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        transcript: None,
        squeeze: None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn build_in(
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: UnifiedStepSpec,
    origin: transcript::Origin,
    claim: &Claim,
    op: &SlabOpening,
    trees: &[Vec<BinDigest>; 2],
    wiring_only: bool,
) -> Result<(Key, Vec<u64>, Inputs), String> {
    let id = |s: &str| layout.id(s).unwrap();
    let joined = matches!(origin, transcript::Origin::Joined(..));
    let segs = transcript::Segs {
        keccak: id(if joined { "keccak" } else { "sponge" }),
        tape: id("tape"),
        data: id("data"),
    };
    let (mut t, auth_start) =
        transcript::compile_tape(&layout, segs, origin, op, &mut words, &mut spec)?;
    sumcheck::compile_into(
        &layout,
        id("mle"),
        &t,
        &claim.0,
        claim.1,
        &mut words,
        &mut spec,
    )?;
    // All addresses are live witness wires. A single repeated index
    // suffices to allocate the same static rows when registering the key.
    if wiring_only {
        t.raw_queries.fill(0);
    }
    let ports = auth::build_at(
        &layout,
        &mut words,
        &mut spec,
        &t.raw_queries,
        &t.folds,
        &op.pcs,
        trees,
        auth_start,
    )
    .map_err(|e| format!("{e:?}"))?;
    let n = t.raw_queries.len();
    let k = id("keccak");
    let alg = id("alg");
    let sw = id("sw");
    // Consume the entire port list. A drift in either builder must not
    // silently leave the last query or challenge disconnected.
    if ports.len() != 17 + 6 * n + 10 * t.folds.len() || t.final_word != 0 {
        return Err("opening port count or coefficient offset".into());
    }
    let offset = |seg, i: usize| ports[i] - layout.word_range(seg).start;
    let mut link =
        |src, src_word_base, src_stride_log, dst, dst_word_base, dst_stride_log, count, width| {
            spec.link_ranges.push(LinkRangeRule {
                src_seg: src,
                src_word_base,
                src_stride_log,
                dst_seg: dst,
                dst_word_base,
                dst_stride_log,
                count,
                word_pairs: (0..width).map(|i| (i, i)).collect(),
            });
        };
    for (i, root) in [t.root_word, t.inner_root_word].into_iter().enumerate() {
        link(t.seg, root, 0, k, offset(k, 6 * i), 0, 1, 6);
    }
    link(t.seg, 4096 * 8, 0, alg, offset(alg, 12), 0, 1, 5);
    link(t.seg, t.query_word, 0, sw, offset(sw, 22), 5, n, 1);
    let challenges = 17 + 6 * n;
    link(
        t.seg,
        t.alpha_word,
        6,
        alg,
        offset(alg, challenges),
        6,
        11,
        5,
    );
    link(
        t.seg,
        t.beta_word,
        3,
        alg,
        offset(alg, challenges + 5),
        3,
        11,
        5,
    );

    // Radix-four GKR ties the low polynomial in the same transcript
    // segment to all 32768 codeword positions. The affine extension
    // fold already handles the high coefficient and its coordinate.
    let cw = id("cw");
    let reads = id("reads");
    spec.fft_gkr = Some(Radix4FftGkrSpec {
        order: crate::fft_gkr::CodewordOrder::Planar,
        d0: 26,
        total_folds: 11,
        final_vars: 12,
        log_inv_rate: 3,
        cw_seg: cw,
        coeffs_seg: t.seg,
        coeffs_sub: 0,
    });
    let layers = eval_additive_fft_layers(&op.pcs.final_coeffs[..4096], 26, 11, 12, 3);
    let code = &layers[0];
    write_planar_cw(&mut words[layout.word_range(cw)], 15, code);

    // A query has eight two-word SelfShout slots. Five address the
    // limb planes at the *same* authenticated position. The remaining
    // slots are valid reads at zero and feed no other constraints.
    let lookup = SelfShoutCo::new(&layout, "cw", "reads", 18, 10, 6, ShoutDigitBase::Base4)
        .map_err(|e| format!("{e:?}"))?;
    let mut query = vec![(0, code[0].0[0].0); 1024];
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        let pos = (raw as usize >> 4) & 32767;
        for limb in 0..5 {
            query[8 * q + limb] = ((limb << 15) | pos, code[pos].0[limb].0);
        }
    }
    lookup.fill_queries(&layout, &query, &mut words);
    let mut region = StructWordRegion::new(reads, 7, 4);
    for limb in 0..5 {
        region.push_cross_and(
            0,
            n,
            L::from_const(u64::MAX),
            CrossSegMask {
                seg: sw,
                lane_vars: 8,
                word_vars: 5,
                word_idx: SW_W_POS1 as u32,
                lane_base: SW_Q_LANE_BASE,
                op: ShiftOp::Id,
            },
            (limb as u64) << 15,
            L::zero().with_term(T::same(2 * limb + 1, ShiftOp::Srl(36))),
        );
    }
    spec.word_regions.push(region);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: reads,
        src_word_base: 0,
        src_stride_log: 4,
        dst_seg: alg,
        dst_word_base: offset(alg, 17),
        dst_stride_log: 6,
        count: n,
        word_pairs: (0..5).map(|i| (2 * i, i)).collect(),
    });
    spec.validate(&layout)
        .map_err(|e| format!("combined layout: {e:?}"))?;
    let mut keccak = vec![KeccakCo {
        seg: k,
        instances: 8192,
        variant: Variant::TurboShake12,
    }];
    if !joined {
        keccak.push(KeccakCo {
            seg: segs.keccak,
            instances: transcript::INSTANCES,
            variant: Variant::TurboShake12,
        });
    }
    Ok((
        Key {
            protocol: if joined {
                Protocol::Folded
            } else {
                Protocol::Standalone
            },
            pcs: dsig_binfield::BinPcsParams::for_target(
                layout.committed_vars(),
                BinTarget::Classical128,
            )
            .map_err(reason)?,
            layout,
            spec,
            keccak,
            lookup,
        },
        words,
        Inputs {
            data: t.seg,
            state: t.state_word,
            root: t.root_word,
            inner: t.inner_root_word,
            point: sumcheck::POINT_WORD,
            value: sumcheck::VALUE_WORD,
        },
    ))
}

use crate::unified::{UnifiedStepCo, UnifiedStepProof};
use dsig_binfield::{
    BinTarget, BinTranscript,
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_slab::{SelfShoutProof, SlabProver, SlabVerifier, keccak::GkrProof};

const LABEL: &[u8] = b"dsig-sheetpan/sdw1-sampled-opening/v1";
const BAD: &str = "invalid verifier proof packet";

fn part<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let n = r.count()?;
    r.part(n)
}

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

impl Key {
    pub(in crate::transition::join) fn same_registration(&self, other: &Self) -> bool {
        self.tag() == other.tag()
            && self.layout.descriptor_words() == other.layout.descriptor_words()
            && self.keccak == other.keccak
            && self.lookup == other.lookup
            && self.pcs == other.pcs
            && self.spec.spec_digest() == other.spec.spec_digest()
    }

    /// Register without the producer's tables, leaf data, or advice.
    /// The zero assignment determines only dimensions. It is discarded
    /// and need not satisfy the resulting equations.
    pub fn register() -> Result<Self, String> {
        let (op, trees) = Self::dummy();
        let zero = dsig_binfield::BinExt::ZERO;
        let (key, _) = build([0; 25], &(vec![zero; 29], zero), &op, &trees, true)?;
        Ok(key)
    }

    pub(in crate::transition::join) fn dummy() -> (SlabOpening, [Vec<BinDigest>; 2]) {
        use dsig_binfield::{BinCommitment, BinExt, BinPcsProof, GF2_64, pcs::TreeOpening};
        let zero = BinExt::ZERO;
        let op = SlabOpening {
            commitment: BinCommitment { root: [0; 48] },
            batch: None,
            pcs: BinPcsProof {
                lane_evals: vec![[zero; 64]],
                sumcheck: vec![[zero; 2]; 23],
                fold_terms: vec![[zero; 2]; 11],
                inner_roots: vec![[0; 48]],
                final_coeffs: vec![zero; 4097],
                openings: vec![
                    TreeOpening {
                        base_fibers: vec![GF2_64::ZERO; 128],
                        ext_fibers: vec![],
                        siblings: vec![[0; 48]; 19],
                    },
                    TreeOpening {
                        base_fibers: vec![],
                        ext_fibers: vec![zero; 15],
                        siblings: vec![[0; 48]; 15],
                    },
                ],
                pow_nonce: 0,
                canopies: vec![],
            },
        };
        let trees = core::array::from_fn(|_| vec![[0; 48]; 256]);
        (op, trees)
    }

    fn tag(&self) -> &'static [u8; 4] {
        match self.protocol {
            Protocol::Standalone => b"SDO1",
            Protocol::Folded => b"SDF2",
            Protocol::Successor => b"SFT1",
            Protocol::Authenticated => b"SFA1",
            Protocol::Projected => b"SFP1",
        }
    }
    pub(in crate::transition::join) fn label(&self) -> &'static [u8] {
        match self.protocol {
            Protocol::Standalone => LABEL,
            Protocol::Folded => b"dsig-sheetpan/folded-join/v2",
            Protocol::Successor => b"dsig-sheetpan/folded-pcs-terminal/v1",
            Protocol::Authenticated => b"dsig-sheetpan/folded-pcs-authenticated/v1",
            Protocol::Projected => b"dsig-sheetpan/projected-successor/v1",
        }
    }

    /// Statement and circuit are fixed before the table commitment.
    pub(in crate::transition::join) fn statement(&self, values: &[u64]) -> Vec<u8> {
        self.statement_for(&self.spec.spec_digest(), values)
    }

    pub(in crate::transition::join) fn statement_for(
        &self,
        digest: &[u8; 50],
        values: &[u64],
    ) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(self.tag());
        w.part(digest);
        for &v in values {
            w.word(v);
        }
        w.finish()
    }

    /// Issue even when witness generation is untrusted. Only verification
    /// of all reductions and the terminal opening can decide this relation.
    pub(in crate::transition::join) fn prove(
        &self,
        state: &[u64; 25],
        roots: &[BinDigest; 2],
        claim: &Claim,
        words: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        if words.len() != self.layout.words() {
            return Err("wrong opening witness shape".into());
        }
        if claim.0.len() != 29 {
            return Err("invalid joint claim width".into());
        }
        self.prove_values(&pins(state, roots, claim), words, seed)
    }

    pub(in crate::transition::join) fn prove_values(
        &self,
        values: &[u64],
        words: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        let mut tx = BinTranscript::new(self.label());
        let mut rng = XofRng::from_seed(seed);
        let mut sp = SlabProver::commit_with_params(
            self.layout.clone(),
            words,
            self.pcs.clone(),
            &self.statement(values),
            &mut tx,
        )
        .map_err(reason)?;
        let mut w = Writer::new();
        w.tag(self.tag());
        let mut emit = |bytes: Vec<u8>| {
            w.count(bytes.len());
            w.part(&bytes)
        };
        for k in &self.keccak {
            emit(sp.run(k, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        }
        emit(
            sp.run(&self.lookup, &mut rng, &mut tx)
                .map_err(reason)?
                .to_bytes(),
        );
        let prior = sp.take_claims();
        let uni = UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.spec.spec_digest(),
            dynamic_values: values,
            prior_claims: &prior,
        };
        emit(sp.run(&uni, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        emit(sp.open(&mut tx).map_err(reason)?.to_bytes());
        Ok(w.finish())
    }

    /// Verify against the caller's independently registered key and public
    /// boundary. No child opening, coefficient vector or query answers.
    pub fn verify(
        &self,
        state: &[u64; 25],
        roots: &[BinDigest; 2],
        claim: &Claim,
        packet: &[u8],
    ) -> Result<(), String> {
        if claim.0.len() != 29 {
            return Err("invalid joint claim width".into());
        }
        self.verify_values(&pins(state, roots, claim), packet)
    }

    pub(in crate::transition::join) fn verify_values(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<(), String> {
        let (sv, opening, mut tx) = self.reduce(values, packet)?;
        sv.finish(&opening, &mut tx).map_err(reason)
    }

    // Prefix reduction alone never admits a packet.
    fn reduce(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<(SlabVerifier, SlabOpening, BinTranscript), String> {
        self.reduce_with(values, packet, |tail| {
            let mut r = Reader::new(tail);
            let opening = SlabOpening::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
            r.finish().ok_or(BAD)?;
            Ok((opening.commitment.root, opening))
        })
    }

    fn reduce_with<'a, T>(
        &self,
        values: &[u64],
        packet: &'a [u8],
        tail: impl FnOnce(&'a [u8]) -> Result<(BinDigest, T), String>,
    ) -> Result<(SlabVerifier, T, BinTranscript), String> {
        let mut r = Reader::new(packet);
        r.tag(self.tag()).ok_or(BAD)?;
        let kp = (0..self.keccak.len())
            .map(|_| part(&mut r).ok_or(BAD))
            .collect::<Result<Vec<_>, _>>()?;
        let queries = SelfShoutProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let u = UnifiedStepProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let (root, evidence) = tail(r.rest())?;
        let mut tx = BinTranscript::new(self.label());
        let mut sv = SlabVerifier::new_with_params(
            self.layout.clone(),
            &dsig_binfield::BinCommitment { root },
            self.pcs.clone(),
            &self.statement(values),
            &mut tx,
        )
        .map_err(reason)?;
        for (k, wire) in self.keccak.iter().zip(kp) {
            sv.run(k, &GkrProof::from_bytes(wire).ok_or(BAD)?, &mut tx)
                .map_err(reason)?;
        }
        sv.run(&self.lookup, &queries, &mut tx).map_err(reason)?;
        let prior = sv.take_claims();
        let uni = UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.spec.spec_digest(),
            dynamic_values: values,
            prior_claims: &prior,
        };
        sv.run(&uni, &u, &mut tx).map_err(reason)?;
        Ok((sv, evidence, tx))
    }

    // Retain the original prefix, then send the outer root followed by
    // SFA1. The 181 public words are derived by the receiver. Issuance
    // never invokes the original opening verifier.
    pub(in crate::transition::join) fn replace_opening(
        &self,
        values: &[u64],
        source: &[u8],
        key: &super::authenticated::AuthenticatedOpening,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        let (sv, (op, len), mut tx) = self.reduce_with(values, source, |tail| {
            let mut r = Reader::new(tail);
            let op = SlabOpening::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
            r.finish().ok_or(BAD)?;
            Ok((op.commitment.root, (op, source.len() - tail.len())))
        })?;
        let claims = sv.opening_claims(&op, &mut tx).map_err(reason)?;
        if claims.len() != 1 || op.batch.is_some() {
            return Err(BAD.into());
        }
        let proof = key.prove(*tx.state(), &claims[0], &op, seed)?;
        let mut w = Writer::new();
        w.part(&source[..len]);
        w.digest(&op.commitment.root);
        w.part(&proof);
        Ok(w.finish())
    }

    pub(in crate::transition::join) fn verify_replacement(
        &self,
        values: &[u64],
        packet: &[u8],
        key: &super::authenticated::AuthenticatedOpening,
    ) -> Result<(), String> {
        let (mut sv, (root, proof), mut tx) = self.reduce_with(values, packet, |tail| {
            let mut r = Reader::new(tail);
            let root = r.digest().ok_or(BAD)?;
            Ok((root, (root, r.rest())))
        })?;
        // Precisely the unbatched case of SlabVerifier::opening_claims.
        let claims = sv.take_claims();
        if self.layout.is_tiled() || claims.len() != 1 {
            return Err(BAD.into());
        }
        tx.align();
        key.verify(*tx.state(), &root, &claims[0], proof)
    }

    pub(in crate::transition::join) fn inspect(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<([u64; 25], Claim, SlabOpening), String> {
        let (sv, opening, mut tx) = self.reduce(values, packet)?;
        let mut reference = tx.clone();
        let claims = sv.opening_claims(&opening, &mut tx).map_err(reason)?;
        sv.finish(&opening, &mut reference).map_err(reason)?;
        if claims.len() != 1 || opening.batch.is_some() {
            return Err("expected one terminal claim".into());
        }
        Ok((*tx.state(), claims.into_iter().next().unwrap(), opening))
    }
}

#[test]
#[ignore = "set DWW_WRAP_FIBERS with adjacent .state and .roots"]
fn authenticated_sampling() {
    use dsig_slab::Bits;
    let path = std::path::PathBuf::from(std::env::var_os("DWW_WRAP_FIBERS").unwrap());
    let state = std::fs::read(path.with_extension("state")).unwrap();
    let mut r = Reader::new(&state);
    let prefix = core::array::from_fn(|_| r.word().unwrap());
    r.finish().unwrap();
    let roots = std::fs::read(path.with_extension("roots")).unwrap();
    let mut r = Reader::new(&roots);
    let roots: [BinDigest; 2] = r.digests(2).unwrap().try_into().unwrap();
    let trees = [r.digests(256).unwrap(), r.digests(256).unwrap()];
    r.finish().unwrap();
    let claim_bytes = std::fs::read(path.with_extension("claim")).unwrap();
    let mut r = Reader::new(&claim_bytes);
    let claim = (
        (0..29).map(|_| r.ext().unwrap()).collect(),
        r.ext().unwrap(),
    );
    r.finish().unwrap();
    let data = std::fs::read(path).unwrap();
    // Do not trust or even read the diagnostic fold pairs and draws.
    let op = SlabOpening::from_bytes(&data[11 * 80 + 116 * 8..]).unwrap();
    // Reject malformed shape before trailing witness slices are read.
    for case in 0..5 {
        let mut bad = op.clone();
        match case {
            0 => bad.pcs.openings.clear(),
            1 => bad.pcs.inner_roots.clear(),
            2 => bad.pcs.final_coeffs.clear(),
            3 => bad.pcs.lane_evals.clear(),
            _ => bad.pcs.openings[0].base_fibers.clear(),
        }
        assert!(compile(prefix, &claim, &bad, &trees).is_err());
    }
    let (key, words) = compile(prefix, &claim, &op, &trees).unwrap();
    let receiver = Key::register().unwrap();
    assert_eq!(receiver.spec.spec_digest(), key.spec.spec_digest());
    let values = pins(&prefix, &roots, &claim);
    assert_eq!(key.spec.dynamic_positions.len(), 187);
    eprintln!(
        "{} bits, {} public words, {} ranges",
        key.layout.bit_vars(),
        values.len(),
        key.spec.link_ranges.len()
    );
    let check = |w: &[u64]| {
        key.spec.check_witness(
            &Bits {
                layout: &key.layout,
                words: w,
            },
            &values,
        )
    };
    check(&words).unwrap();
    let mut wrong = words.clone();
    // Change one codeword element at an unread address. The lookup and
    // every local equation still hold. Only the FFT relation should fail.
    let q = key.layout.word_range(key.lookup.query_seg).start;
    let mut used = vec![false; 1 << 18];
    for i in 0..1024 {
        used[(words[q + 2 * i + 1] >> 36) as usize] = true;
    }
    let unused = used.iter().position(|&b| !b).unwrap();
    wrong[key.layout.word_range(key.lookup.arena_seg).start + unused] ^= 1;
    check(&wrong).unwrap();
    let packet = key.prove(&prefix, &roots, &claim, words, [23; 32]).unwrap();
    eprintln!("full component packet {} bytes", packet.len());
    receiver.verify(&prefix, &roots, &claim, &packet).unwrap();
    let mut other = claim.clone();
    other.1 ^= dsig_binfield::BinExt::ONE;
    assert!(receiver.verify(&prefix, &roots, &other, &packet).is_err());
    let mut changed = prefix;
    changed[16] ^= 1;
    assert!(key.verify(&changed, &roots, &claim, &packet).is_err());
    assert!(
        key.verify(&prefix, &[roots[1], roots[0]], &claim, &packet)
            .is_err()
    );
    assert!(
        key.verify(&prefix, &roots, &claim, &packet[..packet.len() - 1])
            .is_err()
    );
    let invalid = key
        .prove(&prefix, &roots, &claim, wrong.clone(), [23; 32])
        .unwrap();
    let err = receiver
        .verify(&prefix, &roots, &claim, &invalid)
        .unwrap_err();
    // Ablation. Without the FFT connection, this assignment really
    // does admit a proof under a different test-only key.
    let mut disconnected = key;
    disconnected.spec.fft_gkr = None;
    let control = disconnected
        .prove(&prefix, &roots, &claim, wrong, [23; 32])
        .unwrap();
    disconnected
        .verify(&prefix, &roots, &claim, &control)
        .unwrap();
    assert!(receiver.verify(&prefix, &roots, &claim, &control).is_err());
    eprintln!(
        "detached low codeword {} bytes refused: {err}",
        invalid.len()
    );
}
