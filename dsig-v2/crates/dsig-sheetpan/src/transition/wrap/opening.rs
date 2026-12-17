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
    Folded,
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

pub(in crate::transition::join) fn segments() -> Vec<(&'static str, usize)> {
    let mut segments = auth::SEGMENTS.to_vec();
    segments.extend([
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
    let segs = transcript::Segs {
        keccak: id("keccak"),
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
        batch_vars: 0,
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
    let keccak = vec![KeccakCo {
        seg: k,
        instances: 8192,
        variant: Variant::TurboShake12,
    }];
    Ok((
        Key {
            protocol: Protocol::Folded,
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
    BinCommitment, BinPcsParams, BinTarget, BinTranscript,
    pcs::forest::{self, ForestProof},
    wire::{Reader, Writer},
};
use dsig_field::rng::XofRng;
use dsig_slab::claim_batch::ClaimBatchProof;
use dsig_slab::{Deferred, SelfShoutProof, SlabProver, SlabVerifier, keccak::GkrProof};

const BAD: &str = "invalid verifier proof packet";
/// The last part of a held packet: its root and claim batch.
const HELD: &[u8; 4] = b"SPD1";
/// The transcript of a bundle's one opening.
const BUNDLE: &[u8] = b"dsig-sheetpan/cycle/bundle/v1";

fn part<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let n = r.count()?;
    r.part(n)
}

fn reason(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

/// A proof without its opening ([`Key::prove_held`]): the coprocessor
/// proofs, the committed table with its claim batch and the claims left for
/// an opening, and the transcript where that opening starts. It is not
/// `Clone`: a root is opened once, with all its claims ([`forest`]), so
/// closing it or opening it in a bundle consumes it.
pub(in crate::transition::join) struct Held {
    parts: Vec<Vec<u8>>,
    deferred: Deferred,
    tx: BinTranscript,
}

/// A held packet as a receiver replays it ([`Key::replay_held`]).
pub(in crate::transition::join) struct Replayed {
    root: BinCommitment,
    claims: Vec<dsig_slab::Claim>,
    /// The transcript state where the node's own opening would start.
    end: [u64; 25],
}

/// The packet parts before the opening.
struct Parts<'p> {
    keccak: Vec<&'p [u8]>,
    queries: SelfShoutProof,
    unified: UnifiedStepProof,
    last: &'p [u8],
}

// The bundle's transcript starts from every node's last state, in order, so
// its challenges come after every node's root, statement, coprocessor
// proofs and claim batch.
fn bundle_transcript<'e>(ends: impl Iterator<Item = &'e [u64; 25]>) -> BinTranscript {
    let mut t = BinTranscript::new(BUNDLE);
    for end in ends {
        t.absorb_words(b"dsig-sheetpan/cycle/bundle/node", end);
    }
    t
}

/// One opening of the tables of `2^k` held proofs under the one parameter
/// set `params`. The forest binds the statement itself (`bound = false`):
/// the parameters, each root with its claims, and the table count.
pub(in crate::transition::join) fn open_bundle(
    params: &BinPcsParams,
    nodes: &[Held],
) -> Result<ForestProof, String> {
    let states: Vec<_> = nodes.iter().map(|n| &n.deferred.state).collect();
    let claims: Vec<&forest::Claims> = nodes.iter().map(|n| &n.deferred.claims[..]).collect();
    let mut t = bundle_transcript(nodes.iter().map(|n| n.tx.state()));
    forest::open(params, &states, &claims, false, &mut t).map_err(reason)
}

/// The receiver's check of [`open_bundle`] over the replayed nodes, in the
/// order the prover opened them.
pub(in crate::transition::join) fn verify_bundle(
    params: &BinPcsParams,
    nodes: &[Replayed],
    proof: &ForestProof,
) -> Result<(), String> {
    let roots: Vec<_> = nodes.iter().map(|n| n.root.clone()).collect();
    let claims: Vec<&forest::Claims> = nodes.iter().map(|n| &n.claims[..]).collect();
    let mut t = bundle_transcript(nodes.iter().map(|n| &n.end));
    forest::verify(params, &roots, &claims, proof, false, &mut t).map_err(reason)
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
            Protocol::Folded => b"SDF2",
            Protocol::Projected => b"SFP1",
        }
    }
    pub(in crate::transition::join) fn label(&self) -> &'static [u8] {
        match self.protocol {
            Protocol::Folded => b"dsig-sheetpan/folded-join/v2",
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

    /// Prove without the opening: commit the table, run every coprocessor,
    /// batch their claims and hold the committed table with the transcript
    /// where its opening starts. [`Self::close`] opens it alone;
    /// [`open_bundle`] opens it with other held tables of the same shape.
    pub(in crate::transition::join) fn prove_held(
        &self,
        values: &[u64],
        words: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<Held, String> {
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
        let mut parts = vec![];
        for k in &self.keccak {
            parts.push(sp.run(k, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        }
        parts.push(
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
        parts.push(sp.run(&uni, &mut rng, &mut tx).map_err(reason)?.to_bytes());
        let deferred = sp.defer(&mut tx).map_err(reason)?;
        Ok(Held {
            parts,
            deferred,
            tx,
        })
    }

    /// The packet of a held proof closed by its own opening, the packet
    /// [`Self::verify_values`] decides.
    pub(in crate::transition::join) fn close(&self, held: Held) -> Result<Vec<u8>, String> {
        let Held {
            parts,
            deferred,
            mut tx,
        } = held;
        let opening = deferred.open(&mut tx).map_err(reason)?;
        Ok(self.packet(&parts, &opening.to_bytes()))
    }

    /// The packet of a held proof inside a bundle: its parts, then in place
    /// of an opening its root and claim batch ([`Self::replay_held`]).
    pub(in crate::transition::join) fn held_packet(&self, held: &Held) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(HELD);
        w.digest(&held.deferred.state.commitment().root);
        let batch = held.deferred.batch.as_ref();
        w.count(batch.map_or(0, |b| b.rounds.len()));
        if let Some(b) = batch {
            b.write_to(&mut w);
        }
        self.packet(&held.parts, &w.finish())
    }

    fn packet(&self, parts: &[Vec<u8>], last: &[u8]) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(self.tag());
        for bytes in parts.iter().map(|p| &p[..]).chain([last]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        w.finish()
    }

    pub(in crate::transition::join) fn prove_values(
        &self,
        values: &[u64],
        words: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, String> {
        self.close(self.prove_held(values, words, seed)?)
    }

    fn parts<'p>(&self, packet: &'p [u8]) -> Result<Parts<'p>, String> {
        let mut r = Reader::new(packet);
        r.tag(self.tag()).ok_or(BAD)?;
        let keccak = (0..self.keccak.len())
            .map(|_| part(&mut r).ok_or(BAD))
            .collect::<Result<Vec<_>, _>>()?;
        let queries = SelfShoutProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let unified = UnifiedStepProof::from_bytes(part(&mut r).ok_or(BAD)?).ok_or(BAD)?;
        let last = part(&mut r).ok_or(BAD)?;
        r.finish().ok_or(BAD)?;
        Ok(Parts {
            keccak,
            queries,
            unified,
            last,
        })
    }

    // Replay the coprocessors of `parts` on `tx` bound to the statement and
    // `root`; the verifier then holds their claims.
    fn replay(
        &self,
        values: &[u64],
        root: &BinCommitment,
        parts: &Parts<'_>,
        tx: &mut BinTranscript,
    ) -> Result<SlabVerifier, String> {
        let mut sv = SlabVerifier::new_with_params(
            self.layout.clone(),
            root,
            self.pcs.clone(),
            &self.statement(values),
            tx,
        )
        .map_err(reason)?;
        for (k, &wire) in self.keccak.iter().zip(&parts.keccak) {
            sv.run(k, &GkrProof::from_bytes(wire).ok_or(BAD)?, tx)
                .map_err(reason)?;
        }
        sv.run(&self.lookup, &parts.queries, tx).map_err(reason)?;
        let prior = sv.take_claims();
        let uni = UnifiedStepCo {
            spec: &self.spec,
            vk_digest: self.spec.spec_digest(),
            dynamic_values: values,
            prior_claims: &prior,
        };
        sv.run(&uni, &parts.unified, tx).map_err(reason)?;
        Ok(sv)
    }

    pub(in crate::transition::join) fn verify_values(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<(), String> {
        let parts = self.parts(packet)?;
        let opening = SlabOpening::from_bytes(parts.last).ok_or(BAD)?;
        let mut tx = BinTranscript::new(self.label());
        let sv = self.replay(values, &opening.commitment, &parts, &mut tx)?;
        sv.finish(&opening, &mut tx).map_err(reason)
    }

    /// What a receiver computes from a held packet ([`Self::held_packet`])
    /// under the statement `values`: its root, the claims an opening of that
    /// root must prove, and the transcript state where that opening starts.
    pub(in crate::transition::join) fn replay_held(
        &self,
        values: &[u64],
        packet: &[u8],
    ) -> Result<Replayed, String> {
        let parts = self.parts(packet)?;
        let mut r = Reader::new(parts.last);
        r.tag(HELD).ok_or(BAD)?;
        let root = BinCommitment {
            root: r.digest().ok_or(BAD)?,
        };
        let batch = match r.count().ok_or(BAD)? {
            0 => None,
            // A table has at most 40 variables (`Layout`).
            rounds @ 1..=40 => Some(ClaimBatchProof::read_from(&mut r, rounds).ok_or(BAD)?),
            _ => return Err(BAD.into()),
        };
        r.finish().ok_or(BAD)?;
        let mut tx = BinTranscript::new(self.label());
        let sv = self.replay(values, &root, &parts, &mut tx)?;
        let claims = sv.deferred_claims(batch.as_ref(), &mut tx).map_err(reason)?;
        Ok(Replayed {
            root,
            claims,
            end: *tx.state(),
        })
    }
}
