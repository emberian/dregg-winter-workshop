//! SFT1 proves the terminal algebra of an SFR2 opening. The incoming
//! claim/state and tree roots must come from the prefix. Raw draws, fold
//! challenges and final symbols must also go to the authenticated fiber
//! circuit. A terminal proof by itself does not admit an SFR2 receipt.
use super::super::prefix::FoldProfile;
use super::{
    opening::{Key, Protocol, empty},
    sumcheck, transcript,
};
use crate::fft_gkr::{Radix4FftGkrSpec, eval_additive_fft_layers};
use crate::structured::{LinkRangeRule, StructWordLin as L, StructWordRegion, StructWordTerm as T};
use dsig_binfield::{BinDigest, BinExt as E, BinPcsParams, BinTarget};
use dsig_slab::{
    Claim, KeccakCo, Layout, SelfShoutCo, ShoutDigitBase, SlabOpening, keccak::Variant,
    word_ops::ShiftOp,
};

/// Public ports of the isolated component. Keep query order and multiplicity.
/// The verifier's caller must independently bind both sides of this interface.
pub struct Boundary {
    pub state: [u64; 25],
    pub claim: Claim,
    pub roots: Vec<BinDigest>,
    pub folds: Vec<(E, E)>,
    pub draws: Vec<(u64, E)>,
}

impl Boundary {
    fn values(&self, params: &BinPcsParams) -> Result<Vec<u64>, String> {
        if self.claim.0.len() != params.bit_vars
            || self.roots.len() != params.fold_schedule.len()
            || self.folds.len() != params.total_folds()
            || self.draws.len() != params.queries
        {
            return Err("SFT1 boundary shape".into());
        }
        let mut values = self.state.to_vec();
        for digest in &self.roots {
            values.extend(
                digest
                    .chunks_exact(8)
                    .map(|w| u64::from_le_bytes(w.try_into().unwrap())),
            );
        }
        values.extend(sumcheck::pins(&self.claim.0, self.claim.1));
        for (a, b) in &self.folds {
            values.extend(a.0.map(|v| v.0));
            values.extend(b.0.map(|v| v.0));
        }
        for (raw, v) in &self.draws {
            values.push(*raw);
            values.extend(v.0.map(|v| v.0));
        }
        Ok(values)
    }
}

pub struct Terminal {
    profile: FoldProfile,
    params: BinPcsParams,
    key: Key,
}

pub(in crate::transition::join) struct Assembly {
    pub(in crate::transition::join) key: Key,
    pub(in crate::transition::join) words: Vec<u64>,
    boundary: Boundary,
    #[cfg(test)]
    calls: usize,
}

fn why(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}

impl Terminal {
    /// Assignments never select a rate, schedule, lookup or polynomial size.
    pub fn register(profile: FoldProfile) -> Result<Self, String> {
        let params = profile.params(29)?;
        Self::register_params(profile, params)
    }

    /// Register a terminal verifier for an explicit PCS plan. The
    /// 26-bit Classical128 forest outer opening uses [5,3,3].
    pub fn register_params(profile: FoldProfile, params: BinPcsParams) -> Result<Self, String> {
        let op = dummy(&params);
        let key = compile(
            profile,
            &params,
            [0; 25],
            &(vec![E::ZERO; params.bit_vars], E::ZERO),
            &op,
        )?
        .key;
        Ok(Self {
            profile,
            params,
            key,
        })
    }

    /// Only transcript messages enter the witness. No native proof check
    /// or authenticated opening result participates in issuance.
    pub fn prove(
        &self,
        state: [u64; 25],
        claim: &Claim,
        op: &SlabOpening,
        seed: [u8; 32],
    ) -> Result<(Boundary, Vec<u8>), String> {
        let a = compile(self.profile, &self.params, state, claim, op)?;
        if !self.key.same_registration(&a.key) {
            return Err("SFT1 registration drift".into());
        }
        let proof = self
            .key
            .prove_values(&a.boundary.values(&self.params)?, a.words, seed)?;
        Ok((a.boundary, proof))
    }

    /// Derive the complete public boundary from an untrusted opening
    /// without running its native PCS verifier. The returned values are
    /// accepted only by `verify` on the corresponding recursive proof.
    pub fn boundary(
        &self,
        state: [u64; 25],
        claim: &Claim,
        op: &SlabOpening,
    ) -> Result<Boundary, String> {
        let a = compile(self.profile, &self.params, state, claim, op)?;
        if !self.key.same_registration(&a.key) {
            return Err("SFT1 registration drift".into());
        }
        Ok(a.boundary)
    }

    pub fn verify(&self, expected: &Boundary, proof: &[u8]) -> Result<(), String> {
        self.key
            .verify_values(&expected.values(&self.params)?, proof)
    }
}

pub(in crate::transition::join) fn dummy(params: &BinPcsParams) -> SlabOpening {
    let (mut op, _) = Key::dummy();
    op.pcs
        .inner_roots
        .resize(params.fold_schedule.len() - 1, [0; 48]);
    op.pcs.openings.clear();
    op.pcs.sumcheck.resize(params.word_vars, [E::ZERO; 2]);
    op.pcs
        .final_coeffs
        .resize((1 << params.final_vars) + 1, E::ZERO);
    op.pcs.fold_terms.resize(params.total_folds(), [E::ZERO; 2]);
    op
}

#[derive(Clone, Copy, PartialEq)]
pub(in crate::transition::join) enum Scope {
    Algebra,
    Register,
    Authenticate,
}

fn compile(
    profile: FoldProfile,
    p: &BinPcsParams,
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
) -> Result<Assembly, String> {
    assemble(profile, p, state, claim, op, Scope::Algebra)
}

pub(in crate::transition::join) fn assemble(
    profile: FoldProfile,
    p: &BinPcsParams,
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
    scope: Scope,
) -> Result<Assembly, String> {
    if p.final_vars != 9 || p.queries.next_power_of_two() != 128 {
        return Err("unsupported SFT1 schedule".into());
    }
    let d = p.final_vars + p.log_inv_rate;
    let auth = scope != Scope::Algebra;
    if auth && profile != FoldProfile::ThreeStage {
        return Err("SFA1 needs ThreeStage".into());
    }
    let layout = Layout::new(&segments(d, auth)).map_err(why)?;
    let words = vec![0; layout.words()];
    assemble_in(
        p,
        state,
        claim,
        op,
        scope,
        layout,
        words,
        empty(),
        None,
        None,
    )
}

pub(in crate::transition::join) fn segments(d: usize, auth: bool) -> Vec<(&'static str, usize)> {
    let mut segments = vec![
        if auth { ("tree", 25) } else { ("keccak", 20) },
        ("tape", 21),
        ("data", 22),
        ("mle", 22),
        ("tuples", d + 9),
        ("reads", 16),
    ];
    if auth {
        segments.extend(super::authenticated::SEGMENTS);
    }
    segments
}

pub(in crate::transition::join) struct Incoming {
    pub tape: transcript::Origin,
    pub root: (dsig_slab::SegId, usize),
    pub main: dsig_slab::SegId,
    pub point: usize,
    pub value: usize,
}

#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn assemble_in(
    p: &BinPcsParams,
    state: [u64; 25],
    claim: &Claim,
    op: &SlabOpening,
    scope: Scope,
    layout: Layout,
    mut words: Vec<u64>,
    mut spec: crate::unified::UnifiedStepSpec,
    incoming: Option<Incoming>,
    tail: Option<&mut transcript::Trailer<'_>>,
) -> Result<Assembly, String> {
    let auth = scope != Scope::Algebra;
    let d = p.final_vars + p.log_inv_rate;
    let id = |name: &str| layout.id(name).unwrap();
    let segs = transcript::Segs {
        keccak: id(if auth { "tree" } else { "keccak" }),
        tape: id("tape"),
        data: id("data"),
    };
    let exposed = std::mem::take(&mut spec.dynamic_positions);
    let (origin, links) = match incoming {
        Some(input) => (
            input.tape,
            Some((input.root, input.main, input.point, input.value)),
        ),
        None => (transcript::Origin::Standalone(state), None),
    };
    let (t, _) =
        transcript::compile_with_tail(&layout, segs, origin, op, &mut words, &mut spec, p, tail)?;
    sumcheck::compile_into(
        &layout,
        id("mle"),
        &t,
        &claim.0,
        claim.1,
        &mut words,
        &mut spec,
    )?;

    // Use a 10-variable transform over the same domain. The coefficient
    // of degree 512 is live. Slots 513..1023 must be zero, including
    // their padding. The short MLE tree begins after slot 1023.
    let mut pad = StructWordRegion::new(t.seg, 13, 3);
    for w in 0..8 {
        pad.push_xor(513, 511, L::same(w));
    }
    spec.word_regions.push(pad);
    let d0 = p.word_vars + p.log_inv_rate;
    let mut coeffs = op.pcs.final_coeffs.clone();
    coeffs.resize(1024, E::ZERO);
    let layers = eval_additive_fft_layers(&coeffs, d0, p.total_folds(), 10, d - 10);
    let code = &layers[0];

    spec.fft_gkr = Some(Radix4FftGkrSpec {
        d0,
        total_folds: p.total_folds(),
        final_vars: 10,
        log_inv_rate: d - 10,
        cw_seg: id("tuples"),
        order: crate::fft_gkr::CodewordOrder::Tuple,
        coeffs_seg: t.seg,
        coeffs_sub: 0,
    });
    // The FFT and lookup share exactly one copy of the codeword.
    // Columns 0..5 carry the value, 5 the Base2 address and 6 the draw.
    let reads = id("reads");
    let lookup = SelfShoutCo::new_tuple(
        &layout,
        "tuples",
        "reads",
        d,
        7,
        6,
        5,
        ShoutDigitBase::Base2,
    )
    .map_err(why)?;
    let limbs = |v: &E| v.0.map(|x| x.0);
    lookup.fill_tuple_arena(
        &layout,
        &code.iter().flat_map(limbs).collect::<Vec<_>>(),
        &mut words,
    );
    let shift = p.total_folds() - p.fold_schedule[0];
    let mask = (1u64 << d) - 1;
    let mut queries = vec![(0, limbs(&code[0])); 128];
    let mut draws = vec![];
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        let pos = ((raw >> shift) & mask) as usize;
        queries[q] = (pos, limbs(&code[pos]));
        draws.push((raw, code[pos]));
    }
    lookup.fill_tuple_queries(&layout, &queries, &mut words);
    let mut addr = StructWordRegion::new(reads, 7, 3);
    addr.push_and(
        0,
        p.queries,
        L::from_const(mask),
        L::zero().with_term(T::same(6, ShiftOp::Srl(shift as u8))),
        L::same(5),
    );
    spec.word_regions.push(addr);
    spec.link_ranges.push(LinkRangeRule {
        src_seg: t.seg,
        src_word_base: t.query_word,
        src_stride_log: 0,
        dst_seg: reads,
        dst_word_base: 6,
        dst_stride_log: 3,
        count: p.queries,
        word_pairs: vec![(0, 0)],
    });
    let base = layout.word_range(reads).start;
    for (q, &raw) in t.raw_queries.iter().enumerate() {
        words[base + 8 * q + 6] = raw;
    }
    if auth {
        super::authenticated::wire(
            &layout,
            &mut words,
            &mut spec,
            p,
            op,
            &t,
            scope == Scope::Register,
        )?;
    } else {
        let data = layout.word_range(t.seg).start;
        for i in 0..t.folds.len() {
            for off in [data + t.alpha_word + 64 * i, data + t.beta_word + 8 * i] {
                spec.dynamic_positions.extend(off..off + 5);
            }
        }
        for q in 0..p.queries {
            let off = layout.word_range(reads).start + 8 * q;

            spec.dynamic_positions.push(off + 6);
            spec.dynamic_positions.extend(off..off + 5);
        }
    }
    if let Some(((root, off), main, point, value)) = links {
        if !auth
            || spec.dynamic_positions.len() != 31 + 5 * (p.bit_vars + 1)
            || spec.transcript.is_none()
        {
            return Err("expected authenticated opening ports".into());
        }
        // The combined tape binds the state. Supply the root and
        // the unified terminal evaluation by internal copies.
        for (src_seg, src_word_base, src_stride_log, dst_word_base, dst_stride_log, count, width) in [
            (root, off, 0, t.root_word, 0, 1, 6),
            (main, point, 6, sumcheck::POINT_WORD, 3, p.bit_vars, 5),
            (main, value, 0, sumcheck::VALUE_WORD, 0, 1, 5),
        ] {
            spec.link_ranges.push(LinkRangeRule {
                src_seg,
                src_word_base,
                src_stride_log,
                dst_seg: t.seg,
                dst_word_base,
                dst_stride_log,
                count,
                word_pairs: (0..width).map(|j| (j, j)).collect(),
            });
        }
        spec.dynamic_positions = exposed;
    } else if !exposed.is_empty() {
        return Err("unexpected prefix pins".into());
    }
    spec.validate(&layout).map_err(why)?;
    let boundary = Boundary {
        state,
        claim: claim.clone(),
        roots: std::iter::once(op.commitment.root)
            .chain(op.pcs.inner_roots.iter().copied())
            .collect(),
        folds: t.folds,
        draws,
    };
    let key = Key {
        protocol: if links.is_some() {
            Protocol::Projected
        } else if auth {
            Protocol::Authenticated
        } else {
            Protocol::Successor
        },
        pcs: if links.is_some() {
            // Keep the ThreeStage rate and work budget. The smaller
            // verifier table removes two rounds at the same tail size.
            if layout.committed_vars() != 27 {
                return Err("unexpected projected width".into());
            }
            super::compact_params()?
        } else {
            BinPcsParams::for_target(layout.committed_vars(), BinTarget::Classical128)
                .map_err(why)?
        },
        layout,
        spec,
        keccak: vec![KeccakCo {
            seg: segs.keccak,
            instances: if auth { 8192 } else { 256 },
            variant: Variant::TurboShake12,
        }],
        lookup,
    };
    Ok(Assembly {
        key,
        words,
        boundary,
        #[cfg(test)]
        calls: t.calls,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{
        pcs::{OpenedFibers, final_codeword},
        wire::Reader,
    };
    use dsig_slab::Bits;

    #[test]
    fn forest_outer_26_bit_opening_registers() {
        let params = BinPcsParams::for_target(26, BinTarget::Classical128).unwrap();
        assert_eq!(params.fold_schedule, [5, 3, 3]);
        let key = Terminal::register_params(FoldProfile::ThreeStage, params).unwrap();
        assert_eq!(key.params.bit_vars, 26);
    }

    #[test]
    #[ignore = "set DWW_SFX_DIR to three verified native opening fixtures"]
    fn actual_folded_terminals() {
        let base = std::path::PathBuf::from(std::env::var_os("DWW_SFX_DIR").unwrap());
        for (name, profile) in [
            ("three", FoldProfile::ThreeStage),
            ("compact", FoldProfile::Compact),
            ("standard", FoldProfile::Standard),
        ] {
            let data = std::fs::read(base.join(format!("{name}.sfx"))).unwrap();
            let mut r = Reader::new(&data);
            r.tag(b"SFX1").unwrap();
            let state = std::array::from_fn(|_| r.word().unwrap());
            let claim = (r.exts(29).unwrap(), r.ext().unwrap());
            let op = SlabOpening::from_bytes(r.rest()).unwrap();
            let registered = Terminal::register(profile).unwrap();
            let p = &registered.params;
            let mut a = compile(profile, p, state, &claim, &op).unwrap();
            assert!(registered.key.same_registration(&a.key));
            let layout = &a.key.layout;
            let spec = &a.key.spec;
            let values = a.boundary.values(p).unwrap();
            let check = |w: &[u64]| spec.check_witness(&Bits { layout, words: w }, &values);
            check(&a.words).unwrap();
            let subs = p.subspaces(p.word_vars + 1);
            let native = final_codeword(p, &op.pcs.final_coeffs, &subs);
            let k = p.word_vars + p.log_inv_rate - p.fold_schedule[0];
            let mut first: Vec<_> = a
                .boundary
                .draws
                .iter()
                .map(|(raw, _)| (*raw as usize) & ((1 << k) - 1))
                .collect();
            first.sort_unstable();
            first.dedup();
            let fibers =
                OpenedFibers::rebuild(p, &op.pcs, first, &a.boundary.folds, &subs).unwrap();
            for &(raw, symbol) in &a.boundary.draws {
                let index =
                    ((raw as usize) & ((1 << k) - 1)) >> (p.total_folds() - p.fold_schedule[0]);
                assert_eq!(symbol, native[index]);
                assert!(fibers.last_folds.contains(&(index, symbol)));
            }
            for (seg, offset) in [
                ("data", 513 * 8),
                ("data", 1023 * 8 + 7),
                ("data", 511 * 8 + 6),
                ("data", 512 * 8),
                ("data", 511 * 8),
                ("mle", 8 * (15 * 512 + 20)),
                ("reads", 5),
                ("reads", 6),
            ] {
                let index = layout.word_range(layout.id(seg).unwrap()).start + offset;
                a.words[index] ^= 1;
                assert!(check(&a.words).is_err(), "unbound {seg} {offset}");
                a.words[index] ^= 1;
            }
            let start = std::time::Instant::now();
            let (mut boundary, proof) = registered.prove(state, &claim, &op, [0x44; 32]).unwrap();
            let prove = start.elapsed();
            registered.verify(&boundary, &proof).unwrap();
            eprintln!(
                "{profile:?} vars={} calls={} rows={} draws={} pins={} proof={} issue={prove:?} verify={:?}",
                layout.bit_vars(),
                a.calls,
                spec.binext_regions
                    .iter()
                    .map(|r| r.rows.len())
                    .sum::<usize>(),
                boundary.draws.len(),
                values.len(),
                proof.len(),
                start.elapsed() - prove
            );
            boundary.roots[0][0] ^= 1;
            assert!(registered.verify(&boundary, &proof).is_err());
            boundary.roots[0][0] ^= 1;
            boundary.folds[13].1 ^= E::ONE;
            assert!(registered.verify(&boundary, &proof).is_err());
            boundary.folds[13].1 ^= E::ONE;
            boundary.draws[0].1 ^= E::ONE;
            assert!(registered.verify(&boundary, &proof).is_err());
            if profile == FoldProfile::ThreeStage {
                // Change a codeword symbol and every matching lookup and
                // pin. Only the FFT binding can detect this substitution.
                let pos = ((a.boundary.draws[0].0 >> 8) & 8191) as usize;
                a.words[layout.word_range(layout.id("tuples").unwrap()).start + 8 * pos] ^= 1;
                for (q, (raw, v)) in a.boundary.draws.iter_mut().enumerate() {
                    if ((*raw >> 8) & 8191) as usize == pos {
                        *v ^= E::ONE;
                        a.words[layout.word_range(layout.id("reads").unwrap()).start + 8 * q] ^= 1;
                    }
                }
                let pins = a.boundary.values(p).unwrap();
                spec.check_witness(
                    &Bits {
                        layout,
                        words: &a.words,
                    },
                    &pins,
                )
                .unwrap();
                let changed = registered
                    .key
                    .prove_values(&pins, a.words, [0x42; 32])
                    .unwrap();
                assert!(registered.verify(&a.boundary, &changed).is_err());
                eprintln!(
                    "refused substituted tuple and matching reads {} B",
                    changed.len()
                );

                // The prefix and authentication circuit must still bind the
                // incoming root. This terminal cannot inspect a sibling.
                let mut disconnected = op.clone();
                disconnected.pcs.openings.clear();
                let probe = compile(profile, p, state, &claim, &disconnected).unwrap();
                assert_eq!(probe.boundary.values(p).unwrap(), values);
                registered.verify(&probe.boundary, &proof).unwrap();

                // Rebuild all messages after changing the work nonce.
                let mut bad = op.clone();
                bad.pcs.pow_nonce ^= 1;
                let (bad_boundary, candidate) =
                    registered.prove(state, &claim, &bad, [0x45; 32]).unwrap();
                assert!(registered.verify(&bad_boundary, &candidate).is_err());
                eprintln!("refused regenerated nonce descendant {} B", candidate.len());
            }
        }
    }
}
