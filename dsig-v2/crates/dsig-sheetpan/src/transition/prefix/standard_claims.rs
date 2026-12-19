//! Lift a child's five coprocessor claims (two of its Keccak GKR, three of
//! its codeword lookup), check the ragged outer terminal, and bind the
//! unified inner chain to those claims plus the remaining (already scaled)
//! obligations, by the rows of `Dsig.Sheetpan.Claims` (`finish`). The
//! caller must bind both remainder ports.
use super::standard_unified::{self, Slots};
use crate::keccak_gkr::packed::FoldedKeccak;
use crate::lean_piece::{CLAIMS_HEAD, CLAIMS_TAIL, Template, install_with};
use crate::link_replay::LinkReplay;
use crate::structured::RowBinExtRegion as Region;
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::BinExt as E;
use dsig_slab::{Claim, Layout, SegId};
use std::sync::OnceLock;

/// Variables of the narrowest claims segment: one lane of 1,024 cells.
/// The arithmetic of a child whose key has many regions takes more cells
/// than that: [`vars`].
pub const VARS: usize = 19;
/// Variables of the claims segment of a registration whose keys verify up
/// to `children` children. A key of more than two has more regions than
/// one lane of cells serves (about six cells a region), so its children's
/// claims segments have two lanes.
pub const fn vars(children: usize) -> usize {
    if children > 2 { VARS + 1 } else { VARS }
}
/// Whether a segment of `vars` variables is a claims segment.
pub(super) const fn fits(vars: usize) -> bool {
    vars == VARS || vars == VARS + 1
}
pub const TARGET_WORD: usize = 0;
pub const WEIGHT_WORD: usize = 8;

/// How many prior claims a cycle child hands its parent: its Keccak GKR's
/// output and input claims and its pointer link's target, host and pointer
/// claims ([`prepare_link`]). The compiled key weight skips their scales
/// (`key_weight::Code::new`).
pub(super) const PRIORS: usize = 5;

/// A child's prior claim as cells of this key: the cells of its segment
/// coordinates and of its value in segment `seg`, and its point lifted to
/// the child's table, whose coordinates past the cells are the child
/// layout's constants.
pub struct Prior {
    seg: SegId,
    low: Vec<usize>,
    value: usize,
    point: Vec<E>,
}

/// The child's prior claims in the order its verifier collects them: the
/// Keccak GKR's output and input claims, then the lookup's target, host
/// and pointer claims; with their cells.
pub fn prepare_link(
    layout: &Layout,
    child_layout: &Layout,
    kg: &FoldedKeccak,
    link: &LinkReplay,
    words: &[u64],
) -> Result<(Vec<Claim>, Vec<Prior>), String> {
    if !matches!(child_layout.bit_vars(), 27 | 28) {
        return Err("child prior layout".into());
    }
    let k = child_layout.id("tree").ok_or("missing Keccak segment")?;
    let [(o, ov), (i, iv)] = kg.boundary_slots();
    let mut inputs = vec![
        (kg.seg, o.to_vec(), ov, k, Some(E::ONE)),
        (kg.seg, i.to_vec(), iv, k, Some(E::ZERO)),
    ];
    inputs.extend(link.claims(child_layout).map(|(local, low, value)| (link.seg, low, value, local, None)));
    let mut claims = Vec::new();
    let mut priors = Vec::new();
    for (source, low, value, local, io) in inputs {
        let row = &words[layout.word_range(source)];
        let mut z: Vec<_> = low.iter().map(|&s| Region::read_slot(row, 0, s, 0)).collect();
        z.extend(io);
        if z.len() != child_layout.segment(local).vars {
            return Err("prior claim dimension".into());
        }
        let point = child_layout.lift(local, &z);
        let v = Region::read_slot(row, 0, value, 0);
        claims.push((point.clone(), v));
        priors.push(Prior { seg: source, low, value, point });
    }
    if priors.len() != PRIORS {
        return Err("a cycle child hands five prior claims".into());
    }
    Ok((claims, priors))
}

/// Check the ragged outer terminal and bind the inner chain to the prior
/// claims and the remainders.
///
/// The rows and links are `Dsig.Sheetpan.Claims.head` and `tail` at the
/// parameter words its module doc lays out, loaded from
/// `descriptors/claims_head.spg` and `claims_tail.spg`; piece-local segment 0
/// is `main`, 1 the claims segment, and each further one a segment a prior
/// claim is read from. `head` is installed before the inner rounds are
/// filled (its target is their first claim), `tail` after.
/// `Dsig.Sheetpan.ClaimsSound.finish_spec` states that on every satisfying
/// table the outer terminal check holds, the chain's first claim is the
/// target remainder plus `Σ_j alpha_in^j v_j` over the priors, and its last
/// claim `f` satisfies `f + table_val (weight remainder + priorWeight) = 0`,
/// each prior's point being its cells followed by the constants of its lift.
#[allow(clippy::too_many_arguments)]
pub fn finish(
    layout: &Layout,
    main: SegId,
    seg: SegId,
    slots: &Slots,
    priors: &[Prior],
    proof: &UnifiedStepProof,
    child_spec: &UnifiedStepSpec,
    remainder: [E; 2],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let max = child_spec.max_outer_vars();
    let dim = slots.rho.len();
    if words.len() != layout.words()
        || main == seg
        || !fits(layout.segment(seg).vars)
        || !matches!(dim, 27..=29)
        || proof.inner.len() != dim
        || slots.r_outer.len() != max
        || slots.tau_outer.len() != max
        || slots.word_finals.len() != child_spec.word_regions.len()
        || slots.be_finals.len() != child_spec.binext_regions.len()
        || max == 0
        || slots.word_finals.is_empty()
        || priors.is_empty()
        || priors.iter().any(|p| p.point.len() != dim || p.low.len() > dim)
    {
        return Err("projected claims shape".into());
    }
    // Piece-local segments: `main`, the claims segment, then the priors' own.
    let mut segs = vec![main, seg];
    let mut locals = Vec::with_capacity(priors.len());
    for p in priors {
        locals.push(match segs.iter().position(|&s| s == p.seg) {
            Some(i) => i,
            None => {
                segs.push(p.seg);
                segs.len() - 1
            }
        });
    }
    let finals: Vec<_> = slots.word_finals.iter().chain(&slots.be_finals).collect();
    let reads: usize = priors.iter().map(|p| p.low.len() + 1).sum();
    let mut ps = vec![
        layout.segment(seg).vars - VARS,
        dim,
        max,
        finals.len(),
        slots.inner_init,
        slots.inner_final,
        priors.len(),
        reads,
        slots.alpha_in,
        slots.table_val,
        slots.alpha_outer,
        slots.outer_final,
    ];
    ps.extend(&slots.rho);
    ps.extend(&slots.tau_outer);
    ps.extend(&slots.r_outer);
    ps.extend(finals.iter().flat_map(|t| t.iter().copied()));
    ps.extend(child_spec.word_regions.iter().map(|x| x.outer_vars()));
    ps.extend(child_spec.binext_regions.iter().map(|x| x.outer_vars()));
    let (mut list, mut base) = (ps.len() + 6 * priors.len(), 0);
    for (p, &local) in priors.iter().zip(&locals) {
        // The coordinates past the cells are the bits of the lift.
        let mut bits = 0;
        for (t, &x) in p.point[p.low.len()..].iter().enumerate() {
            if x == E::ONE {
                bits |= 1 << t;
            } else if x != E::ZERO {
                return Err("prior claim constant".into());
            }
        }
        ps.extend([local, p.low.len(), bits, p.value, list, base]);
        list += p.low.len();
        base += p.low.len() + 1;
    }
    for p in priors {
        ps.extend(&p.low);
    }
    let ps: Vec<u64> = ps.into_iter().map(|x| x as u64).collect();
    let regions = || {
        format!(
            "{} word and {} extension regions",
            child_spec.word_regions.len(),
            child_spec.binext_regions.len()
        )
    };
    let w = &mut words[layout.word_range(seg)];
    Region::write_slot(w, 0, TARGET_WORD / 8, 0, remainder[0]);
    Region::write_slot(w, 0, WEIGHT_WORD / 8, 0, remainder[1]);
    static HEAD: OnceLock<Result<Template, String>> = OnceLock::new();
    static TAIL: OnceLock<Result<Template, String>> = OnceLock::new();
    install_with(&HEAD, CLAIMS_HEAD, &ps, layout, &segs, words, spec)
        .map_err(|e| format!("claims of {}: {e}", regions()))?;
    // `head` wrote the target into the chain's first claim.
    let target = Region::read_slot(&words[layout.word_range(main)], 0, slots.inner_init, 0);
    standard_unified::fill_inner(layout, main, proof, target, words)?;
    install_with(&TAIL, CLAIMS_TAIL, &ps, layout, &segs, words, spec)
        .map_err(|e| format!("claims of {}: {e}", regions()))
}

#[test]
fn lifted_link_priors_and_ragged_finals() {
    use crate::structured::{StructWordRegion, quad_next_claim};
    use crate::transition::wrap::opening::empty;
    use dsig_binfield::BinTranscript;
    use dsig_slab::{Bits, LinkHost, LinkPort, LinkTarget, PointerLinkCo, TargetPart};

    let child = Layout::new(&[("aux", 26), ("tree", 25), ("tuples", 22), ("reads", 16), ("ptrs", 13)]).unwrap();
    let dim = child.bit_vars();
    let layout = Layout::new(&[
        ("main", standard_unified::SEGMENT_VARS),
        ("kg", crate::keccak_gkr::packed::SEGMENT_VARS),
        ("ss", LinkReplay::segment_vars("tuple_link_13_7").unwrap()),
        ("claims", VARS),
    ])
    .unwrap();
    let main = layout.id("main").unwrap();
    let seg = layout.id("claims").unwrap();
    let kg = FoldedKeccak::new(layout.id("kg").unwrap(), 8192).unwrap();
    let k = child.id("tree").unwrap();
    let co = PointerLinkCo::new(
        &child,
        LinkTarget {
            parts: vec![TargetPart { seg: child.id("tuples").unwrap(), entry_vars: 13, slot_vars: 9, columns: vec![0, 64, 128, 192, 256] }],
            indexed: true,
        },
        vec![LinkHost {
            seg: child.id("reads").unwrap(),
            lane_vars: 7,
            stride_vars: 9,
            ptr_seg: child.id("ptrs").unwrap(),
            ports: vec![LinkPort { en_word: 7, addr_word: Some(5), val_words: (0..5).collect() }],
        }],
    )
    .unwrap()
    .bound();
    let link = LinkReplay::new(layout.id("ss").unwrap(), &co, &child).unwrap();
    let mut words = vec![0; layout.words()];
    let mut rng = BinTranscript::new(b"claims-ragged");
    let mut expected = Vec::new();
    let [(out, ov), (input, iv)] = kg.boundary_slots();
    let mut inputs = vec![
        (kg.seg, out.to_vec(), ov, k, Some(E::ONE)),
        (kg.seg, input.to_vec(), iv, k, Some(E::ZERO)),
    ];
    let link_claims = link.claims(&child);
    inputs.extend(link_claims.clone().map(|(local, low, value)| (link.seg, low, value, local, None)));
    for (s, point, value, local, io) in inputs {
        let mut z = vec![];
        let row = &mut words[layout.word_range(s)];
        for slot in point {
            let x = rng.challenge_ext();
            Region::write_slot(row, 0, slot, 0, x);
            z.push(x);
        }
        z.extend(io);
        let v = rng.challenge_ext();
        Region::write_slot(row, 0, value, 0, v);
        expected.push((child.lift(local, &z), v));
    }
    let mut spec = empty();
    let (prior, priors) = prepare_link(&layout, &child, &kg, &link, &words).unwrap();
    assert_eq!(&prior[..], &expected);
    assert_eq!(prior[0].0[24], E::ONE);
    assert_eq!(prior[1].0[24], E::ZERO);
    let (arena, queries) = (child.id("tuples").unwrap(), child.id("reads").unwrap());
    let mut widths = empty();
    widths.word_regions.push(StructWordRegion::new(arena, child.segment(arena).vars - 15, 9));
    widths.binext_regions.push(Region::new(queries, child.segment(queries).vars - 12, 3));
    let max = widths.max_outer_vars();
    let inner = standard_unified::INNER;
    let slots = Slots {
        alpha_in: 200,
        table_val: 201,
        alpha_outer: 202,
        outer_final: 203,
        word_finals: vec![[204, 205, 206]],
        be_finals: vec![[207, 208, 209]],
        tau_outer: (220..220 + max).collect(),
        r_outer: (260..260 + max).collect(),
        inner_init: inner * 8,
        inner_final: (inner + dim) * 8,
        rho: (0..dim).map(|i| (inner + i) * 8 + 3).collect(),
        ..Slots::default()
    };
    let w = &mut words[layout.word_range(main)];
    let mut sample = |i| {
        let x = rng.challenge_ext();
        Region::write_slot(w, 0, i, 0, x);
        x
    };
    let alpha = sample(slots.alpha_in);
    let beta = sample(slots.alpha_outer);
    let [a, b, c] = slots.word_finals[0].map(&mut sample);
    let [d, e, f] = slots.be_finals[0].map(&mut sample);
    let tau: Vec<_> = slots.tau_outer.iter().copied().map(&mut sample).collect();
    let r: Vec<_> = slots.r_outer.iter().copied().map(&mut sample).collect();
    let rho: Vec<_> = slots.rho.iter().copied().map(&mut sample).collect();
    let mask = r[widths.binext_regions[0].outer_vars()..]
        .iter()
        .fold(E::ONE, |acc, &x| acc * (E::ONE ^ x));
    let outer = dsig_binfield::poly::eq_eval(&tau, &r) * ((a * b) ^ c ^ (beta * mask * ((d * e) ^ f)));
    Region::write_slot(w, 0, slots.outer_final, 0, outer);
    let target = rng.challenge_ext();
    let inner_messages: Vec<_> = (0..dim)
        .map(|_| [rng.challenge_ext(), rng.challenge_ext()])
        .collect();
    let weight = inner_messages
        .iter()
        .zip(&rho)
        .fold(target, |v, (&msg, &x)| quad_next_claim(v, msg, x));
    Region::write_slot(w, 0, slots.table_val, 0, E::ONE);
    let proof = UnifiedStepProof {
        outer: vec![],
        word_finals: vec![],
        be_finals: vec![],
        bshout: None,
        ring_frob: None,
        fft_gkr: None,
        inner: inner_messages,
        table_val: E::ONE,
    };
    let mut chain = Region::new(main, standard_unified::SEGMENT_VARS - 12, 3);
    crate::lean_piece::deg2_chain(&mut chain, inner, dim).unwrap();
    spec.binext_regions.push(chain);
    // Reference decomposition: remove the alpha-weighted prior claims.
    let mut rest = [target, weight];
    let mut power = E::ONE;
    for (z, v) in &prior {
        rest[0] ^= power * *v;
        rest[1] ^= power * dsig_binfield::poly::eq_eval(z, &rho);
        power *= alpha;
    }
    finish(
        &layout, main, seg, &slots, &priors, &proof, &widths, rest, &mut words, &mut spec,
    )
    .unwrap();
    spec.validate(&layout).unwrap();
    let check = |w: &[u64]| {
        spec.check_witness(
            &Bits {
                layout: &layout,
                words: w,
            },
            &[],
        )
    };
    check(&words).unwrap();
    for (s, i) in [
        (kg.seg, 8 * out[3]),
        (link.seg, 8 * link_claims[2].1[dim - 15]),
        (link.seg, 8 * link_claims[0].2),
        (link.seg, 8 * link_claims[1].2),
        (kg.seg, 8 * ov),
        (main, slots.outer_final * 8),
        (main, slots.rho[0] * 8),
        (main, slots.table_val * 8),
        (seg, TARGET_WORD),
        (seg, WEIGHT_WORD),
    ] {
        let at = layout.word_range(s).start + i;
        words[at] ^= 1;
        assert!(check(&words).is_err());
        words[at] ^= 1;
    }
}
