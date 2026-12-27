//! Opt-in arithmetic differential against the native SemVM child bank.
//! DWW_FP_BANK=1 checks every ragged slot and the residual contribution of
//! the corresponding queries. The caller still supplies the system/shape,
//! the public W,C evaluations and the total number of preceding queries.

use crate::sem_vm::{SemOutcome, SemVmProgram};
use dsig_binfield::{BinExt, BinTranscript, GF2_64, pcs::WordClaim, zk_masks::SparseQuery};
use dsig_field::duplex::{with_duplex_tap, without_duplex_tap};
use dsig_slab::Layout;
use dsig_slab::carried_public::{
    PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle,
};
use dsig_slab::hidden::{Coprocessor, Hid, HiddenProof, run_coprocessor_verifier};
use dsig_slab::layout::ReservedLayout;
use dsig_slab::word_ops::{RaggedSimdWordAndCo, RaggedSimdWordAndProof};

fn limbs(x: BinExt) -> [u64; 5] {
    x.0.map(|x| x.0)
}

fn extension(row: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|i| GF2_64(row[i])))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_child(
    mut before: BinTranscript,
    mut pre_batch: BinTranscript,
    co: &RaggedSimdWordAndCo<'_>,
    layout: &Layout,
    proof: &HiddenProof<RaggedSimdWordAndProof>,
    queries: &[SparseQuery],
    claims: &[(Vec<BinExt>, Hid)],
    rhos: &[BinExt],
    reserved: &ReservedLayout,
    bank: &WordClaim,
    state: [u64; 25],
) {
    // Recover the full multi-block τ draw on an isolated transcript.
    // The regions batch is the child's first run: its masks and queries come first.
    const BASE: usize = 0;
    const FIRST: usize = 0;
    // The words the transcript holds unpermuted: the statement's last ones.
    let start = before.pending_len();
    assert!(start <= 16);
    let initial_state = *before.state();
    let (ragged, tape) = with_duplex_tap(|| {
        before.absorb_word(b"dsig-spine/zk/coprocessor", 0);
        let (_, qs) = run_coprocessor_verifier(co, layout, proof, BASE, &mut before).unwrap();
        before.align();
        qs
    });
    let shape = co.hidden_shape(layout);
    let k = co.num_regions();
    let w = co.max_outer_vars();
    let slots = shape.slots();
    // The outer and the inner sum-check's ends, then two of each region's product.
    let end = FIRST + 2 + 2 * k;
    assert_eq!(&ragged, &queries[FIRST..end]);
    let ordinal = queries.len() - 1;
    assert!(end <= ordinal);
    let gamma_batch = without_duplex_tap(|| {
        pre_batch.absorb_count(b"dsig-slab/claim-batch/v1", claims.len());
        for (_, h) in claims {
            pre_batch.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
        }
        pre_batch.challenge_ext()
    });
    let lambda = extension(&state);
    let mut coeffs = vec![BinExt::ZERO; slots];
    let mut others = BinExt::ZERO;
    let mut power = BinExt::ONE;
    for (i, q) in queries.iter().enumerate() {
        if !(FIRST..end).contains(&i) {
            others ^= q.value * power;
        }
        for &(slot, c) in &q.terms {
            if (BASE..BASE + slots).contains(&slot) {
                assert!((FIRST..end).contains(&i) || i == ordinal);
                coeffs[slot - BASE] ^= power * c;
            }
        }
        power *= lambda;
    }
    let terms: std::collections::HashMap<_, _> = bank.terms.iter().copied().collect();
    assert_eq!(bank.terms.len(), terms.len());
    for (i, &value) in coeffs.iter().enumerate() {
        let mut c = value;
        for j in 0..5 {
            let at = reserved.bank_word_index(5 * (BASE + i) + j);
            assert_eq!(terms.get(&at).copied().unwrap_or(BinExt::ZERO), c);
            c = c.mul_y();
        }
    }

    // One inner sum-check of all regions, over the variables of the longest.
    let inner_n: usize = co
        .regions
        .iter()
        .map(|r| r.system.transparent_segment_vars())
        .max()
        .unwrap();
    let mut arena = vec![
        k as u64,
        w as u64,
        ordinal as u64,
        rhos.len() as u64,
        shape.sends as u64,
        inner_n as u64,
    ];
    arena.extend(limbs(lambda));
    arena.extend(limbs(gamma_batch));
    arena.extend(limbs(bank.value ^ others));
    arena.push(start as u64);
    arena.extend(rhos.iter().copied().flat_map(limbs));
    let tau_words = (w + 1) * 5;
    let blocks = tau_words.div_ceil(17);
    arena.extend(tape.squeezed[..blocks].iter().flatten().take(tau_words));
    let draws: Vec<_> = tape.squeezed[blocks..]
        .iter()
        .map(|d| extension(d))
        .collect();
    assert_eq!(draws.len(), w + 1 + inner_n + 1);
    arena.extend(draws.iter().copied().flat_map(limbs));
    let outer = &draws[..w];
    let gamma = draws[w];
    let first_inner = w + 1;
    // Match the native public matrix evaluators on the actual side
    // coordinates, independently of the sparse terms and gate checks.
    for region in &co.regions {
        let n = region.system.transparent_segment_vars();
        // Every region's inner point is a prefix of the one inner point.
        let inner = &draws[first_inner..first_inner + n];
        let wiring = WordSystemWiringOracle::new(region.system);
        let constants = WordSystemConstOracle::new(region.system);
        let mut wire = BinExt::ZERO;
        let mut constant = BinExt::ZERO;
        let mut weight = BinExt::ONE;
        for side in 0..3 {
            let mut point = outer[..6 + region.system.transparent_row_vars()].to_vec();
            point.extend([BinExt::from_bit(side == 1), BinExt::from_bit(side == 2)]);
            constant ^= weight * constants.eval(&point);
            wire ^= weight * wiring.eval(&[inner, &point].concat());
            weight *= gamma;
        }
        arena.extend([region.outer_vars() as u64, n as u64]);
        arena.extend(limbs(wire));
        arena.extend(limbs(constant));
    }
    assert_eq!(&tape.absorbed[start..start + 2], &[0, k as u64]);
    assert_eq!(tape.absorbed.len() - start - 2, 5 * slots);
    let messages = arena.len() + start + 2;
    arena.extend_from_slice(&tape.absorbed);
    let coefficient_base = arena.len();
    arena.extend(coeffs.into_iter().flat_map(limbs));
    let prior = arena.len();
    arena.extend(initial_state);
    arena.extend(*before.state());
    arena.resize((arena.len() + 20).next_multiple_of(2), 0);
    let book =
        SemVmProgram::from_lean_book_bytes(include_bytes!("../../panzk-zkvm/artifacts/sem_vm/fp_ragged.sembook"))
            .unwrap();
    let execute = |a| {
        book.execute(0, 0, 0, 1 << 20, [0; 4], a)
            .unwrap()
            .statement
            .outcome
    };
    assert_eq!(execute(arena.clone()), SemOutcome::Ok);
    // Change every class of contributing view independently on a
    // small leaf, keeping the other equations fixed.
    if k <= 4 {
        let tau = 22 + 5 * rhos.len();
        let finals = messages + 15 * w;
        let inner_rounds = finals + 15 * k;
        let values = inner_rounds + 10 * inner_n;
        let product = messages + 5 * shape.sends;
        assert_eq!(values + 5 * k, product);
        for word in [
            prior,
            prior + 25,
            messages - 2 - start,
            messages - 2,
            messages - 1,
            2,
            5,
            6,
            11,
            16,
            22,
            tau,
            tau + 5 * (w + 1),
            tau + 5 * (2 * w + 2),
            tau + 5 * (2 * w + 2 + inner_n - 1),
            messages,
            finals,
            inner_rounds,
            values,
            values + 5 * (k - 1),
            product,
            product + 5 * k,
            product + 10 * k,
            coefficient_base,
            coefficient_base + 15 * w,
            coefficient_base + 15 * w + 15 * k,
            coefficient_base + 5 * (shape.sends - k),
            coefficient_base + 5 * (shape.sends - 1),
            coefficient_base + 5 * (slots - 1),
        ] {
            let mut changed = arena.clone();
            changed[word] ^= 1;
            assert_eq!(
                execute(changed),
                SemOutcome::Trap,
                "changed ragged word {word}"
            );
        }
    }
    eprintln!(
        "fp ragged bank: regions={k} slots={slots} query_range={FIRST}..{end} total={} words={}",
        ordinal + 1,
        arena.len()
    );
}
