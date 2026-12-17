//! Differential test for the Lean bank product component using the actual
//! SemVM entry WordSystems. The single-region fixture appends ClaimBatch
//! immediately after the entry run, then draws the bank folding challenge.
//! Set DWW_FP_BANK=1 during sequential_receipt_survives_prover_exit to
//! compare the same equations against actual child WordClaims. Remaining
//! coprocessor residuals are removed by the host for this differential.

use crate::fixed_point_recursion::lean_ties::tie;
use crate::sem_vm::{SemOutcome, SemVmProgram};
use crate::simd_jit::CompiledWordWitness;
use dsig_binfield::{BinExt, BinTranscript, GF2_64, pcs::WordClaim, zk_masks::SparseQuery};
use dsig_field::duplex::DuplexTap;
use dsig_field::{duplex::with_duplex_tap, rng::XofRng};
use dsig_slab::carried_public::{
    PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle,
};
use dsig_slab::claim_batch::{
    Identity, prove_claim_batch_hidden, verify_claim_batch_hidden_with_weights,
};
use dsig_slab::hidden::{Coprocessor, run_coprocessor_prover, run_coprocessor_verifier};
use dsig_slab::word_ops::{WordAndCo, WordSystem};
use dsig_slab::{Bits, Layout};
use dsig_slab::{
    claim_batch::ClaimBatchProof, hidden::HiddenProof, layout::ReservedLayout,
    word_ops::WordAndProof,
};

#[test]
fn entry_product_matches_native_sparse_bank() {
    for artifact in [
        include_bytes!("../artifacts/sem_vm/entry_arenahash_plain.sementry").as_slice(),
        include_bytes!("../artifacts/sem_vm/entry_retword_plain.sementry").as_slice(),
    ] {
        // SVE1 header, sized WPRG, 8 call words and 4 words per root.
        assert_eq!(&artifact[..4], b"SVE1");
        let end = 14 + u32::from_le_bytes(artifact[10..14].try_into().unwrap()) as usize;
        let sys = WordSystem::from_lean_wprg_bytes(&artifact[14..end]).unwrap();
        let input_count = if artifact[8] == 1 { 16 } else { 12 };
        let indices: Vec<_> = artifact[end..]
            .chunks_exact(4)
            .take(input_count)
            .map(|w| u32::from_le_bytes(w.try_into().unwrap()) as usize)
            .collect();
        let mut inputs = vec![0; input_count];
        inputs[0] = u64::MAX;
        let witness = CompiledWordWitness::compile(&sys, &indices)
            .unwrap()
            .eval_1_vec(&inputs);
        assert!(sys.eval_check(&witness));

        let layout = Layout::new(&[("entry", WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::bound(&layout, "entry", &sys).unwrap();
        let mut words = vec![0; layout.words()];
        co.fill(&layout, &witness, &mut words);
        let bits = Bits {
            layout: &layout,
            words: &words,
        };
        let shape = co.hidden_shape(&layout);
        assert_eq!((shape.sends, shape.products), (tie("entry_sends"), tie("entry_products")));
        let mut rng = XofRng::from_seed([9; 32]);
        let pads: Vec<_> = (0..shape.slots())
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        let mut t = BinTranscript::new(b"fp-bank-entry-product");
        let start = t.pending_len();
        t.absorb_word(b"run", 0);
        let mut prover = t.clone();
        let (proof, claims, expected) =
            run_coprocessor_prover(&co, &bits, 0, &pads, &mut rng, &mut prover).unwrap();
        let n = layout.bit_vars();
        let view = Identity(n);
        let batch_pads: Vec<_> = (0..2 * n)
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        let (batch, _, native_batch) = prove_claim_batch_hidden(
            &view,
            &words,
            &claims,
            shape.slots(),
            &batch_pads,
            &mut prover,
        )
        .unwrap();
        let ((queries, lambda, batch_query, rhos, weight), tape) = with_duplex_tap(|| {
            let (hidden, queries) =
                run_coprocessor_verifier(&co, &layout, &proof, 0, &mut t).unwrap();
            let ((rhos, _), batch_query, _, weight) = verify_claim_batch_hidden_with_weights(
                &view,
                &hidden,
                shape.slots(),
                &batch,
                &mut t,
            )
            .unwrap();
            (queries, t.challenge_ext(), batch_query, rhos, weight)
        });
        assert_eq!(queries, expected);
        assert_eq!(queries.len(), 4);
        assert_eq!(batch_query, native_batch);
        let batch_query = batch_query.unwrap();
        let mut runs = queries;
        runs.push(batch_query);
        check_view(
            &sys,
            &tape,
            start,
            &runs,
            &batch,
            &rhos,
            claims[0].1.c,
            weight,
            shape.slots(),
            lambda,
            None,
        );
    }
}

/// Opt-in child differential. Re-run just the entry under a private tap
/// and extract λ from the actual aligned final squeeze. Other coprocessor
/// queries affect the exponent and are removed from the reference residual.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_child(
    mut t: BinTranscript,
    sys: &WordSystem,
    layout: &Layout,
    proof: &HiddenProof<WordAndProof>,
    queries: &[SparseQuery],
    batch: &ClaimBatchProof,
    rhos: &[BinExt],
    initial: BinExt,
    weight: BinExt,
    reserved: &ReservedLayout,
    mask_base: usize,
    bank: &WordClaim,
    state: [u64; 25],
) {
    let co = WordAndCo::bound(layout, "entry", sys).unwrap();
    let start = t.pending_len();
    let (entry, tape) = with_duplex_tap(|| {
        t.absorb_word(b"dsig-spine/zk/coprocessor", 0);
        let (_, qs) = run_coprocessor_verifier(&co, layout, proof, 0, &mut t).unwrap();
        t.align();
        qs
    });
    assert_eq!(&entry, &queries[..4]);
    let lambda = BinExt(core::array::from_fn(|i| GF2_64(state[i])));
    check_view(
        sys,
        &tape,
        start,
        queries,
        batch,
        rhos,
        initial,
        weight,
        mask_base,
        lambda,
        Some((reserved, bank)),
    );
}

#[allow(clippy::too_many_arguments)]
fn check_view(
    sys: &WordSystem,
    tape: &DuplexTap,
    start: usize,
    queries: &[SparseQuery],
    batch: &ClaimBatchProof,
    rhos: &[BinExt],
    initial: BinExt,
    weight: BinExt,
    mask_base: usize,
    lambda: BinExt,
    native: Option<(&ReservedLayout, &WordClaim)>,
) {
    let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../artifacts/sem_vm/fp_bank_entry_product.sembook"
    ))
    .unwrap();
    let n = rhos.len();
    let ordinal = queries.len() - 1;
    let batch_query = &queries[ordinal];
    let mut arena = tape.absorbed[start..start + tie("entry_run_words")].to_vec();
    arena.push(0);
    let seal = tape.squeezed[25];
    arena.extend_from_slice(&seal[..5]);
    arena.extend(lambda.0.map(|x| x.0));

    // Use the native sparse terms directly, without reconstructing
    // the prover's multiplication formula in the test oracle.
    let mut residual = BinExt::ZERO;
    let mut coeffs = [BinExt::ZERO; 59];
    let mut power = lambda * lambda;
    for q in &queries[2..4] {
        residual ^= q.value * power;
        for &(slot, coeff) in &q.terms {
            coeffs[slot] ^= coeff * power;
        }
        power *= lambda;
    }
    let slots = [30, 31, 56, 57, 58];
    assert!(
        coeffs
            .iter()
            .enumerate()
            .all(|(i, &c)| c == BinExt::ZERO || slots.contains(&i))
    );
    arena.extend(residual.0.map(|x| x.0));
    for i in slots {
        arena.extend(coeffs[i].0.map(|x| x.0));
    }
    // The native batch has the first segment pad at slot 55, then
    // exactly two fresh pad slots per round. Zero coefficients may
    // disappear from the sparse representation.
    for _ in 4..ordinal {
        power *= lambda;
    }
    let mut batch_coeffs = vec![BinExt::ZERO; mask_base + 2 * n];
    for &(slot, coeff) in &batch_query.terms {
        assert!(slot == 55 || slot >= 59);
        batch_coeffs[slot] = power * coeff;
    }
    for (j, (&r, &msg)) in rhos.iter().zip(&batch.rounds).enumerate() {
        arena.extend(r.0.map(|x| x.0));
        arena.push(0);
        let at = mask_base + 2 * j;
        for v in [msg[0], msg[1], batch_coeffs[at], batch_coeffs[at + 1]] {
            arena.extend(v.0.map(|x| x.0));
        }
    }
    let tail = arena.len();
    for v in [
        batch.value,
        weight,
        batch_coeffs[55],
        power * batch_query.value,
    ] {
        arena.extend(v.0.map(|x| x.0));
    }
    // Entry binds ten τ coordinates in the first three squeeze blocks.
    // Each later challenge starts a fresh block after its message.
    let tau_words: Vec<_> = tape.squeezed[..3].iter().flatten().copied().collect();
    let ext = |ws: &[u64]| BinExt(core::array::from_fn(|i| GF2_64(ws[i])));
    let tau: Vec<_> = tau_words.chunks_exact(5).map(ext).collect();
    let outer: Vec<_> = tape.squeezed[3..13].iter().map(|w| ext(w)).collect();
    let gamma = ext(&tape.squeezed[13]);
    let inner: Vec<_> = tape.squeezed[14..25].iter().map(|w| ext(w)).collect();

    // Derive public factors without reading any returned slot or residual.
    let at = |x: &[BinExt], i: usize| {
        x.iter().enumerate().fold(BinExt::ONE, |prod, (j, &xj)| {
            prod * (xj ^ BinExt::from_bit((i >> j) & 1 == 0))
        })
    };
    let gate =
        (0..64 * sys.num_rows()).fold(BinExt::ZERO, |sum, i| sum ^ at(&tau, i) * at(&outer, i));
    let wiring = WordSystemWiringOracle::new(sys);
    let constants = WordSystemConstOracle::new(sys);
    let mut wire = BinExt::ZERO;
    let mut constant = BinExt::ZERO;
    let mut factor = BinExt::ONE;
    for side in 0..3 {
        let mut point = outer.clone();
        point.extend([BinExt::from_bit(side == 1), BinExt::from_bit(side == 2)]);
        constant ^= factor * constants.eval(&point);
        wire ^= factor * wiring.eval(&[inner.as_slice(), &point].concat());
        factor *= gamma;
    }
    for x in [gate, wire, constant, gamma] {
        arena.extend(x.0.map(|x| x.0));
    }

    // Compare the selected five equations in their original positions.
    let mut full = vec![BinExt::ZERO; mask_base + 2 * n];
    let mut scalar = BinExt::ZERO;
    let mut pow = BinExt::ONE;
    let mut others = BinExt::ZERO;
    for (i, q) in queries.iter().enumerate() {
        if i < 4 || i == ordinal {
            scalar ^= pow * q.value;
        } else {
            others ^= pow * q.value;
            assert!(q.terms.iter().all(|&(s, _)| s >= 59 && s < mask_base));
        }
        for &(slot, c) in &q.terms {
            full[slot] ^= pow * c;
        }
        pow *= lambda;
    }
    if let Some((reserved, bank)) = native {
        assert_eq!(bank.value ^ others, scalar);
        let terms: std::collections::HashMap<_, _> = bank.terms.iter().copied().collect();
        assert_eq!(terms.len(), bank.terms.len());
        for i in (0..59).chain(mask_base..full.len()) {
            let mut c = full[i];
            for j in 0..5 {
                let word = reserved.bank_word_index(5 * i + j);
                assert_eq!(terms.get(&word).copied().unwrap_or(BinExt::ZERO), c);
                c = c.mul_y();
            }
        }
    }
    for slot in [30, 31, 32, 55, 56, 57, 58] {
        arena.extend(full[slot].0.map(|x| x.0));
    }
    arena.extend(scalar.0.map(|x| x.0));
    for (draws, degree, base) in [(&outer, 3, 0), (&inner, 2, 33)] {
        for (j, rho) in draws.iter().enumerate() {
            arena.extend(rho.0.map(|x| x.0));
            arena.push(0);
            let first = base + j * degree;
            arena.extend_from_within(2 + 5 * first..2 + 5 * (first + degree));
            for c in &full[first..first + degree] {
                arena.extend(c.0.map(|x| x.0));
            }
        }
    }

    arena.extend(initial.0.map(|x| x.0));
    arena.push(0);
    let execute = |a| {
        program
            .execute(0, n as u64, ordinal as u64, 10000, [0; 4], a)
            .unwrap()
            .statement
            .outcome
    };
    assert_eq!(execute(arena.clone()), SemOutcome::Ok);
    if native.is_some() {
        eprintln!(
            "fp entry bank: {} of {} mask slots checked against PCS, {} prior queries",
            59 + 2 * n,
            full.len(),
            ordinal
        );
        return;
    }
    // Every native coefficient, including the seven overlaps and
    // the total residual, must affect the emitted relation.
    let mut probes = Vec::new();
    for i in 0..n {
        probes.extend([338 + 26 * i + 16, 338 + 26 * i + 21]);
    }
    probes.extend((0..7).map(|i| tail + 40 + 5 * i));
    for i in 0..10 {
        let start = tail + 80 + 36 * i + 21;
        probes.extend([start, start + 5, start + 10]);
    }
    for i in 0..11 {
        let start = tail + 440 + 26 * i + 16;
        probes.extend([start, start + 5]);
    }
    assert_eq!(probes.len(), full.len());
    probes.extend([
        152,
        157,
        277,
        282,
        287,
        292,
        298,
        303,
        308,
        313,
        318,
        323,
        328,
        333,
        338,
        344,
        349,
        tail,
        tail + 5,
        tail + 10,
        tail + 15,
        tail + 20,
        tail + 25,
        tail + 30,
        tail + 35,
        tail + 75,
        tail + 80,
        tail + 440,
    ]);
    for word in probes {
        let mut changed = arena.clone();
        changed[word] ^= 1;
        assert_eq!(execute(changed), SemOutcome::Trap, "changed word {word}");
    }
}
