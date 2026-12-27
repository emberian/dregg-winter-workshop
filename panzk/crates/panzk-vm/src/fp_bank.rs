//! Differential test for the Lean bank product component over the SemVM
//! entry WordSystems, each proved alone by one `WordAndCo` run. The
//! single-region fixture appends ClaimBatch immediately after that run, then
//! draws the bank folding challenge. The rows of the circuit without a product
//! are not in the outer sum-check; the inner one has them at a point of their
//! own. (A SemVM child proves its entry rows as region 0 of its regions batch;
//! `fp_ragged` follows that run.)

use crate::fixed_point_recursion::lean_ties::tie;
use crate::sem_vm::{SemOutcome, SemVmProgram};
use crate::simd_jit::CompiledWordWitness;
use dsig_binfield::{BinExt, BinTranscript, GF2_64, zk_masks::SparseQuery};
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
use dsig_slab::claim_batch::ClaimBatchProof;

#[test]
fn entry_product_matches_native_sparse_bank() {
    for artifact in [
        include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_arenahash_plain.sementry").as_slice(),
        include_bytes!("../../panzk-zkvm/artifacts/sem_vm/entry_retword_plain.sementry").as_slice(),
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
        );
    }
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
) {
    let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../../panzk-zkvm/artifacts/sem_vm/fp_bank_entry_product.sembook"
    ))
    .unwrap();
    let n = rhos.len();
    // `WordAndCo` takes the rows without a product out of the outer sum-check.
    let (prod, lin) = sys.split_linear();
    let outer_rounds = 6 + prod.transparent_row_vars();
    let inner_rounds = sys.transparent_segment_vars();
    let lin_vars = if lin.num_rows() == 0 { 0 } else { 6 + lin.transparent_row_vars() };
    // The slots of the finals, of the segment's value and of the product's three pads.
    let finals = 3 * outer_rounds;
    let sends = finals + 3 + 2 * inner_rounds + 1;
    let (value, slots_end) = (sends - 1, sends + 3);
    assert_eq!(mask_base, slots_end);
    let ordinal = queries.len() - 1;
    let batch_query = &queries[ordinal];
    let mut arena = tape.absorbed[start..start + tie("entry_run_words")].to_vec();
    arena.resize(arena.len().next_multiple_of(2), 0);
    let seal_at = arena.len();
    // A draw starts a fresh squeeze block after a message; draws with no message between them share
    // blocks: tau, then the linear rows' point with gamma.
    let tau_blocks = (5 * outer_rounds).div_ceil(17);
    let gamma_at = tau_blocks + outer_rounds;
    let inner_at = gamma_at + (5 * (lin_vars + 1)).div_ceil(17);
    let seal = tape.squeezed[inner_at + inner_rounds];
    arena.extend_from_slice(&seal[..5]);
    arena.extend(lambda.0.map(|x| x.0));

    // Use the native sparse terms directly, without reconstructing
    // the prover's multiplication formula in the test oracle.
    let mut residual = BinExt::ZERO;
    let mut coeffs = vec![BinExt::ZERO; slots_end];
    let mut power = lambda * lambda;
    for q in &queries[2..4] {
        residual ^= q.value * power;
        for &(slot, coeff) in &q.terms {
            coeffs[slot] ^= coeff * power;
        }
        power *= lambda;
    }
    let slots = [finals, finals + 1, sends, sends + 1, sends + 2];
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
    let rows_at = arena.len();
    // The native batch has the first segment pad at slot `value`, then
    // exactly two fresh pad slots per round. Zero coefficients may
    // disappear from the sparse representation.
    for _ in 4..ordinal {
        power *= lambda;
    }
    let mut batch_coeffs = vec![BinExt::ZERO; mask_base + 2 * n];
    for &(slot, coeff) in &batch_query.terms {
        assert!(slot == value || slot >= slots_end);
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
        batch_coeffs[value],
        power * batch_query.value,
    ] {
        arena.extend(v.0.map(|x| x.0));
    }
    let ext = |ws: &[u64]| BinExt(core::array::from_fn(|i| GF2_64(ws[i])));
    let packed = |from: usize, count: usize| -> Vec<BinExt> {
        let words: Vec<_> = tape.squeezed[from..from + (5 * count).div_ceil(17)].iter().flatten().copied().collect();
        words.chunks_exact(5).take(count).map(ext).collect()
    };
    let tau = packed(0, outer_rounds);
    let outer: Vec<_> = tape.squeezed[tau_blocks..gamma_at].iter().map(|w| ext(w)).collect();
    let mut tau_lin = packed(gamma_at, lin_vars + 1);
    let gamma = tau_lin.pop().unwrap();
    let inner: Vec<_> = tape.squeezed[inner_at..inner_at + inner_rounds].iter().map(|w| ext(w)).collect();

    // Derive public factors without reading any returned slot or residual.
    let gate = tau.iter().zip(&outer).fold(BinExt::ONE, |v, (&x, &y)| v * (BinExt::ONE ^ x ^ y));
    let mut wire = BinExt::ZERO;
    let mut constant = BinExt::ZERO;
    let mut factor = BinExt::ONE;
    // The sides of the rows with a product at the outer point, then those of the linear rows at theirs.
    for (rows, at) in [(&prod, &outer), (&lin, &tau_lin)] {
        if rows.num_rows() == 0 {
            continue;
        }
        let wiring = WordSystemWiringOracle::new(rows);
        let constants = WordSystemConstOracle::new(rows);
        for side in 0..3 {
            let mut point = at.clone();
            point.extend([BinExt::from_bit(side == 1), BinExt::from_bit(side == 2)]);
            constant ^= factor * constants.eval(&point);
            wire ^= factor * wiring.eval(&[inner.as_slice(), &point].concat());
            factor *= gamma;
        }
    }
    for x in [gate, wire, constant, gamma] {
        arena.extend(x.0.map(|x| x.0));
    }

    // Compare the selected five equations in their original positions.
    let mut full = vec![BinExt::ZERO; mask_base + 2 * n];
    let mut scalar = BinExt::ZERO;
    let mut pow = BinExt::ONE;
    for (i, q) in queries.iter().enumerate() {
        if i < 4 || i == ordinal {
            scalar ^= pow * q.value;
        } else {
            assert!(q.terms.iter().all(|&(s, _)| s >= slots_end && s < mask_base));
        }
        for &(slot, c) in &q.terms {
            full[slot] ^= pow * c;
        }
        pow *= lambda;
    }
    for slot in [finals, finals + 1, finals + 2, value, sends, sends + 1, sends + 2] {
        arena.extend(full[slot].0.map(|x| x.0));
    }
    arena.extend(scalar.0.map(|x| x.0));
    for (draws, degree, base) in [(&outer, 3, 0), (&inner, 2, finals + 3)] {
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
    // Every native coefficient, including the seven overlaps and
    // the total residual, must affect the emitted relation.
    let mut probes = Vec::new();
    for i in 0..n {
        probes.extend([rows_at + 26 * i + 16, rows_at + 26 * i + 21]);
    }
    probes.extend((0..7).map(|i| tail + 40 + 5 * i));
    for i in 0..outer_rounds {
        let start = tail + 80 + 36 * i + 21;
        probes.extend([start, start + 5, start + 10]);
    }
    let inner_rows = tail + 80 + 36 * outer_rounds;
    for i in 0..inner_rounds {
        let start = inner_rows + 26 * i + 16;
        probes.extend([start, start + 5]);
    }
    assert_eq!(probes.len(), full.len());
    probes.extend([
        2 + 5 * finals,
        2 + 5 * (finals + 1),
        2 + 5 * value,
        2 + 5 * sends,
        2 + 5 * (sends + 1),
        2 + 5 * (sends + 2),
        seal_at,
        seal_at + 5,
        seal_at + 10,
        seal_at + 15,
        seal_at + 20,
        seal_at + 25,
        seal_at + 30,
        seal_at + 35,
        rows_at,
        rows_at + 6,
        rows_at + 11,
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
        inner_rows,
    ]);
    for word in probes {
        let mut changed = arena.clone();
        changed[word] ^= 1;
        assert_eq!(execute(changed), SemOutcome::Trap, "changed word {word}");
    }
}
