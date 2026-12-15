//! Differential test for the Lean bank product component using the actual
//! SemVM entry WordSystems. The standalone run supplies one fold challenge
//! after the product seal. A full child draws it only after ClaimBatch.

use crate::sem_vm::{SemOutcome, SemVmProgram};
use crate::simd_jit::CompiledWordWitness;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::{duplex::with_duplex_tap, rng::XofRng};
use dsig_slab::hidden::{Coprocessor, run_coprocessor_prover, run_coprocessor_verifier};
use dsig_slab::word_ops::{WordAndCo, WordSystem};
use dsig_slab::{Bits, Layout};

#[test]
fn entry_product_matches_native_sparse_bank() {
    let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
        "../artifacts/sem_vm/fp_bank_entry_product.sembook"
    ))
    .unwrap();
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
        assert_eq!((shape.sends, shape.products), (56, 1));
        let mut rng = XofRng::from_seed([9; 32]);
        let pads: Vec<_> = (0..shape.slots())
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        let mut t = BinTranscript::new(b"fp-bank-entry-product");
        let start = t.pending_len();
        t.absorb_word(b"run", 0);
        let (proof, _, expected) =
            run_coprocessor_prover(&co, &bits, 0, &pads, &mut rng, &mut t.clone()).unwrap();
        let ((queries, lambda), tape) = with_duplex_tap(|| {
            let (_, queries) = run_coprocessor_verifier(&co, &layout, &proof, 0, &mut t).unwrap();
            (queries, t.challenge_ext())
        });
        assert_eq!(queries, expected);
        assert_eq!(queries.len(), 4);
        let mut arena = tape.absorbed[start..].to_vec();
        assert_eq!(arena.len(), 297);
        arena.push(0);
        let seal = tape.squeezed[tape.squeezed.len() - 2];
        arena.extend_from_slice(&seal[..5]);
        arena.extend(lambda.0.map(|x| x.0));

        // Use the native sparse terms directly, without reconstructing
        // the prover's multiplication formula in the test oracle.
        let mut residual = BinExt::ZERO;
        let mut coeffs = vec![BinExt::ZERO; shape.slots()];
        let mut power = lambda * lambda;
        for q in &queries[2..] {
            residual ^= q.value * power;
            for &(slot, coeff) in &q.terms {
                coeffs[slot] ^= coeff * power;
            }
            power *= lambda;
        }
        let slots = [30, 31, 56, 57, 58];
        assert_eq!(
            coeffs.iter().filter(|&&c| c != BinExt::ZERO).count(),
            slots.len()
        );
        arena.extend(residual.0.map(|x| x.0));
        for i in slots {
            arena.extend(coeffs[i].0.map(|x| x.0));
        }
        let execute = |a| {
            program
                .execute(0, 0, 0, 10000, [0; 4], a)
                .unwrap()
                .statement
                .outcome
        };
        assert_eq!(execute(arena.clone()), SemOutcome::Ok);
        for word in [
            152, 157, 282, 287, 292, 298, 303, 308, 313, 318, 323, 328, 333,
        ] {
            let mut changed = arena.clone();
            changed[word] ^= 1;
            assert_eq!(execute(changed), SemOutcome::Trap, "changed word {word}");
        }
    }
}
