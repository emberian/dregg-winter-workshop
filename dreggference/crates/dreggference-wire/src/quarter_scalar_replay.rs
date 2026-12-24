//! Real Quarter claims at the scalar boundary. No binding root or PCS.
use super::{Relation, Schedule, tests::fixture};
use dsig_binfield::{BinExt as E, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_slab::{
    claim_batch::{Term, prove_claim_batch_hidden, verify_claim_batch_hidden},
    hidden::{Coprocessor, run_coprocessor_prover, run_coprocessor_verifier},
    slab::Bits,
};

#[path = "../../../../dsig-v2/crates/dsig-slab/tests/no_y_masks/controls.rs"]
mod controls;

#[test]
fn quarter_scalar_replay() {
    let relation = Relation::load(Schedule::Quarter);
    for (fee, withdrawal) in [(0, 0), (5, 895)] {
        let (public, _, trace) = fixture(fee, withdrawal).build_quarter_trace().unwrap();
        relation
            .circuit
            .check_witness(&public.public_words(), &trace)
            .unwrap();
        let (plan, keccak, statement) = relation.plan(&public);
        assert_eq!(plan.layout.committed_data_bits(), 6176 * 64);
        let mut rng = XofRng::from_seed([23; 32]);
        let data = relation
            .circuit
            .fill_table_words(&plan, &trace, &statement, &mut rng)
            .unwrap();
        let bits = Bits {
            layout: &plan.layout,
            words: &data,
        };
        let mut prover = BinTranscript::new(b"Quarter/no-y/fixed-coins");
        prover.absorb_small(b"statement", &statement);
        let mut verifier = prover.clone();
        let mut bank = BinTranscript::new(b"Quarter/no-y/bank").challenge_exts(572);
        let mut base = 40;
        let mut claims = Vec::new();
        let mut queries = Vec::new();
        macro_rules! run {
            ($i:expr, $co:expr) => {{
                let co = &$co;
                for t in [&mut prover, &mut verifier] {
                    t.absorb_word(b"dsig-spine/zk/coprocessor", $i);
                }
                let end = base + co.hidden_shape(&plan.layout).slots();
                let (proof, hidden, sparse) = run_coprocessor_prover(
                    co,
                    &bits,
                    base,
                    &bank[base..end],
                    &mut rng,
                    &mut prover,
                )
                .unwrap();
                let checked =
                    run_coprocessor_verifier(co, &plan.layout, &proof, base, &mut verifier)
                        .unwrap();
                assert_eq!(checked.0, hidden);
                assert_eq!(checked.1, sparse);
                claims.extend(hidden);
                queries.extend(sparse);
                base = end;
            }};
        }
        run!(0, plan.word_co);
        run!(1, plan.wiring);
        run!(2, keccak);
        assert_eq!(base, 572);
        assert_eq!(queries.len(), 26);
        assert!(claims.len() >= 3);
        assert_eq!(
            prover.clone().challenge_ext(),
            verifier.clone().challenge_ext()
        );

        // Move the last eight controls out of the bank region to force
        // nonzero differences in clear batch messages on the same witness.
        let view = plan
            .layout
            .place_with_reserved(20, &[(200, 56), (8192, 8)], 5 * 572, 1)
            .unwrap();
        assert_eq!(view.bank_ranges(), &[0..200, 256..2916]);
        let mut table = vec![0; view.committed_words()];
        view.fill_committed_table(&data, &bank, &mut table).unwrap();
        for i in (200..256).chain(8192..8200) {
            table[i] = rng.next_u64();
        }
        let prove = |table: &[u64], bank: &[E]| {
            prove_claim_batch_hidden(&view, table, &claims, 0, &bank[..40], &mut prover.clone())
                .unwrap()
        };
        let (proof, point, query) = prove(&table, &bank);
        let (eval, checked) =
            verify_claim_batch_hidden(&view, &claims, 0, &proof, &mut verifier).unwrap();
        assert_eq!(eval, (point.clone(), proof.value));
        assert_eq!(checked, query);
        queries.push(query.unwrap());
        let check_bank = |words: &[u64]| {
            for q in &queries {
                let mut actual = E::ZERO;
                for &(slot, c) in &q.terms {
                    for limb in 0..5 {
                        let at = view.bank_word_index(5 * slot + limb);
                        actual ^= (c * E::basis(64 * limb)).mul_gf64(GF2_64(words[at]));
                    }
                }
                assert_eq!(actual, q.value);
            }
        };
        check_bank(&table);
        let eval = Term::eq(E::ONE, &point);
        assert_eq!(eval.eval(&table), proof.value);
        table[8192] ^= 1;
        let compensate = |table: &mut [u64]| {
            let shift = controls::compensate(&point, eval.eval(table) ^ proof.value);
            for (w, d) in table[200..256].iter_mut().zip(shift) {
                *w ^= d;
            }
            assert_eq!(eval.eval(table), proof.value);
        };
        compensate(&mut table);
        let old = bank[..40].to_vec();
        for i in 0..20 {
            let (temp, _, _) = prove(&table, &bank);
            assert_eq!(&temp.rounds[..i], &proof.rounds[..i]);
            for k in 0..2 {
                bank[2 * i + k] ^= temp.rounds[i][k] ^ proof.rounds[i][k];
            }
        }
        assert_ne!(&bank[..40], &old);
        view.fill_committed_table(&data, &bank, &mut table).unwrap();
        compensate(&mut table);
        assert_eq!(prove(&table, &bank), (proof, point, checked));
        check_bank(&table);
        eprintln!(
            "Quarter fee={fee}: {} hidden claims, {} bank queries",
            claims.len(),
            queries.len()
        );
    }
}
