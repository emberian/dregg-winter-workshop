//! Public fixed-coin measurement. See docs/notes/guest-privacy.md.
//! `cargo run --locked -p panzk-zkvm --example guest_privacy`.
//! Two PCS openings of a synthetic table in the pay1 registration.
//! Neither opening is a SemVM receipt.
use dsig_binfield::{
    BinExt, BinTarget, BinTranscript, GF2_64 as F,
    clmul::{gf64_mul_add_slice, gf64_scale_slice},
    pcs::{
        BoundStatement, WordClaim,
        uniform::{UniformPlan, UniformShiftSolver},
    },
    poly::mle_eval_bits,
};
use dsig_slab::zk::resolve_uniform_plan;
use panzk_zkvm::sem_vm::{HashSpongeKind::Keccak256, SemOutcome, SemVmProgram};
use std::collections::BTreeSet;

// Evaluate each table row at the high coordinates, then apply the low
// butterfly. Compare every symbol to the emitted, verified stage-0 fiber.
fn equation(plan: &UniformPlan, table: &[u64], o: usize, fiber: &[F]) -> Vec<F> {
    let f = plan.f0();
    let sub = plan.params.subspaces(plan.params.word_vars);
    let mut eq = vec![F::ONE];
    for t in 0..plan.row_bits() {
        let y = sub.point(f + t, o >> t);
        let n = eq.len();
        for j in 0..n {
            let b = eq[j] * y;
            eq.push(b);
            eq[j] ^= b;
        }
    }
    let mut values = table
        .chunks_exact(eq.len())
        .map(|row| eq.iter().zip(row).fold(F::ZERO, |a, (&x, &w)| a ^ x * F(w)))
        .collect::<Vec<_>>();
    assert_eq!(values.len(), plan.rows());
    for i in (0..f).rev() {
        let stride = 1 << i;
        for (k, block) in values.chunks_exact_mut(2 * stride).enumerate() {
            let x = sub.twiddle(i, (o << (f - 1 - i)) + k);
            for j in 0..stride {
                let d = block[j] ^ block[j + stride];
                block[j] ^= x * d;
                block[j + stride] = block[j] ^ d;
            }
        }
    }
    assert_eq!(values, fiber);
    eq
}

// Incremental elimination of [pad | logical delta | remaining columns].
// Prefixes include repeats so the replay control tests actual dependence.
#[derive(Default)]
struct Basis {
    pivots: Vec<Option<Vec<F>>>,
}

impl Basis {
    fn add(&mut self, mut row: Vec<F>) {
        self.pivots.resize_with(row.len(), || None);
        for i in 0..row.len() {
            let x = row[i];
            if x == F::ZERO {
                continue;
            }
            if let Some(src) = &self.pivots[i] {
                gf64_mul_add_slice(&mut row[i..], &src[i..], x);
            } else {
                gf64_scale_slice(&mut row[i..], x.inverse());
                self.pivots[i] = Some(row);
                return;
            }
        }
    }
    fn rank(&self, end: usize) -> usize {
        self.pivots[..end].iter().flatten().count()
    }
}

fn main() {
    let raw = include_bytes!("../tests/sem_payment/payment.sembook");
    let program = SemVmProgram::from_lean_book_bytes(raw)
        .unwrap()
        .with_hash_kind(Keccak256);
    let before = Keccak256.hash64([0x4452475041590001, 100, 0, 0, 17, 19, 23, 29]);
    let exec = program
        .execute(0, 17, 0, 2, before, vec![100, 0, 0, 0, 17, 19, 23, 29])
        .unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    let layout = program.zk_layout(&exec).unwrap();
    let cop = program
        .zk_mask_slots(&exec)
        .unwrap()
        .iter()
        .map(|m| m.slots)
        .sum();
    let (plan, reserved) = resolve_uniform_plan(&layout, cop, BinTarget::Qrom148, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain)).unwrap();
    let width = 1 << plan.row_bits();
    let pads = 1 << plan.pad_bits;
    let slots = reserved.bank_words() / 5;
    assert_eq!(
        (plan.params.bit_vars, plan.params.queries, slots, pads),
        (21, 188, 643, 256)
    );

    // Locate an actual logical column of a row without any bank limbs.
    // This is a placement test, not a pair of accepted executions.
    let mut logical = vec![0; layout.words()];
    let mut table = vec![0; reserved.committed_words()];
    let mut selected = None;
    for i in 0..logical.len() {
        logical[i] = 1;
        table.fill(0);
        let placed =
            reserved.fill_committed_table(&logical, &vec![BinExt::ZERO; slots], &mut table);
        logical[i] = 0;
        if placed.is_err() {
            continue;
        }
        let nz: Vec<_> = (0..table.len()).filter(|&j| table[j] != 0).collect();
        if let &[j] = nz.as_slice() {
            if j / width > reserved.bank_word_index(slots * 5 - 1) / width && !plan.is_uniform(j) {
                selected = Some((i, j));
                break;
            }
        }
    }
    let (i, j) = selected.expect("isolated logical word");
    println!(
        "rows={} width={width} pads={pads} logical={i} row={} column={}",
        plan.rows(),
        j / width,
        j % width
    );
    let mut fixture = BinTranscript::new(b"guest-privacy/fixture");
    logical[i] = 1;
    let bank = fixture.challenge_exts(slots);
    reserved
        .fill_committed_table(&logical, &bank, &mut table)
        .unwrap();
    for (k, word) in table.iter_mut().enumerate() {
        if plan.is_uniform(k) {
            *word = fixture.challenge_gf64().0;
        }
    }
    let commit = |table: &[u64]| {
        let mut uniform = table
            .iter()
            .enumerate()
            .filter(|(k, _)| plan.is_uniform(*k))
            .map(|(_, w)| *w);
        let pair = plan.commit(table, || uniform.next().unwrap());
        assert!(uniform.next().is_none());
        pair
    };
    let (commitment, state) = commit(&table);
    let z = fixture.challenge_exts(plan.params.bit_vars);
    let val = mle_eval_bits(&table, &z);
    let claims = [(z, val)];
    // One synthetic folded WordClaim in native bank position and limb order.
    let weights = fixture.challenge_exts(slots);
    let mut wc = WordClaim {
        terms: Vec::new(),
        value: BinExt::ZERO,
    };
    for (s, mut c) in weights.into_iter().enumerate() {
        wc.value ^= c * bank[s];
        for l in 0..5 {
            wc.terms.push((reserved.bank_word_index(5 * s + l), c));
            c = c.mul_y();
        }
    }
    let open = |context: &[u8]| {
        let transcript = |root| {
            let mut t = BinTranscript::new(context);
            let bound = BoundStatement::bind_with(
                &plan.params,
                root,
                &mut t,
                b"plan",
                b"root",
                |_| {},
                |_| {},
            );
            (bound, t)
        };
        let (bound, mut t) = transcript(&commitment);
        let tape = t.clone();
        let (proof, coins) = plan
            .open_bound_with_coins(&bound, &state, &claims, Some(&wc), &mut t)
            .unwrap();
        let (bound, mut t) = transcript(&commitment);
        plan.verify_bound(&bound, &commitment, &claims, Some(&wc), &proof, &mut t)
            .unwrap();
        // Positive control. Change exactly the placed logical bit. Solve for
        // a simultaneous correction of fibers, first fold and early messages.
        // Replay on the ORIGINAL post-root tape, as in dsig-slab zk.rs.
        let solver = UniformShiftSolver::new(&plan, &claims, Some(&wc), &coins).unwrap();
        let mut delta = vec![0; table.len()];
        delta[j] = 1;
        let shift = solver.explain_shift(&delta).unwrap();
        let mut other = table.clone();
        for k in 0..table.len() {
            assert!(plan.is_uniform(k) || shift[k] == 0);
            other[k] ^= delta[k] ^ shift[k];
        }
        assert_eq!(mle_eval_bits(&other, &claims[0].0), val);
        let (new_root, new_state) = commit(&other);
        assert_ne!(new_root.root, commitment.root);
        let (new_bound, _) = transcript(&new_root);
        let (mut other_proof, other_coins) = plan
            .open_bound_with_coins(
                &new_bound,
                &new_state,
                &claims,
                Some(&wc),
                &mut tape.clone(),
            )
            .unwrap();
        plan.verify_bound(
            &new_bound,
            &new_root,
            &claims,
            Some(&wc),
            &other_proof,
            &mut tape.clone(),
        )
        .unwrap();
        assert_eq!(other_coins, coins);
        // Only stage zero has a different tree.
        assert_ne!(other_proof.openings[0].siblings, proof.openings[0].siblings);
        other_proof.openings[0]
            .siblings
            .clone_from(&proof.openings[0].siblings);
        assert_eq!(other_proof, proof);
        let fibers = &proof.openings[0].base_fibers;
        assert_eq!(fibers.len(), coins.queries.len() * plan.rows());
        coins
            .queries
            .iter()
            .zip(fibers.chunks_exact(plan.rows()))
            .map(|(&o, fiber)| {
                let mut row = equation(&plan, &table, o, fiber);
                row.swap(pads, j % width);
                (o, row)
            })
            .collect::<Vec<_>>()
    };
    let a = open(b"guest-privacy/A");
    let b = open(b"guest-privacy/B");
    let mut basis = Basis::default();
    let mut indices = BTreeSet::new();
    for (label, batch) in [("A", &a), ("replay A", &a), ("then B", &b)] {
        let mut single = Basis::default();
        for (o, row) in batch {
            single.add(row.clone());
            basis.add(row.clone());
            indices.insert(*o);
            let n = indices.len();
            assert_eq!(basis.rank(width), n.min(width));
            assert_eq!(basis.rank(pads), n.min(pads));
            assert_eq!(basis.rank(pads + 1), n.min(pads + 1));
        }
        assert_eq!(single.rank(pads), batch.len());
        println!(
            "{label}: own={} union={} pad={} augmented={} full={}",
            batch.len(),
            indices.len(),
            basis.rank(pads),
            basis.rank(pads + 1),
            basis.rank(width)
        );
    }
    assert!(indices.len() > pads);
}
