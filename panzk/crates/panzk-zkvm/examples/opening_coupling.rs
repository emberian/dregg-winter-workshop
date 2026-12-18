//! Locate the first whole-receipt boundary left by the fixed-tape repair.
//! The two-tape fiber system is an explicit mask-reuse control.

use dsig_binfield::{
    BinExt, BinZkProfile, GF2_64 as F,
    clmul::{gf64_mul_add_slice, gf64_scale_slice},
    pcs::uniform::UniformPlan,
};
use dsig_field::duplex::{DUPLEX_RATE, DuplexTap, with_duplex_tap};
use dsig_slab::zk::{ZkSlabOpening, ZkUniformOpening};
use panzk_zkvm::sem_vm::{HashSpongeKind::Keccak256, SemOutcome, SemVmProgram, SemHidingPolicy, SemProveOptions};

fn root_words(root: &[u8; 48]) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(root[8 * i..8 * i + 8].try_into().unwrap()))
}

fn root_offset(tap: &DuplexTap, root: &[u8; 48]) -> usize {
    tap.absorbed
        .windows(6)
        .position(|words| words == root_words(root))
        .expect("commitment root absent from actual verifier tape")
}

fn first_difference<T: PartialEq>(left: &[T], right: &[T]) -> usize {
    left.iter()
        .zip(right)
        .position(|(a, b)| a != b)
        .expect("distinct real proofs had an identical view")
}

fn sampled_fibers(plan: &UniformPlan, opening: &ZkUniformOpening, tape: &DuplexTap) -> Vec<usize> {
    let params = &plan.params;
    let count = (params.queries + 1).div_ceil(DUPLEX_RATE);
    let calls = &tape.calls[tape.calls.len() - count..];
    assert!(calls[0].is_squeeze && calls[0].blk_len == 1);
    assert!(
        calls[1..]
            .iter()
            .all(|call| call.is_squeeze && call.blk_len == 0)
    );
    assert_eq!(tape.absorbed.last(), Some(&opening.pcs.pow_nonce));
    let mut drawn = tape.squeezed[tape.squeezed.len() - count..]
        .iter()
        .flatten();
    assert_eq!(*drawn.next().unwrap() & ((1 << params.pow_bits) - 1), 0);
    let bits = params.word_vars + params.log_inv_rate - plan.f0();
    let mut fibers = drawn
        .take(params.queries)
        .map(|&word| word as usize & ((1 << bits) - 1))
        .collect::<Vec<_>>();
    assert_eq!(fibers.len(), params.queries);
    fibers.sort_unstable();
    fibers.dedup();
    fibers
}

fn fiber(plan: &UniformPlan, address: usize) -> Vec<F> {
    let space = plan.params.subspaces(plan.params.word_vars);
    let mut out = vec![F::ONE];
    for bit in 0..plan.row_bits() {
        let x = space.point(plan.f0() + bit, address >> bit);
        let len = out.len();
        for i in 0..len {
            let product = out[i] * x;
            out.push(product);
            out[i] ^= product;
        }
    }
    out
}

fn rank(rows: &mut [Vec<F>], columns: usize) -> usize {
    let mut found = 0;
    for column in 0..columns {
        if found == rows.len() {
            break;
        }
        let Some(next) = (found..rows.len()).find(|&i| rows[i][column] != F::ZERO) else {
            continue;
        };
        rows.swap(found, next);
        let inv = rows[found][column].inverse();
        gf64_scale_slice(&mut rows[found][column..], inv);
        let (before, tail) = rows.split_at_mut(found);
        let (pivot, after) = tail.split_first_mut().unwrap();
        for row in before.iter_mut().chain(after) {
            let coefficient = row[column];
            if coefficient != F::ZERO {
                gf64_mul_add_slice(&mut row[column..], &pivot[column..], coefficient);
            }
        }
        found += 1;
    }
    found
}

fn probe(profile: BinZkProfile) {
    let book =
        SemVmProgram::from_lean_book_bytes(include_bytes!("../tests/sem_payment/payment.sembook"))
            .unwrap()
            .with_hash_kind(Keccak256);
    let prior = Keccak256.hash64([0x4452475041590001, 100, 0, 0, 17, 19, 23, 29]);
    let run = |private_bit| {
        book.execute(
            0,
            17,
            0,
            2,
            prior,
            vec![100, 0, 0, 0, 17, 19, 23, 29, private_bit, 0],
        )
        .unwrap()
    };
    let [a, b] = [run(0), run(1)];
    assert_eq!(a.statement.outcome, SemOutcome::Ok);
    assert_eq!(a.statement, b.statement);
    assert_ne!(a.arena_words, b.arena_words);

    let mut proofs = Vec::new();
    let mut tapes = Vec::new();
    for exec in [&a, &b] {
        let proof = book.prove(exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), [0; 32])).unwrap();
        let (_, tape) = with_duplex_tap(|| book.verify(&a.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain)).unwrap());
        proofs.push(proof);
        tapes.push(tape);
    }
    assert_eq!(proofs[0].trace_shape, proofs[1].trace_shape);
    let [ZkSlabOpening::Uniform(left), ZkSlabOpening::Uniform(right)] =
        [&proofs[0].opening, &proofs[1].opening];
    assert_ne!(left.commitment.root, right.commitment.root);
    assert_ne!(proofs[0].to_bytes(), proofs[1].to_bytes());

    let offsets = [
        root_offset(&tapes[0], &left.commitment.root),
        root_offset(&tapes[1], &right.commitment.root),
    ];
    assert_eq!(offsets[0], offsets[1]);
    let first_absorb = first_difference(&tapes[0].absorbed, &tapes[1].absorbed);
    assert!((offsets[0]..offsets[0] + 6).contains(&first_absorb));
    let first_squeeze = first_difference(&tapes[0].squeezed, &tapes[1].squeezed);
    assert_eq!(tapes[0].squeezed.len(), tapes[1].squeezed.len());
    let changed_squeezes = tapes[0]
        .squeezed
        .iter()
        .zip(&tapes[1].squeezed)
        .filter(|(a, b)| a != b)
        .count();

    let recipe = book
        .zk_successor(&a.statement, &proofs[0].trace_shape, profile)
        .unwrap();
    let reserved = recipe.placement();
    let plan = recipe.opening();
    let layout = reserved.logical();
    let mut logical_delta = vec![0; layout.words()];
    let arena = &mut logical_delta[layout.word_range(layout.id("arena").unwrap())];
    for (out, (&x, &y)) in arena
        .iter_mut()
        .zip(a.arena_words.iter().zip(&b.arena_words))
    {
        *out = x ^ y;
    }
    let mut committed_delta = vec![0; reserved.committed_words()];
    reserved
        .fill_committed_table(
            &logical_delta,
            &vec![BinExt::ZERO; recipe.masks()],
            &mut committed_delta,
        )
        .unwrap();
    let changed: Vec<_> = committed_delta
        .iter()
        .enumerate()
        .filter_map(|(i, &word)| (word != 0).then_some(i))
        .collect();
    assert_eq!(changed.len(), 1);
    let word = changed[0];
    assert!(!plan.is_uniform(word));
    let row_width = 1 << plan.row_bits();
    let row_start = word / row_width * row_width;
    assert!(
        reserved
            .bank_ranges()
            .iter()
            .all(|r| { r.end <= row_start || r.start >= row_start + row_width })
    );

    let mut both = sampled_fibers(plan, left, &tapes[0]);
    both.extend(sampled_fibers(plan, right, &tapes[1]));
    both.sort_unstable();
    both.dedup();
    let pads = 1 << plan.pad_bits;
    let mut equations = both
        .iter()
        .map(|&address| {
            let mut row = fiber(plan, address);
            row.swap(pads, word % row_width);
            row.truncate(pads + 1);
            row
        })
        .collect::<Vec<_>>();
    let augmented = rank(&mut equations, pads + 1);
    assert_eq!(
        augmented,
        pads + 1,
        "reused pad direction repaired both tapes"
    );

    println!(
        "{profile:?} complete bytes={:?} first_absorbed={first_absorb} root_offset={} first_squeeze={first_squeeze} changed_squeezes={changed_squeezes}/{} immutable_word={word} shared_fibers={} augmented_rank={augmented}",
        proofs
            .iter()
            .map(|p| p.to_bytes().len())
            .collect::<Vec<_>>(),
        offsets[0],
        tapes[0].squeezed.len(),
        both.len(),
    );
}

fn main() {
    let profile = if std::env::args().any(|arg| arg == "--qrom148") {
        BinZkProfile::Qrom148
    } else {
        BinZkProfile::Everyday80
    };
    probe(profile);
}
