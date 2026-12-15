//! Experimental address-free sibling tape for a merged child BinPcs opening.
//! Draws must come from the checked transcript. Only the test's prover computes
//! the tape from the original opening. No proof-format or verifier change here.

use dsig_binfield::pcs::uniform::UniformPlan;
use dsig_binfield::pcs::{self, BoundStatement, OpenedCounts, OpeningEncoding, WordClaim};
use dsig_binfield::{BinDigest, BinExt, BinPcsParams, BinTarget, BinTranscript, GF2_64};
use dsig_field::duplex::{DUPLEX_RATE, with_duplex_tap};
use dsig_field::rng::SplitMix64;

#[derive(Debug, PartialEq)]
struct Tape {
    stages: Vec<std::ops::Range<usize>>,
    capacity: usize,
}

// For k distinct leaves and I internal nodes with descendants in the query set,
// I+k-1 edges connect the occupied nodes, so 2I-(I+k-1) siblings are missing.
// Each successive query adds the parent path below its fork with its predecessor.
// A shifted query equal to its predecessor adds no leaf or parent.
fn schedule(heights: &[usize], draws: &[usize]) -> Option<Tape> {
    let &height = heights.first()?;
    if draws.is_empty()
        || height >= usize::BITS as usize
        || heights.windows(2).any(|p| p[0] <= p[1])
    {
        return None;
    }
    let mut q = draws.to_vec();
    q.sort_unstable();
    if *q.last()? >> height != 0 {
        return None;
    }
    let forks: Vec<_> = q
        .windows(2)
        .map(|p| (usize::BITS - (p[0] ^ p[1]).leading_zeros()) as usize)
        .collect();
    let mut start = 0;
    let mut stages = vec![];
    let mut capacity: usize = 0;
    for &h in heights {
        let mut parents = h;
        let mut extra_leaves = 0;
        let shift = height - h;
        for &fork in &forks {
            if fork > shift {
                parents += fork - shift - 1;
                extra_leaves += 1;
            }
        }
        let end = start + (parents - extra_leaves);
        stages.push(start..end);
        start = end;
        // At depth j from the root at most min(2^j, draws) parents
        // are occupied. The last level has at least as many leaves as
        // parents, cancelling the last summand (except for height zero).
        let max_sibs = if h == 0 {
            0
        } else {
            1 + (0..h - 1).map(|j| draws.len().min(1 << j)).sum::<usize>()
        };
        capacity += max_sibs;
    }
    Some(Tape { stages, capacity })
}

impl Tape {
    // Compact transport has no padding. A fixed-shape host can instead supply
    // exactly capacity digests with canonical zero slack after the last stage.
    fn parse<'a>(&self, data: &'a [BinDigest], padded: bool) -> Option<Vec<&'a [BinDigest]>> {
        let used = self.stages.last()?.end;
        if data.len() != (if padded { self.capacity } else { used })
            || data.get(used..)?.iter().flatten().any(|&b| b != 0)
        {
            return None;
        }
        self.stages.iter().map(|r| data.get(r.clone())).collect()
    }
}

fn check_counts(p: &BinPcsParams, draws: &[usize]) -> Tape {
    assert_eq!(p.encoding, OpeningEncoding::Merged);
    assert_eq!(draws.len(), p.queries);
    let tape = schedule(&p.stage_leaf_bits(), draws).unwrap();
    let counts = OpenedCounts::of_queries(p, draws);
    assert_eq!(counts.len(), tape.stages.len());
    for (count, range) in counts.iter().zip(&tape.stages) {
        assert_eq!(count.siblings, range.len());
    }
    assert!(tape.stages.last().unwrap().end <= tape.capacity);
    tape
}

#[test]
fn all_small_trees() {
    use dsig_binfield::BinMerkleTree;
    for height in 0..=4 {
        let n = 1 << height;
        let tree = BinMerkleTree::new(0, vec![[0; 48]; n]);
        let mut maxima = vec![0; n + 1];
        for set in 1..1usize << n {
            let q: Vec<_> = (0..n).filter(|i| set & (1 << i) != 0).collect();
            let actual = tree.open(&q).len();
            let tape = schedule(&[height], &q).unwrap();
            assert_eq!(actual, tape.stages[0].len());
            maxima[q.len()] = maxima[q.len()].max(actual);
        }
        for k in 1..=n {
            assert_eq!(
                schedule(&[height], &vec![0; k]).unwrap().capacity,
                *maxima[..=k].iter().max().unwrap()
            );
        }
    }
    assert!(schedule(&[2], &[]).is_none());
    assert!(schedule(&[2], &[4]).is_none());
    assert!(schedule(&[2, 3], &[0]).is_none());
}

#[test]
fn repeated_draws_and_later_stage_collapses() {
    let mut rng = SplitMix64::new(1111);
    let mut tested = 0;
    for n in 19..=36 {
        let Ok(plan) = UniformPlan::for_slab_128(n, BinTarget::Qrom148) else {
            continue;
        };
        let p = &plan.params;
        let h = p.stage_leaf_bits()[0];
        let mask = (1 << h) - 1;
        let all_equal = check_counts(p, &vec![mask; p.queries]);
        assert_eq!(
            all_equal.stages.last().unwrap().end,
            p.stage_leaf_bits().iter().sum::<usize>()
        );
        for bits in [1, h / 2, h] {
            for _ in 0..10 {
                let draws: Vec<_> = (0..p.queries)
                    .map(|_| (rng.next_u64() as usize) & ((1 << bits) - 1))
                    .collect();
                check_counts(p, &draws);
            }
        }
        tested += usize::from(p.fold_schedule.len() > 1);
    }
    assert!(tested > 0);
}

#[test]
fn bound_uniform_child() {
    let mut rng = SplitMix64::new(42);
    let plan = UniformPlan::for_slab_128(22, BinTarget::Qrom148).unwrap();
    let p = &plan.params;
    let table: Vec<_> = (0..1 << p.word_vars).map(|_| rng.next_u64()).collect();
    let code: Vec<_> = (0..table.len())
        .map(|i| table[plan.table_index(i)])
        .collect();
    let (comm, state) = pcs::commit(p, &code);
    let point: Vec<_> = (0..p.bit_vars)
        .map(|_| BinExt::from_bytes(&std::array::from_fn(|_| rng.next_u64() as u8)))
        .collect();
    let claims = [(
        point.clone(),
        dsig_binfield::poly::mle_eval_bits(&table, &point),
    )];
    let i = (0..table.len()).find(|&i| !plan.is_uniform(i)).unwrap();
    let words = WordClaim {
        terms: vec![(i, BinExt::ONE)],
        value: BinExt::from_gf64(GF2_64(table[i])),
    };
    let mut t = BinTranscript::new(b"child-sibling-tape");
    let bound = BoundStatement::bind_with(p, &comm, &mut t, b"params", b"root", |_| {}, |_| {});
    let (mut proof, coins) = plan
        .open_bound_with_coins(&bound, &state, &claims, Some(&words), &mut t.clone())
        .unwrap();
    let verify = |pf: &dsig_binfield::BinPcsProof| {
        plan.verify_bound(&bound, &comm, &claims, Some(&words), pf, &mut t.clone())
    };
    let (res, tap) = with_duplex_tap(|| verify(&proof));
    res.unwrap();
    // The last absorption is the proof nonce, followed by the grind
    // word and exactly p.queries index draws, independent of opening data.
    let blocks = (1 + p.queries).div_ceil(DUPLEX_RATE);
    let mask = (1 << p.stage_leaf_bits()[0]) - 1;
    let draws: Vec<_> = tap.squeezed[tap.squeezed.len() - blocks..]
        .iter()
        .flatten()
        .skip(1)
        .take(p.queries)
        .map(|&v| v as usize & mask)
        .collect();
    let mut unique = draws.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(unique, coins.queries);
    let tape = check_counts(p, &draws);
    let mut data: Vec<_> = proof
        .openings
        .iter_mut()
        .flat_map(|o| std::mem::take(&mut o.siblings))
        .collect();
    eprintln!(
        "Qrom148 n={} q={} stages={:?} tape={:?} used={}",
        p.bit_vars,
        p.queries,
        p.stage_leaf_bits(),
        tape,
        data.len()
    );
    assert!(tape.parse(&data[..data.len() - 1], false).is_none());
    let mut extra = data.clone();
    extra.push([0; 48]);
    assert!(tape.parse(&extra, false).is_none());
    let fill = |pf: &mut dsig_binfield::BinPcsProof, parts: Vec<&[BinDigest]>| {
        assert_eq!(pf.openings.len(), parts.len());
        for (op, part) in pf.openings.iter_mut().zip(parts) {
            op.siblings = part.to_vec();
        }
    };
    fill(&mut proof, tape.parse(&data, false).unwrap());
    verify(&proof).unwrap();
    assert!(data.len() < tape.capacity);
    data.resize(tape.capacity, [0; 48]);
    fill(&mut proof, tape.parse(&data, true).unwrap());
    verify(&proof).unwrap();
    data.last_mut().unwrap()[0] ^= 1;
    assert!(tape.parse(&data, true).is_none());
    data.last_mut().unwrap()[0] ^= 1;
    data[0][0] ^= 1;
    fill(&mut proof, tape.parse(&data, true).unwrap());
    assert!(verify(&proof).is_err());
}
