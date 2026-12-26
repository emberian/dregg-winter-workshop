// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

fn transcript() -> BinTranscript {
    BinTranscript::new(b"hotwire test")
}

fn opened(table: &Bits<'_>, claims: &[Claim]) -> bool {
    claims.iter().all(|(z, y)| mle_eval_bits(table.words, z) == *y)
}

#[test]
fn regional_windows_match_dense_sum() {
    let mut t = transcript();
    for m in 0..=5 {
        let z = t.challenge_exts(m);
        let size = 1 << m;
        let all = eq_table(&z);
        for start in 0..size {
            for n in 0..=size - start {
                let point = t.challenge_exts(vars(n));
                let expected = all[start..start + n]
                    .iter()
                    .zip(eq_table(&point))
                    .map(|(&a, b)| a * b)
                    .sum::<F>();
                assert_eq!(window(&point, &z, start, n), expected);
            }
        }
    }
}

#[test]
fn shuffled_cycle_reads_cover_public_steps() {
    let mut rng = transcript();
    for steps in [1usize, 5, 8, 65] {
        let active = vec![steps / 3, 0, steps - steps / 3];
        let l = Layout::new(&[("p", 6 + vars(steps)), ("s", 7 + vars(steps + 1))]).unwrap();
        let state = |j: usize| [100 + j as u64, 19 * (j as u64 + 1)];
        let link = CycleLink::new(
            &l,
            SegId(0),
            SegId(1),
            steps,
            active.clone(),
            state(0).to_vec(),
            state(steps).to_vec(),
        )
        .unwrap();
        let mut words = vec![0u64; l.words()];
        let schedule: Vec<_> = (0..steps).rev().collect();
        for (slot, &j) in words[l.word_range(SegId(0))].iter_mut().zip(&schedule) {
            *slot = link.encode(j).unwrap();
        }
        for (j, row) in words[l.word_range(SegId(1))]
            .chunks_exact_mut(2)
            .take(steps + 1)
            .enumerate()
        {
            row.copy_from_slice(&state(j));
        }
        let mut reads = Vec::new();
        let mut start = 0;
        for (region, &n) in active.iter().enumerate() {
            for after in [false, true] {
                let columns = if after { vec![1, 0] } else { vec![1] };
                let mut data = vec![0; columns.len() << vars(n)];
                for (g, &j) in schedule[start..start + n].iter().enumerate() {
                    for (b, &col) in columns.iter().enumerate() {
                        data[g * columns.len() + b] = state(j + usize::from(after))[col];
                    }
                }
                let z = rng.challenge_exts(6 + vars(data.len()));
                let value = mle_eval_bits(&data, &z);
                reads.push(VirtualRead {
                    region,
                    after,
                    columns,
                    claim: (z, value),
                });
            }
            start += n;
        }
        let table = Bits {
            layout: &l,
            words: &words,
        };
        let mut tx = transcript();
        let (mut proof, claims) = link.prove(&table, &reads, &mut tx).unwrap();
        let mut rx = transcript();
        assert_eq!(link.verify(&l, &reads, &proof, &mut rx).unwrap(), claims);
        assert_eq!(tx.challenge_ext(), rx.challenge_ext());
        assert!(opened(&table, &claims));
        proof.state[0][0] += ONE;
        assert!(
            !link
                .verify(&l, &reads, &proof, &mut transcript())
                .is_ok_and(|c| opened(&table, &c))
        );
        proof.state[0][0] += ONE;
        reads.last_mut().unwrap().claim.1 += ONE;
        assert!(link.verify(&l, &reads, &proof, &mut transcript()).is_err());
        assert!(link.encode(steps).is_err());
    }
}

#[test]
fn parity_and_mirror_reject_missing_or_duplicate_pointers() {
    let l = Layout::new(&[("p", 8), ("s", 8)]).unwrap();
    let new = |t| CycleLink::new(&l, SegId(0), SegId(1), t, vec![1, 2], vec![0], vec![0]);
    assert!(new(2).is_err());
    let link = new(3).unwrap();
    for (p, good) in [
        ([2, 1, 4, 0], true),
        ([2, 1, 1, 0], false),
        ([2, 1, 8, 0], false),
        // Parity alone still sees [0,1,2] in each of the next two cases.
        ([3, 0, 4, 0], false),
        ([7, 2, 2, 0], false),
        ([2, 1, 4, 7], true),
    ] {
        let mut words = vec![0; l.words()];
        words[l.word_range(SegId(0))].copy_from_slice(&p);
        let table = Bits {
            layout: &l,
            words: &words,
        };
        let (proof, _) = link.prove(&table, &[], &mut transcript()).unwrap();
        let accepted = link
            .verify(&l, &[], &proof, &mut transcript())
            .is_ok_and(|c| opened(&table, &c));
        assert_eq!(accepted, good);
    }
}

#[test]
fn carries_match_dense_words_and_lookahead_guards_the_last_word() {
    let mut t = transcript();
    for widths in [vec![2, 2], vec![1, 2, 3], vec![3, 1, 2]] {
        let bits = widths.iter().sum();
        let r = t.challenge_exts(bits);
        let eq = eq_table(&r);
        for a in 0..eq.len() {
            let live = eq.len() - a;
            let port = BlockPort::new(8 * a as u64, live, 0, &widths).unwrap();
            for i in 0..live {
                let matrices = port.digits.shifted(i, &r);
                let inputs: Vec<_> = matrices
                    .forms
                    .iter()
                    .map(|form| form.packed(port.indicators()))
                    .collect();
                let walk = port.shifted(i, &r).unwrap();
                assert_eq!(walk, matrices.body.combine(&inputs));
                assert_eq!(walk, eq[a + i]);
            }
            assert_eq!(port.shifted(live, &r), Ok(ZERO));
            assert!(BlockPort::new(8 * a as u64, live + 1, 0, &widths).is_err());
        }
    }
    let r = t.challenge_exts(4);
    let batch = MemBatch {
        base: 0x1030,
        cells: vec![(0, 1); 3],
    };
    let port = batch.block_port(0x1000, &[2, 2]).unwrap();
    assert_eq!(port.shifted(2, &r), Ok(eq_at_index(&r, 8)));
    assert!(BlockPort::new(14 * 8, 3, 0, &[2, 2]).is_err());
    assert!(BlockPort::new(7, 2, 0, &[2, 2]).is_err());
    assert!(BlockPort::new(8, 2, 16, &[2, 2]).is_err());
}

#[test]
fn one_base_supports_straddling_and_keccak_offsets() {
    let l = Layout::new(&[("bases", 8)]).unwrap();
    let widths = vec![2, 1, 3];
    let lengths = vec![2, 25, 3];
    let base = [3usize, 7, 61];
    let link = BlockLink::new(&l, SegId(0), widths.clone(), lengths.clone()).unwrap();
    let mut words = vec![0; l.words()];
    for (i, &a) in base.iter().enumerate() {
        let port = BlockPort::new(8 * a as u64, lengths[i], 0, &widths).unwrap();
        assert_eq!(port.indicators().len(), 1);
        words[l.word_range(SegId(0)).start + i] = port.indicators()[0];
    }
    let mut t = transcript();
    let z = t.challenge_exts(7);
    let y = mle_eval_bits(&[7 * 8, 61 * 8], &z);
    let mut reads = vec![BlockRead::Bases {
        start: 1,
        count: 2,
        claim: (z, y),
    }];
    for offset in [0, 1, 2, 9, 24, 25] {
        let address = t.challenge_exts(6);
        let point = t.challenge_exts(2);
        let value = base
            .iter()
            .enumerate()
            .filter(|(i, _)| lengths[*i] > offset)
            .map(|(i, a)| eq_at_index(&point, i) * eq_at_index(&address, *a + offset))
            .sum();
        reads.push(BlockRead::Shifted {
            offset,
            address,
            claim: (point, value),
        });
    }
    let table = Bits {
        layout: &l,
        words: &words,
    };
    let (mut proof, claims) = link.prove(&table, &reads, &mut transcript()).unwrap();
    assert_eq!(link.verify(&l, &reads, &proof, &mut transcript()).unwrap(), claims);
    assert_eq!(claims.len(), 1);
    assert!(opened(&table, &claims));
    proof.bits[0] += ONE;
    assert!(
        !link
            .verify(&l, &reads, &proof, &mut transcript())
            .is_ok_and(|c| opened(&table, &c))
    );
    // Build a malformed witness without going through the honest port constructor.
    for bad in [
        0,
        link.digits.encode(63).unwrap()[0],
        link.digits.encode(61).unwrap()[0] | 1,
    ] {
        words[l.word_range(SegId(0)).start + 2] = bad;
        let table = Bits {
            layout: &l,
            words: &words,
        };
        let (proof, _) = link.prove(&table, &[], &mut transcript()).unwrap();
        assert!(link.verify(&l, &[], &proof, &mut transcript()).is_err());
    }
}

#[test]
fn tiers_and_continue_flags_bind_the_final_step() {
    let l = Layout::new(&[("p", 8), ("s", 9)]).unwrap();
    let link = CycleLink::new(&l, SegId(0), SegId(1), 4, vec![1, 1, 0, 2], vec![0], vec![0]).unwrap();
    assert!(link.clone().with_tiers(vec![0, 2, 0, 2]).is_err());
    assert!(link.clone().with_tiers(vec![0, 1, 2]).is_err());
    let link = link.with_tiers(vec![0, 0, 1, 2]).unwrap();
    let mut t = transcript();
    let flags: Vec<_> = [vec![1], vec![1], vec![0], vec![0, 1]]
        .iter()
        .enumerate()
        .map(|(k, raw)| {
            let z = t.challenge_exts(6 + vars(raw.len()));
            let y = mle_eval_bits(raw, &z);
            (k, (z, y))
        })
        .collect();
    for (cycles, good) in [([1, 0, 3, 2], true), ([2, 0, 3, 1], false), ([1, 0, 2, 3], false)] {
        let mut words = vec![0; l.words()];
        words[l.word_range(SegId(0))].copy_from_slice(&cycles.map(|j| link.encode(j).unwrap()));
        let table = Bits {
            layout: &l,
            words: &words,
        };
        let (proof, _) = link.prove_with_flags(&table, &[], &flags, &mut transcript()).unwrap();
        let accepted = link
            .verify_with_flags(&l, &[], &flags, &proof, &mut transcript())
            .is_ok_and(|c| opened(&table, &c));
        assert_eq!(accepted, good);
    }
    let one = Layout::new(&[("p", 6), ("s", 7)]).unwrap();
    let link = CycleLink::new(&one, SegId(0), SegId(1), 1, vec![1], vec![0], vec![0])
        .unwrap()
        .with_tiers(vec![2])
        .unwrap();
    let mut words = vec![0; one.words()];
    words[one.word_range(SegId(0)).start] = link.encode(0).unwrap();
    let table = Bits {
        layout: &one,
        words: &words,
    };
    for y in [ZERO, ONE] {
        let flags = [(0, (vec![ZERO; 6], y))];
        let (proof, _) = link.prove_with_flags(&table, &[], &flags, &mut transcript()).unwrap();
        let accepted = link
            .verify_with_flags(&one, &[], &flags, &proof, &mut transcript())
            .is_ok_and(|c| opened(&table, &c));
        assert_eq!(accepted, y == ZERO);
    }
}
