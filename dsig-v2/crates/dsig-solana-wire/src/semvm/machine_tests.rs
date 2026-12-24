// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::keccak::HostKeccak256;
use crate::semvm::graph::{E, ONE, ZERO, add, mul};
use crate::semvm::key::{Check, conjugates, dual_y, plans};

fn rng() -> dsig_field::rng::XofRng {
    dsig_field::rng::XofRng::from_seed([7; 32])
}

/// A key whose program is `ops`, and a check under it whose transcript is done and has drawn `draws`. Its opening is of one query and one
/// fold, on words that are zero where `draws` or `absorbed` has none.
fn machine(ops: &[u16], draws: &[u64], absorbed: &[u64]) -> (alloc::vec::Vec<u64>, alloc::vec::Vec<u64>) {
    let padded = |w: &[u64], n: usize| -> alloc::vec::Vec<u64> { w.iter().copied().chain(core::iter::repeat(0)).take(w.len().max(n)).collect() };
    let (draws, absorbed) = (padded(draws, 2 * LIMBS), padded(absorbed, 8));
    let mut key = alloc::vec![0u64; k::LEN];
    (key[k::MAGIC], key[k::ABSORBED], key[k::DRAWS], key[k::REGS]) = (KEY_MAGIC, absorbed.len() as u64, draws.len() as u64, 200);
    (key[k::HEADER], key[k::STATEMENT_LEN], key[k::ROOT]) = (8, 4, 4);
    (key[k::DOMAIN], key[k::STAGES], key[k::QUERIES], key[k::STAGE_VARS]) = (2, 1, 1, 1);
    let mut table = |at: usize, words: alloc::vec::Vec<u64>| {
        key[at] = key.len() as u64;
        key.extend(words);
    };
    table(k::OPS, ops.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(k::FROB_X, conjugates());
    table(k::FROB_Y, dual_y());
    table(k::HEADER_AT, alloc::vec![0; 8]);
    table(k::STEPS, alloc::vec![1; 3]);
    table(k::FOLDS, alloc::vec![0]);
    key[k::OPS + 1] = ops.len() as u64;
    let n = state_words(&key).unwrap();
    let mut check = alloc::vec![0u64; n];
    (check[c::MAGIC], check[c::PHASE], check[c::PROOF]) = (CHECK_MAGIC, PROGRAM, absorbed.len() as u64);
    (check[c::AT + TAKEN], check[c::AT + DRAWN]) = (absorbed.len() as u64, draws.len() as u64);
    check[c::LEN..c::LEN + draws.len()].copy_from_slice(&draws);
    check.extend(absorbed);
    (key, check)
}

fn made(key: &[u64], check: &mut [u64]) -> E {
    match checks(&HostKeccak256, key, &[], check).unwrap()[..] {
        [Check::Made(x)] => x.map(from_tower),
        ref other => panic!("{other:?}"),
    }
}

/// `sum_k bit_k(x) alpha^k`: the ring switch's map, which takes the basis of the field over `F_2` to the powers of `alpha`.
fn phi(alpha: &E, x: &E) -> E {
    let (mut out, mut p) = (ZERO, ONE);
    for k in 0..64 * LIMBS {
        if x[k / 64] >> (k % 64) & 1 == 1 {
            out = add(&out, &p);
        }
        p = mul(&p, alpha);
    }
    out
}

/// The ring switch's weight is `sum_w eq(r, w) phi(eq(z, w))` over the cube, and its sum `sum_u X^u phi(s_u)`: what the machine makes
/// of either, in pieces of any size, is what the definitions say.
#[test]
fn the_ring_switch_is_its_definition() {
    let mut rng = rng();
    let value = |rng: &mut dsig_field::rng::XofRng| -> E { core::array::from_fn(|_| rng.next_u64()) };
    for n in [1usize, 4, 7] {
        // Drawn: alpha, z, r.
        let draws: alloc::vec::Vec<E> = (0..1 + 2 * n).map(|_| value(&mut rng)).collect();
        let words: alloc::vec::Vec<u64> = draws.iter().flat_map(|x| x.to_vec()).collect();
        let mut ops = alloc::vec::Vec::new();
        (0..1 + 2 * n).for_each(|i| ops.extend([op::DRAWN as u16 | 1 << 8, i as u16, (LIMBS * i) as u16]));
        ops.extend([op::FROB as u16 | (n as u16) << 8, 150, 0]);
        ops.extend((1..=2 * n).map(|i| i as u16));
        ops.push(op::END as u16);
        let (alpha, z, r) = (&draws[0], &draws[1..1 + n], &draws[1 + n..]);
        let eq = |p: &[E], w: usize| p.iter().enumerate().fold(ONE, |e, (t, x)| mul(&e, &if w >> t & 1 == 1 { *x } else { add(x, &ONE) }));
        let want = (0..1usize << n).fold(ZERO, |s, w| add(&s, &mul(&eq(r, w), &phi(alpha, &eq(z, w)))));
        let (key, mut check) = machine(&ops, &words, &[]);
        assert_eq!(made(&key, &mut check), want, "{n} variables");
        // The same in calls of any size: the pieces are what the whole is.
        for budget in [700_000, 2_000_000] {
            let (key, mut check) = machine(&ops, &words, &[]);
            // The program ends in the openings, which wait for the proof.
            while check[c::PHASE] == PROGRAM {
                assert_eq!(crank(&HostKeccak256, &key, &[], &mut check, budget, 0), Ok(false));
            }
            let at = c::LEN + words.len() + LIMBS * 150;
            let got: E = core::array::from_fn(|i| from_tower(check[at + i]));
            assert_eq!(got, want, "{n} variables, calls of {budget}");
        }
    }
    // The sum: 64 absorbed values, and alpha.
    let lanes: alloc::vec::Vec<E> = (0..64).map(|_| value(&mut rng)).collect();
    let alpha = value(&mut rng);
    let absorbed: alloc::vec::Vec<u64> = lanes.iter().flat_map(|x| x.to_vec()).collect();
    let ops = [op::DRAWN as u16 | 1 << 8, 0, 0, op::RING as u16, 150, 0, 0, op::END as u16];
    let (key, mut check) = machine(&ops, &alpha, &absorbed);
    let want = lanes.iter().enumerate().fold(ZERO, |s, (u, x)| add(&s, &mul(&[1 << u, 0, 0], &phi(&alpha, x))));
    assert_eq!(made(&key, &mut check), want);
}

/// The sums over ports' words by powers of a value, however the words are cut and however many calls it takes, are their definition.
#[test]
fn sums_over_runs_of_words_are_their_definition() {
    let mut rng = rng();
    let ports: [&[u64]; 3] = [&[6, 4, 4, 4, 4, 9, 10, 11, 12, 21, 22, 23, 24], &[6, 21, 22, 23, 24, 0, 1, 2, 3, 13, 14, 15, 16], &[7, 13, 14, 15, 16, 30, 2, 31, 4, 9, 10, 11, 12]];
    let whole: alloc::vec::Vec<u64> = (0..32).chain([5]).collect();
    // Ports of one word each, the first: there is no sum over words after it.
    let firsts: [&[u64]; 3] = [&[6], &[21], &[7]];
    for (ports, before, vars, coordinates) in
        [(&ports[..], 1, 5usize, 2usize), (&ports[1..2], 1, 5, 0), (&ports[..2], 0, 6, 1), (&[&whole[..]][..], 0, 5, 0), (&firsts[..], 1, 5, 2)]
    {
        // Drawn: beta, x, r.
        let draws: alloc::vec::Vec<E> = (0..1 + vars + coordinates).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
        let words: alloc::vec::Vec<u64> = draws.iter().flat_map(|x| x.to_vec()).collect();
        let (beta, x, r) = (&draws[0], &draws[1..1 + vars], &draws[1 + vars..]);
        let eq = |p: &[E], w: usize| p.iter().enumerate().fold(ONE, |e, (t, x)| mul(&e, &if w >> t & 1 == 1 { *x } else { add(x, &ONE) }));
        let sum = |of: &dyn Fn(&[u64]) -> E| ports.iter().enumerate().fold(ZERO, |s, (p, w)| add(&s, &mul(&eq(r, p), &of(w))));
        let mut want = alloc::vec::Vec::new();
        if ports.iter().all(|w| w.len() > before) {
            want.push(sum(&|w| w[before..].iter().rev().fold(ZERO, |s, w| add(&mul(&s, beta), &eq(x, *w as usize)))));
        }
        if before == 1 {
            want.push(sum(&|w| eq(x, w[0] as usize)));
        }
        for (list, work, _) in plans(ports, before, vars as u32, coordinates as u32) {
            let dst = 12u16;
            assert!(dst as usize + want.len() + work as usize <= 200, "{work} values");
            // The list is after the program, which starts at the key's first unit.
            let ends = 3 * draws.len() + 7;
            let mut ops: alloc::vec::Vec<u16> = (0..draws.len()).flat_map(|i| [op::DRAWN as u16 | 1 << 8, i as u16, (LIMBS * i) as u16]).collect();
            ops.extend([op::RUNS as u16, dst, ends as u16, 1, 0, if coordinates == 0 { NONE } else { 1 + vars as u16 }, op::END as u16]);
            assert_eq!(ops.len(), ends);
            ops.extend(&list);
            for budget in [50_000, 100_000, 1_000_000] {
                let (key, mut check) = machine(&ops, &words, &[]);
                for _ in 0..100 {
                    if check[c::PHASE] != PROGRAM {
                        break;
                    }
                    assert_eq!(crank(&HostKeccak256, &key, &[], &mut check, budget, 0), Ok(false));
                }
                assert!(check[c::PHASE] > PROGRAM, "calls of {budget} do not get there");
                for (i, want) in want.iter().enumerate() {
                    let at = c::LEN + words.len() + LIMBS * (dst as usize + i);
                    let got: E = core::array::from_fn(|i| from_tower(check[at + i]));
                    assert_eq!(got, *want, "sum {i}, calls of {budget}");
                }
            }
        }
    }
}

/// A key whose numbers name what it does not have, or an opening the machine has no room for, is none; whatever the number is.
#[test]
fn a_key_that_names_what_it_does_not_have_is_none() {
    let (key, check) = machine(&[op::END as u16], &[], &[]);
    let end = key.len() as u64;
    let refused = |edits: &[(usize, u64)]| {
        let mut key = key.clone();
        edits.iter().for_each(|(at, x)| key[*at] = *x);
        assert_eq!(state_words(&key), None, "{edits:?}");
        assert_eq!(crank(&HostKeccak256, &key, &[], &mut check.clone(), 1_000_000, 8), Err(Refused::Key), "{edits:?}");
        assert!(!weighing(&key, &check));
    };
    for at in [k::HEADER_AT, k::OPS, k::FROB_X, k::FROB_Y, k::STEPS, k::FOLDS] {
        for x in [end, end + 1, 1 << 32, u64::MAX / 8, u64::MAX - 1, u64::MAX] {
            refused(&[(at, x)]);
        }
    }
    // Tables this key has none of: where they are is no matter until they have an entry.
    for (at, n) in [(k::TURNS, 1), (k::CONSTS, 1), (k::SCALARS, 1), (k::CONSTS, u64::MAX / 3 + 1)] {
        for x in [end, u64::MAX - 1, u64::MAX] {
            refused(&[(at, x), (at + 1, n)]);
        }
        refused(&[(at + 1, u64::MAX)]);
    }
    refused(&[(k::OPS + 1, u64::MAX)]);
    refused(&[(k::OPS + 1, 0)]);
    refused(&[(k::START, 1)]);
    for at in [k::HEADER, k::STATEMENT, k::STATEMENT_LEN, k::ROOT, k::REGS, k::DRAWS, k::DOMAIN, k::STAGES, k::QUERIES, k::FINAL_VARS, k::QUERY_DRAWS, k::FINAL_AT, k::START, k::STAGE_VARS, k::STAGE_ROOTS] {
        for x in [1 << 17, 1 << 32, u64::MAX - 2, u64::MAX] {
            refused(&[(at, x)]);
        }
    }
    // One more than there is room for, or one less than there must be.
    for (at, x) in [(k::STATEMENT_LEN, 3), (k::STATEMENT, 5), (k::ROOT, 5), (k::HEADER, 9), (k::STAGES, 0), (k::QUERIES, 0), (k::QUERY_DRAWS, 6), (k::FINAL_AT, 3), (k::STAGE_VARS, 0), (k::STAGE_VARS, 2), (k::STAGE_ROOTS, 5), (k::DOMAIN, 1), (k::FINAL_VARS, 1)] {
        refused(&[(at, x)]);
    }
    refused(&[(key[k::FOLDS] as usize, 1)]);
    refused(&[(key[k::FOLDS] as usize, u64::MAX)]);
    for n in 0..k::LEN {
        assert_eq!(state_words(&key[..n]), None);
        assert!(!weighing(&key[..n], &check));
    }
}

/// The units `u`, four a word.
fn packed_units(u: &[u16]) -> alloc::vec::Vec<u64> {
    u.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect()
}

/// The book of the entries `entries`.
fn book(entries: &[&[u16]]) -> alloc::vec::Vec<u64> {
    let ends = entries.iter().scan(0, |s, e| {
        *s += e.len() as u64;
        Some(*s)
    });
    [BOOK_MAGIC, entries.len() as u64, 0].into_iter().chain(ends).chain(packed_units(&entries.concat())).collect()
}

/// An operation that names a register, a constant, a unit or an entry of the book there is none of is refused, and nothing is read.
#[test]
fn an_operation_on_what_there_is_not_is_refused() {
    let o = |op: u8, n: u16| op as u16 | n << 8;
    let rows = book(&[&[0, 1, 2, 3, 4, 1, 200], &[0, 1, 2, 3, 4, 9, 0], &[0, 200, 1, 0], &[1 << 10, 0, 1, 200], &[0, 0, 9, 0], &[0, 1]]);
    // Each is followed by the program's end; what is after the bar is a list, which starts at the unit 7.
    let bar = 0xBAAA;
    let programs: &[&[u16]] = &[
        &[o(op::MUL, 0)],
        &[o(op::MUL, 0), 0, 200, 0],
        &[o(op::MUL, 0), 0, 0, NONE],
        &[o(op::MUL, 0), 0, 0, CONST],
        &[o(op::MUL, 0), 200, 0, 0],
        &[o(op::ADD, 0), 0, u16::MAX, 0],
        &[o(op::MUL_ADD, 0), 0, 0, 0, 200],
        &[o(op::SUM, 255), 0, 0, 0],
        &[o(op::SUM, 0), 1, 0, 1 | 1 << 8, 0, 200],
        &[o(op::SUM, 0), 1, 0, 255 | 255 << 8, 0],
        &[o(op::SUM, 0), 1 << 8, 0, 0, 0],
        &[o(op::DOT, 0), u16::MAX, 0],
        &[o(op::DOT, 1), 0, 0, 0, 200],
        &[o(op::SELECT, 200), 0, 0, 0],
        &[o(op::SELECT, 1), 0, 6, 0],
        &[o(op::WORD, 0), 0, 0],
        &[o(op::BITS, 64), 0, 0, 137],
        &[o(op::GATHER, 9), 0, 0, NONE, 0],
        &[o(op::PROD, 9), 0, 0, 0],
        &[o(op::PROD, 1), 0, 7 << 13 | 195, 0],
        &[o(op::LAY, 9), 0, 0, 1],
        &[o(op::LAY, 1), 0, CONST, 1],
        &[o(op::LAY, 1), 0, 199, 2],
        &[o(op::LAY, 1), 199, 0, 2],
        &[o(op::CALL, 3), 0, 0, 0, 0, 0],
        &[o(op::CALL, 0), 0, u16::MAX, 0, 0],
        &[o(op::RET, 0)],
        &[o(op::MOVE, 0), 0, 201, 0],
        &[o(op::COPY, 0), 0, 100, 0],
        &[o(op::TABLE, 17), 0, 1, 0],
        &[o(op::TABLE, 8), 0, 201, 0],
        &[o(op::HALVE, 0), 0, 101, 0],
        &[o(op::ROUNDS, 2), 0, 1, 0, 0, 0, 0],
        &[o(op::ROUNDS, 2), 0, u16::MAX, 0, 0, 0, 0],
        &[o(op::QUADS, 0), 0, 1, 200, 0, 0],
        &[o(op::HORNER, 0), 0, 201, 0, 0],
        &[o(op::SCALE, 0), 0, 1, 0, CONST],
        &[o(op::INNER, 0), 0, 2, 199, 0],
        &[o(op::FROB, 33), 0, 0],
        &[o(op::FROB, 32), 0, 0, 0],
        &[o(op::RING, 0), 0, 0, 0],
        &[o(op::INDEX, 4), 0, 9, u16::MAX, 0, 0],
        &[o(op::INDEX, 0), 0, 1, 7, 0, 190, bar, 10],
        &[o(op::INDEX, 200), 0, 1, 7, 0, 0, bar, 0],
        &[o(op::SELECTORS, 4), 0, 9, 7, 0, bar, 1, 0],
        &[o(op::SELECTORS, 4), 0, 1, 6, 0, bar, 5, 0],
        &[o(op::TILING, 8), 0, u16::MAX, 0, 0, 0],
        &[o(op::TILING, 8), 0, 7, 0, 0, 0, bar, 1, 1, 1, 1, 0, 0, 0, 0, 200],
        &[o(op::TILING, 8), 0, 7, 0, 0, 0, bar, 1, 90, 1, 90],
        &[o(op::RUNS, 0), 0, u16::MAX, 0, 0, NONE],
        &[o(op::RUNS, 0), 0, 7, 0, 0, NONE, bar, 1, 1, 1, 0, 0, 0, 90],
        &[o(op::RUNS, 0), 0, 7, 0, 0, NONE, bar, 1, 1, 1, 0, 0, 0, 1, 200],
        &[o(op::RUNS, 0), 0, 7, 0, 0, NONE, bar, 1, 1, 1, 1, 0, 0, 0, 200, 0],
        &[o(op::RUNS, 0), 0, 7, 0, 0, NONE, bar, 1, 1, 1, 0, 0, 1, 0, NONE, 0, 1 << 15 | 0x7fff],
        &[o(op::CONSTANTS, 0), 0, 0, 0, 0, 0, 0],
        &[o(op::CONSTANTS, 0), 0, 1, 0, 0, 0, 0],
        &[o(op::CONSTANTS, 0), 0, 6, 0, 0, 0, 0],
        &[o(op::CONSTANTS, 0), 0, 0, 0, 137, 0, 0],
        &[o(op::ROWS, 0), 0, 2, 0, 0, 0, 0, 0],
        &[o(op::ROWS, 0), 0, 3, 0, 0, 0, 0, 0],
        &[o(op::ROWS, 0), 0, 4, 0, 0, 0, 0, 0],
        &[o(op::ROWS, 0), 0, 5, 0, 0, 0, 0, 0],
        &[35],
    ];
    let run = |ops: &[u16], rows: &[u64]| {
        let (code, list) = ops.split_at(ops.iter().position(|u| *u == bar).unwrap_or(ops.len()));
        let (key, mut check) = machine(&[code, &[op::END as u16], list.get(1..).unwrap_or(&[])].concat(), &[], &[]);
        crank(&HostKeccak256, &key, rows, &mut check, 100_000_000, 0)
    };
    for ops in programs {
        assert_eq!(run(ops, &rows), Err(Refused::Key), "{ops:?}");
    }
    // The same operations on what there is.
    let sound: &[&[u16]] = &[
        &[o(op::MUL, 0), 199, 199, 0],
        &[o(op::SELECT, 1), 0, 7, 0, 199],
        &[o(op::BITS, 64), 0, 0, 136],
        &[o(op::LAY, 1), 198, 198, 2],
        &[o(op::INDEX, 0), 0, 1, 7, 0, 190, bar, 9],
        &[o(op::SELECTORS, 4), 0, 1, 6, 0, bar, 4, 0],
        &[o(op::TILING, 8), 0, 7, 0, 0, 0, bar, 1, 1, 1, 1, 0, 0, 0, 0, 199],
        &[o(op::RUNS, 0), 0, 7, 0, 0, NONE, bar, 1, 1, 1, 0, 0, 0, 1, 1],
    ];
    for ops in sound {
        assert_eq!(run(ops, &rows), Ok(false), "{ops:?}");
    }
    // The end of a book, its count or where its entries are, that is not in it.
    let constants = [o(op::CONSTANTS, 0), 0, 0, 0, 0, 0, 0];
    let of = |b: &[u64]| run(&constants, b);
    let whole = book(&[&[0, 1, 2, 3, 4, 1, 0]]);
    assert_eq!(of(&whole), Ok(false));
    (0..whole.len()).for_each(|n| assert_eq!(of(&whole[..n]), Err(Refused::Key), "{n} words"));
    for at in 0..4 {
        for x in [u64::MAX, u64::MAX - 2, 1 << 40, 8] {
            let mut b = whole.clone();
            b[at] = x;
            assert_eq!(of(&b), Err(Refused::Key), "word {at} is {x}");
        }
    }
}

/// Whatever the key, the program and the book are, a check ends, waits or is refused: nothing is read or written outside them.
#[test]
fn any_key_and_book_are_checked_or_refused() {
    let mut rng = rng();
    let mut ends = [0usize; 3];
    for _ in 0..4_000 {
        let mut pick = |n: u64| rng.next_u64() % n;
        let mut unit = || match pick(8) {
            0 => pick(1 << 16) as u16,
            1 => CONST + pick(6) as u16,
            2 => NONE,
            3 => 190 + pick(12) as u16,
            4 => pick(24) as u16,
            _ => pick(6) as u16,
        };
        let mut ops: alloc::vec::Vec<u16> = (0..60).map(|_| unit()).collect();
        let rows: alloc::vec::Vec<u16> = (0..40).map(|_| unit()).collect();
        // Operations where the program comes to them if those before are of these lengths.
        let mut at = 0;
        while at < 40 {
            let (kind, n) = (pick(35) as u16, [0, 1, 2, 3, 8, 255][pick(6) as usize]);
            ops[at] = kind | n << 8;
            at += [3, 4, 5, 6, 7, 8][pick(6) as usize];
        }
        let mut words = book(&[&rows[..13], &rows[13..]]);
        let (mut key, mut check) = machine(&ops, &[3; 24], &[5; 300]);
        (key[k::CONSTS + 1], key[k::SCALARS + 1]) = (4, 4);
        if pick(4) == 0 {
            let at = pick(k::LEN as u64) as usize;
            key[at] = [0, 1, 2, 7, 40, 64, key.len() as u64, u64::MAX - pick(4)][pick(8) as usize];
        }
        if pick(8) == 0 {
            let at = pick(words.len() as u64) as usize;
            words[at] = [0, 5, 1 << 20, u64::MAX - pick(4)][pick(4) as usize];
        }
        let budget = [60_000, 400_000, 4_000_000][pick(3) as usize];
        let mut last = Ok(false);
        for _ in 0..12 {
            last = crank(&HostKeccak256, &key, &words, &mut check, budget, 300);
            if last != Ok(false) {
                break;
            }
        }
        ends[match last {
            Err(Refused::Key) => 0,
            Err(_) => 1,
            Ok(_) => 2,
        }] += 1;
    }
    assert!(ends.iter().all(|n| *n > 40), "the keys tried end alike: {ends:?}");
}

/// A statement of fifteen words, the last of what the proof has: the rest of the thirty-two are the key's words after it, then zeros.
#[test]
fn a_short_statement_ends_where_the_key_says() {
    let statement: alloc::vec::Vec<u64> = (100..115).collect();
    for after in [0usize, 3] {
        let absorbed: alloc::vec::Vec<u64> = [&[9; 8][..], &statement, &[77; 3][..after]].concat();
        let (mut key, mut check) = machine(&[op::END as u16], &[], &absorbed);
        let at = key.len() as u64;
        (key[k::HEADER], key[k::HEADER_AT], key[k::STATEMENT], key[k::STATEMENT_LEN]) = (absorbed.len() as u64, at, 8, 15);
        key.extend((0..absorbed.len() as u64).map(|i| 1_000 + i));
        (check[c::PHASE], check[c::AT + TAKEN], check[c::AT + DRAWN]) = (FINAL, 0, 0);
        assert_eq!(crank(&HostKeccak256, &key, &[], &mut check, 1_000_000, u64::MAX), Ok(false));
        assert_eq!(crank(&HostKeccak256, &key, &[], &mut check, 1_000_000, u64::MAX), Ok(true));
        let want: alloc::vec::Vec<u64> = statement.iter().copied().chain((0..after as u64).map(|i| 1_023 + i)).chain([0; 32]).take(STATEMENT_WORDS).collect();
        assert_eq!(check[c::LEN..c::LEN + STATEMENT_WORDS], want);
    }
}

/// A key whose program is `ops` and whose transcript is `turns`, of proofs of `absorbed` words that draw six; its header is eight
/// words, the last four of them a proof's own.
fn keyed(ops: &[u16], turns: &[u64], absorbed: usize) -> alloc::vec::Vec<u64> {
    let mut key = alloc::vec![0u64; k::LEN];
    (key[k::MAGIC], key[k::ABSORBED], key[k::DRAWS], key[k::REGS]) = (KEY_MAGIC, absorbed as u64, 6, 200);
    (key[k::HEADER], key[k::STATEMENT_LEN], key[k::ROOT]) = (8, 4, 4);
    (key[k::DOMAIN], key[k::STAGES], key[k::QUERIES], key[k::STAGE_VARS]) = (2, 1, 1, 1);
    let mut table = |at: usize, words: alloc::vec::Vec<u64>| {
        key[at] = key.len() as u64;
        key.extend(words);
    };
    table(k::OPS, ops.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(k::FROB_X, conjugates());
    table(k::FROB_Y, dual_y());
    table(k::HEADER_AT, alloc::vec![0; 8]);
    table(k::STEPS, alloc::vec![1; 3]);
    table(k::FOLDS, alloc::vec![0]);
    table(k::TURNS, turns.to_vec());
    (key[k::OPS + 1], key[k::TURNS + 1]) = (ops.len() as u64, turns.len() as u64);
    key
}

/// Run the program of `key` over `proof` in calls of `budget`, one more word of the proof written before each call when `slowly`.
/// The check when the program is done, or why it is refused.
fn programmed(key: &[u64], proof: &[u64], budget: u64, slowly: bool) -> Result<alloc::vec::Vec<u64>, Refused> {
    let n = state_words(key).unwrap();
    let mut check = alloc::vec![0u64; n + proof.len()];
    (check[c::MAGIC], check[c::PHASE], check[c::PROOF]) = (CHECK_MAGIC, PROGRAM, proof.len() as u64);
    let mut there = if slowly { 8 } else { proof.len() };
    check[n..n + there].copy_from_slice(&proof[..there]);
    for _ in 0..10_000 {
        let mut m = Machine::new(&HostKeccak256, key, &[], &mut check, there as u64)?;
        (m.left, m.spent) = (budget, false);
        m.program()?;
        if check[c::PHASE] != PROGRAM {
            return Ok(check);
        }
        if there < proof.len() {
            check[n + there] = proof[there];
            there += 1;
        }
    }
    panic!("a program that does not end")
}

/// A turn that absorbs words the check lays draws what a turn draws that absorbs the same words of a proof: the proof's own words
/// of the turn, the key's word, and the values the program has ready, one of them computed from a drawn value and one a value the
/// turn itself absorbs before them. In calls of any size, and with the proof written a word at a time. A program that comes to
/// the turn without having laid is no key's.
#[test]
fn laid_words_are_absorbed_as_a_proofs_are() {
    let mut rng = rng();
    let mut next = || rng.next_u64();
    let (head, a, b, tail): ([u64; 8], E, E, [u64; 2]) = (core::array::from_fn(|_| next()), core::array::from_fn(|_| next()), core::array::from_fn(|_| next()), [next(), next()]);
    let word = 0x5eed_0000_0000_0002u64;
    let turn = |absorb: u64, draw: u64| absorb | draw << 16 | 1 << 32;
    let read = |o: u8, n: u16, dst: u16, at: u16| [o as u16 | n << 8, dst, at];
    // Which lays: `a r` and `b`, after the turn's own `b`.
    let ops: alloc::vec::Vec<u16> = [&read(op::ABSORBED, 1, 0, 8)[..], &read(op::DRAWN, 1, 1, 0), &[op::MUL as u16, 2, 0, 1], &read(op::WRITTEN, 1, 3, 11), &[op::LAID as u16, 10, 2, 2, 3], &read(op::DRAWN, 1, 5, 3), &[op::END as u16]].concat();
    let turns = [turn(11, 3), turn(3, 3) | LAID_TURN, word, turn(2, 0)];
    let lays = keyed(&ops, &turns, 16);
    let proof: alloc::vec::Vec<u64> = [&head[..], &a, &b, &tail].concat();
    let done = programmed(&lays, &proof, 1_000_000, false).unwrap();
    let n = state_words(&lays).unwrap();
    let drawn = |check: &[u64]| check[c::LEN..c::LEN + 6].to_vec();
    let reg = |check: &[u64], r: usize| -> E { core::array::from_fn(|i| from_tower(check[c::LEN + 6 + LIMBS * r + i])) };
    let r: E = core::array::from_fn(|i| done[c::LEN + i]);
    let x = mul(&a, &r);
    assert_eq!((reg(&done, 2), reg(&done, 3)), (x, b));
    // Which reads them of its proof.
    let ops: alloc::vec::Vec<u16> = [&read(op::ABSORBED, 1, 0, 8)[..], &read(op::DRAWN, 1, 1, 0), &[op::MUL as u16, 2, 0, 1], &read(op::ABSORBED, 1, 3, 11), &read(op::ABSORBED, 2, 6, 15), &read(op::DRAWN, 1, 5, 3), &[op::END as u16]].concat();
    let reads = keyed(&ops, &[turn(11, 3), turn(10, 3), turn(2, 0)], 23);
    let whole: alloc::vec::Vec<u64> = [&head[..], &a, &b, &[word], &x, &b, &tail].concat();
    let read = programmed(&reads, &whole, 1_000_000, false).unwrap();
    assert_eq!(state_words(&reads).unwrap(), n);
    assert_eq!((drawn(&read), &read[c::CHAIN..c::CHAIN + 8]), (drawn(&done), &done[c::CHAIN..c::CHAIN + 8]));
    assert_eq!((reg(&read, 6), reg(&read, 7), reg(&read, 5)), (x, b, reg(&done, 5)));
    // Another word of the key, or another value laid, is another transcript.
    let mut changed = turns;
    changed[2] ^= 1;
    let ops_laid: alloc::vec::Vec<u16> = [&[op::ABSORBED as u16 | 1 << 8, 0, 8][..], &[op::DRAWN as u16 | 1 << 8, 1, 0], &[op::MUL as u16, 2, 0, 1], &[op::WRITTEN as u16 | 1 << 8, 3, 11], &[op::LAID as u16, 10, 2, 2, 3], &[op::DRAWN as u16 | 1 << 8, 5, 3], &[op::END as u16]].concat();
    assert_ne!(drawn(&programmed(&keyed(&ops_laid, &changed, 16), &proof, 1_000_000, false).unwrap())[3..], drawn(&done)[3..]);
    let mut swapped = ops_laid.clone();
    swapped.swap(16, 17);
    assert_ne!(drawn(&programmed(&keyed(&swapped, &turns, 16), &proof, 1_000_000, false).unwrap())[3..], drawn(&done)[3..]);
    // In calls that fit one operation, and with the proof arriving a word a call. To lay and its turn are one operation.
    for (budget, slowly) in [(2_000, false), (3_000, false), (1_000_000, true), (2_000, true)] {
        let again = programmed(&lays, &proof, budget, slowly).unwrap();
        assert_eq!((drawn(&again), &again[c::CHAIN..c::CHAIN + 8]), (drawn(&done), &done[c::CHAIN..c::CHAIN + 8]), "calls of {budget}, slowly {slowly}");
    }
    // The turn is run by the operation that lays, and by no other: not by a read of what it draws, nor by the end.
    for ops in [[&ops_laid[..10], &ops_laid[18..]].concat(), [&ops_laid[..10], &[op::END as u16][..]].concat()] {
        assert_eq!(programmed(&keyed(&ops, &turns, 16), &proof, 1_000_000, false).err(), Some(Refused::Key));
    }
    // A word of the header is not read before the transcript has taken it.
    let early: alloc::vec::Vec<u16> = [&[op::WRITTEN as u16 | 1 << 8, 3, 5][..], &[op::END as u16]].concat();
    assert_eq!(programmed(&keyed(&early, &turns, 16), &proof, 1_000_000, false).err(), Some(Refused::Key));
}

/// A check that ended under a key, begun again for another proof, is the check of that proof in a new account; and it comes to the same end, whatever the first one left.
#[test]
fn a_check_begun_again_is_a_new_one() {
    let turn = |absorb: u64, draw: u64| absorb | draw << 16 | 1 << 32;
    let ops = [op::ABSORBED as u16 | 1 << 8, 0, 8, op::DRAWN as u16 | 1 << 8, 1, 0, op::MUL as u16, 2, 0, 1, op::END as u16];
    let key = keyed(&ops, &[turn(11, 3)], 11);
    let (state, mut rng) = (state_words(&key).unwrap(), rng());
    let mut proof = |n: usize| -> alloc::vec::Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() };
    let new = |proof: &[u64], id: u64| {
        let mut w = alloc::vec![0u64; state + proof.len()];
        (w[c::MAGIC], w[c::PROOF], w[c::ABSORBED], w[c::ID], w[c::FROM]) = (CHECK_MAGIC, proof.len() as u64, 11, id, 4);
        w[c::PAYER..c::PHASE].fill(9);
        w
    };
    let run = |mut w: alloc::vec::Vec<u64>, proof: &[u64]| {
        w[state..].copy_from_slice(proof);
        w[c::MARKS] = 1;
        w[c::PHASE] = PROGRAM;
        let mut m = Machine::new(&HostKeccak256, &key, &[], &mut w, proof.len() as u64).unwrap();
        m.left = u64::MAX;
        m.program().unwrap();
        w
    };
    // The second is longer than the first, and then shorter: the account is made as long first.
    for (n, more) in [(11, 14), (14, 11)] {
        let (one, two) = (proof(n), proof(more));
        let mut w = run(new(&one, 1 << 32), &one);
        assert!(w[c::LEN..state].iter().any(|x| *x != 0) && w[c::PHASE] == FACTORS);
        w.resize(state + more, 0);
        again(&mut w, state, 2 << 32);
        assert_eq!(w[..state], new(&two, 2 << 32)[..state]);
        assert_eq!(run(w, &two), run(new(&two, 2 << 32), &two));
    }
}
