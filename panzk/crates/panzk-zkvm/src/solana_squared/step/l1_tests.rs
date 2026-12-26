// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_solana_wire::ledger_run::Crossing;
use super::*;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, PROGRAM, Refused, c, state_words};

thread_local! {
    pub(super) static VERIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

const INST: Root = [11, 22, 33, 44];
const A: Root = [1, 0, 0, 0];
const B: Root = [2, 0, 0, 0];

/// A deposit, with `every` one of each other item without a signature, then `n` times a transfer of two legs and an exit.
pub(in super::super) fn batch(n: u64) -> Batch {
    batch_of(n, false)
}

fn batch_of(n: u64, every: bool) -> Batch {
    let keys = [1, 2].map(|n| Keys::new([n; 32]));
    let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
    let from = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    b.deposit(A, 100_000).unwrap();
    if every {
        // To a free address, and to one whose place `A` has; tokens; a key, and an account under it.
        b.deposit([77, 0, 0, 0], 1).unwrap();
        b.deposit([1, 9, 9, 9], 2).unwrap();
        b.tokens_back(A, 3, B, [4; 4], 9).unwrap();
        b.register([5, 5, 5, 5]).unwrap();
        b.create([5; 4], None, ZERO, 0).unwrap();
    }
    for i in 0..n {
        for (salt, legs, exits, fee) in [(2 * i, &[(0, -305), (1, 300)][..], vec![], 5), (2 * i + 1, &[(1, -250)][..], vec![Crossing::value([900, 0, 0, 0], 250)], 0)] {
            let salt = [salt, 7, 0, 0];
            let of = |i: usize| [A, B][i];
            let tx = tx_of(&salt, &exits, legs.iter().map(|g| of(g.0)));
            let legs = legs
                .iter()
                .map(|&(j, d)| {
                    let (key, commitment, moves) = (of(j), [i, j as u64, 0, 0], Moves::lamports(d));
                    let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                    let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
                    StepLeg { key, commitment, moves, auth: Auth::Signed(keys[j].sign(nonce, &m).unwrap()) }
                })
                .collect();
            b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).unwrap();
        }
    }
    b
}

/// What a check spent, by the machine's prices: calls, and units in the program, in the ring switch's weight, and in the openings.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in super::super) struct Spent {
    calls: usize,
    program: u64,
    weight: u64,
    openings: u64,
}

/// The check of `proof` under `key` and its book in calls of `budget`, its words written `chunk` more before each call, or all at once: what
/// it spends, or where it is refused.
pub(in super::super) fn check_in(key: &[u64], book: &[u64], proof: &[u64], budget: u64, chunk: Option<usize>) -> Result<Spent, (u64, Refused)> {
    let n = state_words(key).unwrap();
    let mut account = vec![0; n + proof.len()];
    (account[c::MAGIC], account[c::PHASE], account[c::PROOF]) = (CHECK_MAGIC, PROGRAM, proof.len() as u64);
    let (mut spent, mut there) = (Spent::default(), 0);
    loop {
        let to = chunk.map_or(proof.len(), |c| (there + c).min(proof.len()));
        account[n + there..n + to].copy_from_slice(&proof[there..to]);
        there = to;
        let at = if machine::weighing(key, &account) { &mut spent.weight } else if account[c::PHASE] == PROGRAM { &mut spent.program } else { &mut spent.openings };
        let r = machine::spend(&HostKeccak256, key, book, &mut account, budget, there as u64);
        spent.calls += 1;
        match r {
            Ok((done, left)) => {
                *at += budget - left;
                if done {
                    return Ok(spent);
                }
            }
            Err(e) => return Err((account[c::PHASE], e)),
        }
        assert!(spent.calls < 100_000, "a check that does not end");
    }
}

fn check(key: &[u64], book: &[u64], proof: &[u64], budget: u64) -> Result<usize, (u64, Refused)> {
    check_in(key, book, proof, budget, None).map(|s| s.calls)
}

/// The rooms of one batch. The one of a span has its tests with the span's ([`super::super::span`]).
fn rooms() -> impl Iterator<Item = (&'static str, Room)> {
    ROOMS.into_iter().filter(|r| r.0 != "span")
}

/// Lean's programs for proofs in `room`.
fn programs(room: &str) -> Programs {
    Programs::read(room_at(room).parent().unwrap(), room).unwrap()
}

/// The key with no grinding: what the program checks of the drawn word is that its low bits are zero.
fn without_grinding(mut key: Vec<u64>) -> Vec<u64> {
    let ops = key[machine::k::OPS] as usize;
    let unit = |key: &[u64], i: usize| (key[ops + i / 4] >> (16 * (i % 4))) as u16;
    let grind = (0..key[machine::k::OPS + 1] as usize - 2)
        .find(|i| unit(&key, *i) == machine::op::GRIND as u16 && unit(&key, i + 2) == 20 && unit(&key, i + 1) as u64 + 1 == key[machine::k::QUERY_DRAWS])
        .unwrap();
    key[ops + (grind + 2) / 4] &= !(0xffff << (16 * ((grind + 2) % 4)));
    key
}

#[test]
fn room_counts_match_full_runs_and_are_independent() {
    for room in [ROOMS[0].1, ROOMS[3].1, Room { ticks: 2, ..ROOMS[0].1 }] {
        let exec = room.full().unwrap().run().unwrap();
        let want = counts_with_splits(&exec, room.shared).unwrap();
        let run = SemTileCounts::of(&exec);
        if room.shared == 0 {
            assert_eq!(run, want);
        } else {
            assert!(run.fits(&want));
            assert!(run.hash_ops < want.hash_ops);
        }
        std::thread::scope(|scope| {
            for _ in 0..2 {
                scope.spawn(|| {
                    let mut got = room.counts().unwrap();
                    assert_eq!(got, want);
                    got.activations.clear();
                    assert_eq!(room.counts().unwrap(), want);
                });
            }
        });
    }
}

#[test]
fn consuming_a_run_preserves_the_proof_and_transcript() {
    use super::super::last_wire::{LastOpening, LastWireProof};
    let program = step_book();
    let exec = batch(1).run().unwrap();
    let room = ROOMS[0].1.counts().unwrap();
    let entropy = [41; 32];
    let reference = |policy: SemBinPcsPolicy<BinExt192>| {
        let table = program.assemble_with_room(&exec, &room).unwrap();
        program.prove(SemProveInput::PlainTable { statement: &exec.statement, table }, &SemProveOptions::new(policy, entropy)).unwrap()
    };

    let l1 = L1Proof::of(program, exec.clone(), Opening1::EVERYDAY, &room, entropy).unwrap();
    let old = L1Proof { proof: reference(l1.policy()), ..l1.clone() };
    assert_eq!(old.proof.to_bytes(), l1.proof.to_bytes());
    assert_eq!(old.words().unwrap(), l1.words().unwrap());

    let child = LastWireProof::of(program, exec.clone(), LastOpening::ROOM, &room, entropy).unwrap();
    let old = LastWireProof { proof: reference(child.opening.policy()), ..child.clone() };
    assert_eq!(old.proof.to_bytes(), child.proof.to_bytes());
    let (a, b) = (old.transcript().unwrap(), child.transcript().unwrap());
    assert_eq!(a.absorbed, b.absorbed);
    assert_eq!(a.squeezed, b.squeezed);
}

/// The shapes the emitter reads are the rooms'.
#[test]
fn the_shapes_are_the_rooms() {
    for (name, room) in rooms() {
        shape_is(name, room.shape_files().unwrap());
    }
}

/// Batches of either size pass the machine in calls that fit a transaction, all in one room under one key.
#[test]
fn a_batch_is_checked_a_piece_at_a_time() {
    let opening = Opening1::COMMON;
    for (name, room) in rooms() {
        let (programs, counts) = (programs(name), room.counts().unwrap());
        let sizes: &[u64] = match name {
            "small" => &[0, 1],
            "large" | "open" => &[1, 10],
            "claims" => &[1, 3],
            // It has no transaction signed below: a batch here is its deposit alone.
            "queue" => &[0],
            _ => &[42],
        };
        let mut key = None;
        for (i, n) in sizes.iter().enumerate() {
            let t = std::time::Instant::now();
            // In the room for every item, once with each and once with none of the others.
            let b = batch_of(*n, matches!(name, "open" | "claims") && i == 0);
            let acts = b.acts;
            let (p, _) = b.prove_l1(opening, &counts, [i as u8; 32]).unwrap();
            let proved = t.elapsed();
            let of_this = p.key(&programs).unwrap();
            assert!(key.replace(of_this.clone()).is_none_or(|k| k == of_this), "a room has one key");
            let words = p.words().unwrap();
            if name == "small" && i == 0 {
                // Reference export from the standalone key, words and complete transcript.
                let state = state_words(&of_this).unwrap();
                let mut check = vec![0; state];
                check.extend_from_slice(&words);
                (check[c::MAGIC], check[c::PHASE], check[c::PROOF]) = (CHECK_MAGIC, PROGRAM, words.len() as u64);
                while check[c::PHASE] == PROGRAM {
                    machine::crank(&HostKeccak256, &of_this, &programs.book, &mut check, 1_300_000, words.len() as u64).unwrap();
                }
                let drawn = &check[c::LEN..c::LEN + of_this[machine::k::DRAWS] as usize];
                let (t, laid) = p.absorbed().unwrap();
                let all: Vec<_> = t.iter().filter_map(|e| if let ChainEvent::Absorb(w) = e { Some(*w) } else { None }).collect();
                assert!(!laid.is_empty());
                let mut reference = [&all[..laid.start], &all[laid.end..]].concat();
                for opening in &p.proof.opening.pcs.openings {
                    for x in &opening.base_fibers {
                        reference.push(x.0);
                    }
                    for x in &opening.ext_fibers {
                        reference.extend(x.0.map(|limb| limb.0));
                    }
                    for digest in &opening.siblings {
                        for i in 0..4 {
                            reference.push(u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().unwrap()));
                        }
                    }
                }
                assert_eq!(words, reference);
                let expected = key::streams(&programs.programs, &programs.header, &events(&t), of_this[machine::k::HEADER] as usize, &all, drawn).unwrap();
                VERIFICATIONS.set(0);
                assert_eq!(p.streams(&programs).unwrap(), expected);
                assert_eq!(VERIFICATIONS.get(), 1);
            }
            let all = check_in(&of_this, &programs.book, &words, 1_300_000, None).unwrap();
            // The proof written 450 words before each call: the check keeps up with it, and what the transcript took stays.
            let beside = check_in(&of_this, &programs.book, &words, 1_300_000, Some(450)).unwrap();
            assert!(beside.calls >= words.len().div_ceil(450) && beside.calls <= all.calls + words.len().div_ceil(450));
            println!("{name}, {} actions at {:?}: proved in {proved:?}, {} bytes ({} absorbed), key {} bytes; {all:?}; beside its words {} calls", acts, opening.target, 8 * words.len(), 8 * of_this[machine::k::ABSORBED], 8 * of_this.len(), beside.calls);
            println!("  {:?}", dsig_solana_wire::semvm::key::profile(&of_this).unwrap());
        }
    }
    // A room for no deposit in the way has none.
    assert!(batch_of(1, true).prove_l1(opening, &ROOMS[1].1.counts().unwrap(), [0; 32]).is_err());
    assert!(batch(1).prove_l1(opening, &Room { legs: 2, ..ROOMS[0].1 }.counts().unwrap(), [0; 32]).is_err());
}

/// A changed word is refused, by the check that reads it: the prover grinds again after its change, so that the transcript is one a
/// verifier takes up to the word's own check.
#[test]
fn a_changed_word_is_refused_where_it_is_read() {
    let room = ROOMS[0];
    let (p, _) = batch(1).prove_l1(Opening1::COMMON, &room.1.counts().unwrap(), [9; 32]).unwrap();
    let programs = programs(room.0);
    let (key, book) = (without_grinding(p.key(&programs).unwrap()), &programs.book);
    let words = p.words().unwrap();
    check(&key, book, &words, u64::MAX).unwrap();
    let (absorbed, n) = (key[machine::k::ABSORBED] as usize, words.len());
    let header = key[machine::k::HEADER] as usize;
    let last = key[machine::k::FINAL_AT] as usize;
    let mut seen = std::collections::BTreeMap::new();
    let mut refused = |i: usize, bit: u32| {
        let mut w = words.clone();
        w[i] ^= 1 << bit;
        let (phase, why) = check(&key, book, &w, u64::MAX).expect_err("a changed word");
        *seen.entry(format!("{phase} {why:?}")).or_insert(0) += 1;
        (phase, why)
    };
    // The header but for the statement and the root, which others check: the check takes the key's words, whatever is written
    // there, so the proof is the same one; and under a key of another header the transcript is another, which this proof's
    // rounds are not of.
    for i in [0, 5, 100, header - 100] {
        let mut w = words.clone();
        w[i] ^= 1 << 3;
        check(&key, book, &w, u64::MAX).unwrap();
        let mut other = key.clone();
        other[key[machine::k::HEADER_AT] as usize + i] ^= 1 << 3;
        assert_eq!(check(&other, book, &words, u64::MAX).expect_err("a key of another header"), (machine::PROGRAM, Refused::Program));
    }
    assert!(machine::written_from(&key) > 400 && machine::written_from(&key) < header);
    // The claim batch's count and the values of its claims are none of a proof's words: the check lays them where the transcript
    // absorbs them, which is as many words more than a proof has. A proof that has them there is none of this key's, and under a
    // key that lays another count the transcript is another.
    let (t, laid) = p.absorbed().unwrap();
    let all: Vec<u64> = t.iter().filter_map(|e| if let ChainEvent::Absorb(w) = e { Some(*w) } else { None }).collect();
    assert_eq!((laid.len(), all.len()), (1 + BinExt192::WORDS * all[laid.start] as usize, absorbed + laid.len()));
    let with: Vec<u64> = all.iter().chain(&words[absorbed..]).copied().collect();
    assert!(check(&key, book, &with, u64::MAX).is_err());
    let turns = key[machine::k::TURNS] as usize;
    let lays = (turns..turns + key[machine::k::TURNS + 1] as usize).find(|i| key[*i] & machine::LAID_TURN != 0).expect("a turn that absorbs laid words");
    assert_eq!(key[lays + 1], all[laid.start]);
    let mut other = key.clone();
    other[lays + 1] ^= 1;
    assert_eq!(check(&other, book, &words, u64::MAX).expect_err("a key that lays another count"), (machine::PROGRAM, Refused::Program));
    // Everything the prover sends before the queries: rounds, values and links of each coprocessor, the claim batch, the opening's
    // sum-check and its final polynomial's low half. A root of an inner tree is absorbed there too and is the trees' to check.
    let roots: Vec<usize> = (1..key[machine::k::STAGES] as usize).map(|s| key[machine::k::STAGE_ROOTS + s] as usize).collect();
    for i in (header..last + BinExt192::WORDS * 64).step_by(211).filter(|i| !roots.iter().any(|r| (*r..r + 4).contains(i))) {
        assert_eq!(refused(i, i as u32 % 64), (machine::PROGRAM, Refused::Program), "word {i} of {absorbed}");
    }
    // The root before and after, the instance, a digest: the program ties the statement to the table.
    for i in [4, 11, 15, 19, 21, 25, 29] {
        assert_eq!(refused(key[machine::k::STATEMENT] as usize + i, 1).1, Refused::Program);
    }
    // Fibers and siblings of every tree: a changed one is in a leaf or a node, and the root is another.
    for i in (absorbed..n).step_by(911).chain([n - 1]) {
        assert_eq!(refused(i, 7), (machine::TREE, Refused::Root), "word {i} of {n}");
    }
    let mut short = words.clone();
    short.pop();
    assert!(check(&key, book, &short, u64::MAX).is_err());
    short.extend([0, 0]);
    assert!(check(&key, book, &short, u64::MAX).is_err());
    println!("{seen:?}");
}

/// What each opening a chain can check costs it, by the machine's prices, for the larger rooms: bytes, calls, units.
#[test]
#[ignore = "a survey; prints"]
fn the_openings_a_chain_can_check() {
    use crate::sem_vm::ChainOpening;
    for (name, room) in rooms().skip(1) {
        let (programs, counts) = (programs(name), room.counts().unwrap());
        for target in [BinTarget::Everyday80, BinTarget::Common128] {
            for (log_inv_rate, final_vars, grinding) in [(4, 6, 20), (4, 4, 20), (5, 6, 20), (6, 6, 20), (6, 4, 20), (6, 4, 24), (7, 4, 22), (8, 4, 22)] {
                let opening = Opening1 { target, shape: ChainOpening { log_inv_rate, final_vars, grinding } };
                let t = std::time::Instant::now();
                let p = match batch(1).prove_l1(opening, &counts, [3; 32]) {
                    Ok(p) => p.0,
                    Err(e) => {
                        println!("{name} {target:?} 2^-{log_inv_rate} final {final_vars} grinding {grinding}: {e:?}");
                        continue;
                    }
                };
                let proved = t.elapsed();
                let key = match p.key(&programs) {
                    Ok(k) => k,
                    Err(e) => {
                        println!("{name} {target:?} 2^-{log_inv_rate} final {final_vars} grinding {grinding}: no key: {e:?}");
                        continue;
                    }
                };
                let words = p.words().unwrap();
                let all = check_in(&key, &programs.book, &words, 1_300_000, None).unwrap();
                let beside = check_in(&key, &programs.book, &words, 1_300_000, Some(450)).unwrap();
                println!(
                    "{name} {target:?} 2^-{log_inv_rate} final {final_vars} grinding {grinding}: {} queries, {} bytes ({} absorbed), proved in {proved:?}; units {} = {} + {} + {}; {} calls, beside its words {}",
                    key[machine::k::QUERIES],
                    8 * words.len(),
                    8 * key[machine::k::ABSORBED],
                    all.program + all.weight + all.openings,
                    all.program,
                    all.weight,
                    all.openings,
                    all.calls,
                    beside.calls
                );
            }
        }
    }
}

/// A batch proved in the two smaller rooms and at both targets: the native verifier takes it; it is its bytes; a receiver of another
/// target or of another batch refuses it; and a changed byte anywhere in it is refused.
#[test]
fn a_proof_is_of_its_batch_and_its_target() {
    for (name, room) in &ROOMS[..2] {
        let counts = room.counts().unwrap();
        for opening in [Opening1::EVERYDAY, Opening1::of_room_at(BinTarget::Everyday80, name), Opening1::COMMON] {
            let (p, _) = batch(1).prove_l1(opening, &counts, [5; 32]).unwrap();
            p.verify().unwrap_or_else(|e| panic!("{name} {opening:?}: {e:?}"));
            assert!(p.opening_is_a_row().unwrap(), "{name} {opening:?}");
            let bytes = p.proof.to_bytes();
            assert_eq!(SemVmBinPcsProof::<BinExt192>::decode(&bytes).as_ref(), Some(&p.proof));
            // The receiver of another target.
            let target = if opening.target == BinTarget::Common128 { BinTarget::Everyday80 } else { BinTarget::Common128 };
            let other = Opening1 { target, ..opening };
            assert!(step_book().verify(&p.statement, &p.proof, &other.policy().over::<BinExt192>()).is_err(), "{name}: another target");
            // Another batch's statement.
            let (two, _) = batch(2.min(room.transactions as u64 / 2)).prove_l1(opening, &counts, [6; 32]).unwrap();
            if two.statement != p.statement {
                assert!(step_book().verify(&two.statement, &p.proof, &p.policy()).is_err(), "{name}: another statement");
            }
            // A changed byte: the proof does not decode, or the verifier refuses it.
            let step = bytes.len() / 48 + 1;
            for at in (0..bytes.len()).step_by(step).chain([bytes.len() - 1]) {
                let mut bad = bytes.clone();
                bad[at] ^= 1 << (at % 8);
                let taken = SemVmBinPcsProof::<BinExt192>::decode(&bad).is_some_and(|q| step_book().verify(&p.statement, &q, &p.policy()).is_ok());
                assert!(!taken, "{name} {opening:?}: byte {at} of {} changed", bytes.len());
            }
            println!("{name} {:?} 2^-{}: {} proof bytes, {} words for L1", opening.target, opening.shape.log_inv_rate, bytes.len(), p.words().unwrap().len());
        }
    }
}

/// How many transactions a table of each size holds: the largest room of one tick, one deposit, one exit and `t` transactions with three
/// signed legs to two of them (the proportions of `small`) whose table is no more than `2^k` bits, for each `k` from 24 to `SSQ_L1_BITS`
/// (27 without it). A room's table is laid out and no proof is made. An action is a tick, a deposit or a transaction.
#[test]
#[ignore = "a survey; prints"]
fn what_a_table_holds() {
    let table = |t: usize| {
        let room = Room { ticks: 1, deposits: 1, transactions: t, legs: t + t / 2, exits: 1, ..NONE };
        let exec = room.full().unwrap().run().unwrap();
        let layout = step_book().assemble_with_room(&exec, &SemTileCounts::of(&exec)).unwrap().layout;
        (layout.committed_vars(), layout.committed_data_bits())
    };
    let most: usize = std::env::var("SSQ_L1_BITS").ok().and_then(|b| b.parse().ok()).unwrap_or(27);
    // One account signs a leg of every transaction, and has a one-time key for each.
    let keys = dsig_solana_wire::ledger_run::LEG_KEYS as usize;
    let mut from = 1;
    for k in 24..=most {
        if table(from).0 > k {
            println!("TABLE 2^{k}: no transaction");
            continue;
        }
        // The largest `t` in `from..=keys` whose table is no larger.
        let (mut fits, mut over) = (from, keys + 1);
        while over - fits > 1 {
            let t = fits + (over - fits) / 2;
            if table(t).0 <= k { fits = t } else { over = t }
        }
        let (vars, bits) = table(fits);
        println!("TABLE 2^{k}: {fits} transactions with {} signed legs, {} actions; its segments are {bits} bits of 2^{vars}{}", fits + fits / 2, fits + 2, if fits == keys { ", and the account has no more keys" } else { "" });
        from = fits;
    }
}

/// What a proof for L1 is made of, a room at a time: the words of its transcript by part and by message, of its trees, and the bits of
/// its table by segment, with the regions' lanes. `SSQ_L1_ROOM` names one room (without it, every room but the largest) and `SSQ_L1_RATE`
/// a rate other than the room's.
#[test]
#[ignore = "a survey; prints"]
fn what_a_proof_is_made_of() {
    let only = std::env::var("SSQ_L1_ROOM").ok();
    for (name, room) in ROOMS.into_iter().filter(|(n, _)| only.as_deref().map_or(*n != "span", |o| o == *n)) {
        let counts = room.counts().unwrap();
        let b = room.full().unwrap();
        let acts = b.acts;
        // `SSQ_L1_RATE` proves at another rate than the room's.
        let mut opening = Opening1::of_room(name);
        if let Some(r) = std::env::var("SSQ_L1_RATE").ok().and_then(|r| r.parse().ok()) {
            opening.shape.log_inv_rate = r;
        }
        let t = std::time::Instant::now();
        let (p, _) = b.prove_l1(opening, &counts, [1; 32]).unwrap();
        let proved = t.elapsed();
        let a = p.account().unwrap();
        let words = p.words().unwrap().len();
        let absorbed: usize = a.transcript.iter().flat_map(|s| &s.messages).sum();
        let opened: usize = a.trees.iter().map(|t| t.base + t.ext + t.siblings).sum();
        assert_eq!(words, absorbed + opened);
        println!("ROOM {name}: {acts} actions, proved in {proved:?}; {} bytes = {} absorbed + {} opened; {} queries at rate 2^-{}, folds {:?}, committed 2^{} bits", 8 * words, 8 * absorbed, 8 * opened, a.queries, a.log_inv_rate, a.folds, a.committed_vars);
        println!("  LAID {} words of the claim batch, which L1 lays and no proof has", a.laid);
        for s in &a.transcript {
            let mut by: std::collections::BTreeMap<usize, usize> = Default::default();
            s.messages.iter().for_each(|m| *by.entry(*m).or_default() += 1);
            let hist: Vec<String> = by.iter().map(|(len, n)| format!("{n}x{len}")).collect();
            println!("  PART {} {} words in {} messages: {}", s.name, s.messages.iter().sum::<usize>(), s.messages.len(), hist.join(" "));
        }
        for (i, t) in a.trees.iter().enumerate() {
            println!("  TREE {i}: base {} ext {} siblings {} words", t.base, t.ext, t.siblings);
        }
        let (logical, committed, live) = a.table.iter().fold((0, 0, 0), |(x, y, z), h| (x + h.logical, y + h.committed, z + h.live));
        println!("  TABLE 2^{} = {} bits committed; segments: {logical} logical, {committed} in pieces, {live} not padding", a.committed_vars, 1u64 << a.committed_vars);
        for h in &a.table {
            println!("  SEG {} logical {} committed {} live {}", h.name, h.logical, h.committed, h.live);
        }
        // The lookups, each by what it sends, in values of the field.
        let inner = &p.proof.inner;
        let links = [("arena", inner.arena_link.as_ref()), ("hash", inner.hash_link.as_ref())].into_iter().chain(inner.exec_links.iter().map(|l| ("exec", Some(l))));
        for (kind, l) in links.filter_map(|(k, l)| l.map(|l| (k, l))) {
            let sum = |r: &[Vec<BinExt192>]| r.iter().map(Vec::len).sum::<usize>();
            let shared = l.shared.as_ref().expect("a SemVM link shares its rounds");
            let segments = l.target_batches.len() + 2 * l.hosts.len();
            println!(
                "  LINK {kind}: index {} rounds {} values; t_vals {} in {} parts; {} hosts",
                l.index_rounds.len(),
                sum(&l.index_rounds),
                l.t_vals.len(),
                l.target_batches.len(),
                l.hosts.len()
            );
            let of = |f: &dyn Fn(&dsig_slab::pointer_link::HostLinkProof<BinExt192>) -> usize| l.hosts.iter().map(f).sum::<usize>();
            println!(
                "    one row check {} rounds {} values; hosts' chunk {} mirror {}; one batch of {segments} segments {} rounds {} values",
                shared.row.len(),
                sum(&shared.row),
                of(&|h| h.chunk.len()),
                of(&|h| h.mirror.len()),
                shared.batch.len(),
                sum(&shared.batch) + segments
            );
        }
        let tiles = p.proof.trace_shape.tiles.as_ref().unwrap();
        println!("  COUNTS arena {} words, {} hashes", tiles.arena_words, tiles.hash_ops);
        for (k, r) in p.program.regions().iter().enumerate().filter(|(k, _)| tiles.activations[*k] > 0) {
            println!("  REGION r{k} {}: {} lanes of {} words, {} rows, {} terms", r.name, tiles.activations[k], r.system.word_count, r.system.num_rows(), r.system.terms.len());
        }
    }
}

/// A closed batch passes the machine under its room's key, and its proof names no claim. A room has one key, whatever claims a batch in it has.
#[test]
fn a_closed_batch_is_checked_a_piece_at_a_time() {
    use super::super::closed::{Closed, FEE, Opening, Order, ROOMS, Transfer, order, tests::keyed_batch, tests::panel_batch};
    let names = Opening { id: [3; 50], chain: [4; 50] };
    let mut b = Batch::new(names.instance(), &Ledger::genesis(vec![], &[]).unwrap());
    b.deposit([77, 0, 0, 0], 1_000_000).unwrap();
    let made: Vec<Order> = (0..3)
        .map(|i| {
            let t = Transfer { src: [77, 0, 0, 0], dst: [88, 0, 0, 0], life: names.life(i), lamports: 1_000 + i };
            order(&mut b, &t, FEE).unwrap();
            Order { message: t.message(), accounts: vec![] }
        })
        .collect();
    let orders = Closed::new(b, names, &made).unwrap();
    for (name, room) in ROOMS {
        let (programs, counts, opening) = (programs(name), room.counts().unwrap(), Opening1::of_room(name));
        let mut last = None;
        for (what, c) in [("orders", (name != "panel").then(|| orders.clone())), ("what keys say", (name == "keyed").then(keyed_batch)), ("a panel's seals", (name == "panel").then(panel_batch))] {
            let Some(c) = c else { continue };
            let t = std::time::Instant::now();
            let (p, _) = c.prove_l1(opening, &counts, [5; 32]).unwrap();
            let proved = t.elapsed();
            assert_eq!(p.statement.outs[1..5], [0; 4]);
            let (key, words) = (p.key(&programs).unwrap(), p.words().unwrap());
            let spent = check_in(&key, &programs.book, &words, 1_300_000, None).unwrap();
            println!("{name}, {what}: proved in {proved:?}, {} bytes ({} absorbed), key {} bytes, book {} bytes; {spent:?}", 8 * words.len(), 8 * key[machine::k::ABSORBED], 8 * key.len(), 8 * programs.book.len());
            assert!(last.replace((key.clone(), words)).is_none_or(|l| l.0 == key), "a room has one key");
        }
        let (key, words) = last.unwrap();
        // Changed, it is refused where it is read, by a key that asks for no grinding: what the statement says of claims, roots, and the instance; every stretch
        // of what the prover sends, the permutations' among them; and the leaves and nodes of the trees.
        let key = without_grinding(key);
        let refused = |i: usize| {
            let mut w = words.clone();
            w[i] ^= 1 << (i % 64);
            check_in(&key, &programs.book, &w, u64::MAX, None).expect_err("a changed word");
        };
        check_in(&key, &programs.book, &words, u64::MAX, None).unwrap();
        let (statement, header, absorbed) = (key[machine::k::STATEMENT] as usize, key[machine::k::HEADER] as usize, key[machine::k::ABSORBED] as usize);
        [4, 11, 15, 19, 20, 21, 22, 23, 24, 31].into_iter().for_each(|i| refused(statement + i));
        // The last word absorbed is the grinding's.
        (header..absorbed - 1).step_by(1_009).chain((absorbed..words.len()).step_by(2_003)).for_each(refused);
    }
}

/// What a new key costs an account, against the other ways to more signatures: in bits of a batch's table, from rooms that differ in one kind of item. A key of `2^d` one-time keys more has
/// `d` more levels in the path of each signature, each a lane of `ssq_climb`; a key that signs keys has a second signature and path beside each. Neither ends: they put the end off.
#[test]
#[ignore = "a survey; prints"]
fn what_a_change_of_key_costs() {
    let base = Room { ticks: 1, registers: 1, creates: 8, transactions: 8, legs: 8, ..NONE };
    let bits = |r: &Room| {
        let exec = r.full().unwrap().run().unwrap();
        let layout = step_book().assemble_with_room(&exec, &SemTileCounts::of(&exec)).unwrap().layout;
        (layout.committed_data_bits() as f64, exec.hash_ops.len())
    };
    let (none, hashes) = bits(&base);
    // Eight more of an item, and the eighth part of what they add.
    let more = |r: Room| {
        let (b, h) = bits(&r);
        ((b - none) / 8.0, (h - hashes) as f64 / 8.0)
    };
    let (leg, register) = (more(Room { transactions: 16, legs: 16, ..base }), more(Room { registers: 9, ..base }));
    // One of the registered keys is what all eight change to.
    let change = {
        let ((two, h), (b, all)) = (bits(&Room { registers: 2, ..base }), bits(&Room { registers: 2, upgrades: 8, ..base }));
        ((b - two) / 8.0, (all - h) as f64 / 8.0)
    };
    let new_key = change.0 + register.0;
    // A key's place in the registry is 32 levels and a lane beside them, so this is a little more than a level.
    let level = register.0 / 33.0;
    println!("a transaction of one signed leg: {:.0} bits, {:.0} permutations", leg.0, leg.1);
    println!("a change of key: {:.0} bits, {:.0} permutations; the next key's registration: {:.0} bits, {:.0} permutations", change.0, change.1, register.0, register.1);
    println!("both, over the {} legs of a generation: {:.0} bits a leg, {:.2}%", super::super::CHANGE_FROM, new_key / super::super::CHANGE_FROM as f64, 100.0 * new_key / super::super::CHANGE_FROM as f64 / leg.0);
    println!("a level more of a key's tree, in every signature: {level:.0} bits, {:.2}%; ten: {:.1}%", 100.0 * level / leg.0, 1_000.0 * level / leg.0);
    println!("a signature more beside every signature, about a change of key less its three paths: {:.0} bits, {:.0}%", change.0 - 3.0 * register.0, 100.0 * (change.0 - 3.0 * register.0) / leg.0);
    let t = std::time::Instant::now();
    std::hint::black_box(Keys::new([9; 32]));
    println!("a key's 1,024 one-time keys are made in {:?} on one core; 2^20 would take 1,024 times that", t.elapsed());
}
