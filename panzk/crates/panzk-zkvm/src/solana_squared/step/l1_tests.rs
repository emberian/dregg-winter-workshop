// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, Machine, Refused, TRANSCRIPT, c, state_words};

const INST: Root = [11, 22, 33, 44];
const A: Root = [1, 0, 0, 0];
const B: Root = [2, 0, 0, 0];

/// A deposit, then `n` times a transfer of two legs and an exit.
fn batch(n: u64) -> Batch {
    let keys = [1, 2].map(|n| Keys::new([n; 32]));
    let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
    let from = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    b.deposit(A, 100_000).unwrap();
    for i in 0..n {
        for (salt, legs, exits, fee) in [(2 * i, &[(0, -305), (1, 300)][..], vec![], 5), (2 * i + 1, &[(1, -250)][..], vec![([900, 0, 0, 0], 250)], 0)] {
            let salt = [salt, 7, 0, 0];
            let of = |i: usize| [A, B][i];
            let tx = tx_of(&salt, legs.iter().map(|g| of(g.0)));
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

/// The check of `proof` under `key` in calls of `budget`: how many, or where it is refused.
fn check(key: &[u64], proof: &[u64], budget: u64) -> Result<usize, (u64, Refused)> {
    let n = state_words(key).unwrap();
    let mut account = vec![0; n];
    (account[c::MAGIC], account[c::PHASE], account[c::PROOF]) = (CHECK_MAGIC, TRANSCRIPT, proof.len() as u64);
    account.extend(proof);
    for calls in 1.. {
        let mut m = Machine::new(&HostKeccak256, key, &mut account).map_err(|e| (0, e))?;
        let r = m.crank(budget);
        match r {
            Ok(true) => return Ok(calls),
            Ok(false) => {}
            Err(e) => return Err((account[c::PHASE], e)),
        }
    }
    unreachable!()
}

fn dir(room: &str) -> std::path::PathBuf {
    let base = std::env::var_os("SSQ_L1_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_l1").into(), std::path::PathBuf::from);
    base.join(room)
}

fn programs(room: &str) -> Vec<u8> {
    let p = dir(room).join("verifier.vops");
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/solana-squared-l1)", p.display()))
}

/// The shapes the emitter reads are the rooms'. With `SSQ_L1_WRITE` set, write them.
#[test]
fn the_shapes_are_the_rooms() {
    for (name, room) in ROOMS {
        for (file, text) in room.shape_files().unwrap() {
            let path = dir(name).join(file);
            if std::env::var_os("SSQ_L1_WRITE").is_some() {
                std::fs::create_dir_all(dir(name)).unwrap();
                std::fs::write(&path, &text).unwrap();
            }
            let committed = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert!(committed == text, "{name}/{file}: run with SSQ_L1_WRITE=1 and emit the programs again");
        }
    }
}

/// Batches of either size pass the machine in calls that fit a transaction, all in one room under one key.
#[test]
fn a_batch_is_checked_a_piece_at_a_time() {
    for (name, room) in ROOMS {
        let (programs, counts) = (programs(name), room.counts().unwrap());
        let sizes: &[u64] = if name == "small" { &[0, 1] } else { &[1, 10] };
        let mut key = None;
        for (i, n) in sizes.iter().enumerate() {
            let t = std::time::Instant::now();
            let (p, _) = batch(*n).prove_l1(&counts, [i as u8; 32]).unwrap();
            let proved = t.elapsed();
            let of_this = p.key(&programs).unwrap();
            assert!(key.replace(of_this.clone()).is_none_or(|k| k == of_this), "a room has one key");
            let words = p.words().unwrap();
            let calls = check(&of_this, &words, 1_300_000).unwrap();
            println!("{name}, {} actions: proved in {proved:?}, {} bytes, key {} bytes, {calls} calls", 1 + 2 * n, 8 * words.len(), 8 * of_this.len());
        }
    }
    assert!(batch(1).prove_l1(&Room { legs: 2, ..ROOMS[0].1 }.counts().unwrap(), [0; 32]).is_err());
}

/// A changed word is refused, by the check that reads it: the prover grinds again after its change, so that the transcript is one a
/// verifier takes up to the word's own check.
#[test]
fn a_changed_word_is_refused_where_it_is_read() {
    let room = ROOMS[0];
    let (p, _) = batch(1).prove_l1(&room.1.counts().unwrap(), [9; 32]).unwrap();
    let mut key = p.key(&programs(room.0)).unwrap();
    // No grinding: what the program checks of the drawn word is that its low bits are zero.
    let ops = key[machine::k::OPS] as usize;
    let unit = |key: &[u64], i: usize| (key[ops + i / 4] >> (16 * (i % 4))) as u16;
    let grind = (0..key[machine::k::OPS + 1] as usize - 2)
        .find(|i| unit(&key, *i) == machine::op::GRIND as u16 && unit(&key, i + 2) == 20 && unit(&key, i + 1) as u64 + 1 == key[machine::k::QUERY_DRAWS])
        .unwrap();
    key[ops + (grind + 2) / 4] &= !(0xffff << (16 * ((grind + 2) % 4)));
    let words = p.words().unwrap();
    check(&key, &words, u64::MAX).unwrap();
    let (absorbed, n) = (key[machine::k::ABSORBED] as usize, words.len());
    let header = key[machine::k::HEADER] as usize;
    let last = key[machine::k::FINAL_AT] as usize;
    let mut seen = std::collections::BTreeMap::new();
    let mut refused = |i: usize, bit: u32| {
        let mut w = words.clone();
        w[i] ^= 1 << bit;
        let (phase, why) = check(&key, &w, u64::MAX).expect_err("a changed word");
        *seen.entry(format!("{phase} {why:?}")).or_insert(0) += 1;
        (phase, why)
    };
    // The header but for the statement and the root, which others check.
    for i in [0, 5, 100, header - 100] {
        assert_eq!(refused(i, 3), (machine::TRANSCRIPT, Refused::Header));
    }
    // Everything the prover sends before the queries: rounds, values and links of each coprocessor, the claim batch, the opening's
    // sum-check and its final polynomial's low half. A root of an inner tree is absorbed there too and is the trees' to check.
    let roots: Vec<usize> = (1..key[machine::k::STAGES] as usize).map(|s| key[machine::k::STAGE_ROOTS + s] as usize).collect();
    for i in (header..last + 5 * 64).step_by(211).filter(|i| !roots.iter().any(|r| (*r..r + 4).contains(i))) {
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
    assert!(check(&key, &short, u64::MAX).is_err());
    short.extend([0, 0]);
    assert!(check(&key, &short, u64::MAX).is_err());
    println!("{seen:?}");
}
