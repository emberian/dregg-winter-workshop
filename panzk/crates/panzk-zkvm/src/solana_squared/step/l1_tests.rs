// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, PROGRAM, Refused, c, state_words};

const INST: Root = [11, 22, 33, 44];
const A: Root = [1, 0, 0, 0];
const B: Root = [2, 0, 0, 0];

/// A deposit, with `every` one of each other item without a signature, then `n` times a transfer of two legs and an exit.
fn batch(n: u64) -> Batch {
    batch_of(n, false)
}

fn batch_of(n: u64, every: bool) -> Batch {
    let keys = [1, 2].map(|n| Keys::new([n; 32]));
    let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
    let from = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    b.deposit(A, 100_000).unwrap();
    if every {
        // To a free address, and to one whose place `A` has; a key, and an account under it.
        b.deposit([77, 0, 0, 0], 1).unwrap();
        b.deposit([1, 9, 9, 9], 2).unwrap();
        b.register([5, 5, 5, 5]).unwrap();
        b.create([78, 0, 0, 0], [5; 4], None, ZERO).unwrap();
    }
    for i in 0..n {
        for (salt, legs, exits, fee) in [(2 * i, &[(0, -305), (1, 300)][..], vec![], 5), (2 * i + 1, &[(1, -250)][..], vec![([900, 0, 0, 0], 250)], 0)] {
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
struct Spent {
    calls: usize,
    program: u64,
    weight: u64,
    openings: u64,
}

/// The check of `proof` under `key` in calls of `budget`, its words written `chunk` more before each call, or all at once: what
/// it spends, or where it is refused.
fn check_in(key: &[u64], proof: &[u64], budget: u64, chunk: Option<usize>) -> Result<Spent, (u64, Refused)> {
    let n = state_words(key).unwrap();
    let mut account = vec![0; n + proof.len()];
    (account[c::MAGIC], account[c::PHASE], account[c::PROOF]) = (CHECK_MAGIC, PROGRAM, proof.len() as u64);
    let (mut spent, mut there) = (Spent::default(), 0);
    loop {
        let to = chunk.map_or(proof.len(), |c| (there + c).min(proof.len()));
        account[n + there..n + to].copy_from_slice(&proof[there..to]);
        there = to;
        let at = if machine::weighing(&account) { &mut spent.weight } else if account[c::PHASE] == PROGRAM { &mut spent.program } else { &mut spent.openings };
        let r = machine::spend(&HostKeccak256, key, &mut account, budget, there as u64);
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

fn check(key: &[u64], proof: &[u64], budget: u64) -> Result<usize, (u64, Refused)> {
    check_in(key, proof, budget, None).map(|s| s.calls)
}

fn dir(room: &str) -> std::path::PathBuf {
    let base = std::env::var_os("SSQ_L1_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_l1").into(), std::path::PathBuf::from);
    base.join(room)
}

fn programs(room: &str) -> Vec<u8> {
    programs_in::<BinExt>(room)
}

/// Lean's programs for proofs in `room` over `E`.
fn programs_in<E: SemField>(room: &str) -> Vec<u8> {
    let p = dir(&room_dir::<E>(room)).join("verifier.vops");
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/solana-squared-l1)", p.display()))
}

/// The shapes the emitter reads are the rooms', over each field. With `SSQ_L1_WRITE` set, write them.
#[test]
fn the_shapes_are_the_rooms() {
    fn of<E: SemField>() {
        for (name, room) in ROOMS {
            let at = dir(&room_dir::<E>(name));
            for (file, text) in room.shape_files_in::<E>().unwrap() {
                let path = at.join(file);
                if std::env::var_os("SSQ_L1_WRITE").is_some() {
                    std::fs::create_dir_all(&at).unwrap();
                    std::fs::write(&path, &text).unwrap();
                }
                let committed = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                assert!(committed == text, "{}: run with SSQ_L1_WRITE=1 and emit the programs again", path.display());
            }
        }
    }
    of::<BinExt>();
    of::<dsig_binfield::BinExt192>();
}

/// Batches of either size pass the machine in calls that fit a transaction, all in one room under one key.
#[test]
fn a_batch_is_checked_a_piece_at_a_time() {
    pieces::<BinExt>(Opening1::EVERYDAY);
}

/// The same over `GF(2^192)` at the Common128 target, by the programs of that field.
#[test]
fn a_batch_over_192_bits_is_checked_a_piece_at_a_time() {
    pieces::<dsig_binfield::BinExt192>(Opening1::COMMON);
}

fn pieces<E: SemField>(opening: Opening1) {
    for (name, room) in ROOMS {
        let (programs, counts) = (programs_in::<E>(name), room.counts().unwrap());
        let sizes: &[u64] = match name {
            "small" => &[0, 1],
            "large" | "open" => &[1, 10],
            "claims" => &[1, 3],
            _ => &[42],
        };
        let mut key = None;
        for (i, n) in sizes.iter().enumerate() {
            let t = std::time::Instant::now();
            // In the room for every item, once with each and once with none of the others.
            let b = batch_of(*n, matches!(name, "open" | "claims") && i == 0);
            let acts = b.acts;
            let (p, _) = b.prove_l1_in::<E>(opening, &counts, [i as u8; 32]).unwrap();
            let proved = t.elapsed();
            let of_this = p.key(&programs).unwrap();
            assert!(key.replace(of_this.clone()).is_none_or(|k| k == of_this), "a room has one key");
            let words = p.words().unwrap();
            let all = check_in(&of_this, &words, 1_300_000, None).unwrap();
            // The proof written 450 words before each call: the check keeps up with it, and what the transcript took stays.
            let beside = check_in(&of_this, &words, 1_300_000, Some(450)).unwrap();
            assert!(beside.calls >= words.len().div_ceil(450) && beside.calls <= all.calls + words.len().div_ceil(450));
            println!("{name}, {} actions over {} bits at {:?}: proved in {proved:?}, {} bytes ({} absorbed), key {} bytes; {all:?}; beside its words {} calls", acts, E::BITS, opening.target, 8 * words.len(), 8 * of_this[machine::k::ABSORBED], 8 * of_this.len(), beside.calls);
            println!("  {:?}", dsig_solana_wire::semvm::key::profile(&of_this).unwrap());
        }
    }
    // A room for no deposit in the way has none.
    assert!(batch_of(1, true).prove_l1_in::<E>(opening, &ROOMS[1].1.counts().unwrap(), [0; 32]).is_err());
    assert!(batch(1).prove_l1_in::<E>(opening, &Room { legs: 2, ..ROOMS[0].1 }.counts().unwrap(), [0; 32]).is_err());
}

/// A changed word is refused, by the check that reads it: the prover grinds again after its change, so that the transcript is one a
/// verifier takes up to the word's own check.
#[test]
fn a_changed_word_is_refused_where_it_is_read() {
    changed_words::<BinExt>(Opening1::EVERYDAY);
}

/// The same over `GF(2^192)` at the Common128 target.
#[test]
fn a_changed_word_over_192_bits_is_refused_where_it_is_read() {
    changed_words::<dsig_binfield::BinExt192>(Opening1::COMMON);
}

fn changed_words<E: SemField>(opening: Opening1) {
    let room = ROOMS[0];
    let (p, _) = batch(1).prove_l1_in::<E>(opening, &room.1.counts().unwrap(), [9; 32]).unwrap();
    let mut key = p.key(&programs_in::<E>(room.0)).unwrap();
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
        assert_eq!(refused(i, 3), (machine::PROGRAM, Refused::Header));
    }
    // Everything the prover sends before the queries: rounds, values and links of each coprocessor, the claim batch, the opening's
    // sum-check and its final polynomial's low half. A root of an inner tree is absorbed there too and is the trees' to check.
    let roots: Vec<usize> = (1..key[machine::k::STAGES] as usize).map(|s| key[machine::k::STAGE_ROOTS + s] as usize).collect();
    for i in (header..last + E::WORDS * 64).step_by(211).filter(|i| !roots.iter().any(|r| (*r..r + 4).contains(i))) {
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

/// What each opening a chain can check costs it, by the machine's prices, for the larger rooms: bytes, calls, units.
#[test]
#[ignore = "a survey; prints"]
fn the_openings_a_chain_can_check() {
    use crate::sem_vm::ChainOpening;
    for (name, room) in &ROOMS[1..] {
        let (programs, counts) = (programs(name), room.counts().unwrap());
        for target in [BinTarget::Everyday80, BinTarget::Common128] {
            for (log_inv_rate, final_vars, grinding) in [(4, 6, 20), (4, 4, 20), (5, 6, 20), (6, 6, 20), (6, 4, 20), (6, 4, 24), (7, 4, 22), (8, 4, 22)] {
                let opening = Opening1 { target, shape: ChainOpening { log_inv_rate, final_vars, grinding } };
                let t = std::time::Instant::now();
                let p = match batch(1).prove_l1_with(opening, &counts, [3; 32]) {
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
                let all = check_in(&key, &words, 1_300_000, None).unwrap();
                let beside = check_in(&key, &words, 1_300_000, Some(450)).unwrap();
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

/// A batch proved over `GF(2^192)`, in the two smaller rooms and at both targets: the native verifier takes it; it is shorter than
/// the proof over `GF(2^320)`; it is its bytes; a receiver of the other field, of another target or of another batch refuses it; and
/// a changed byte anywhere in it is refused.
#[test]
fn a_batch_is_proved_over_192_bits() {
    use crate::sem_vm::SemVmBinPcsProof;
    use dsig_binfield::BinExt192;
    for (name, room) in &ROOMS[..2] {
        let counts = room.counts().unwrap();
        for opening in [Opening1::EVERYDAY, Opening1::COMMON] {
            let (wide, _) = batch(1).prove_l1_with(opening, &counts, [5; 32]).unwrap();
            let (narrow, _) = batch(1).prove_l1_in::<BinExt192>(opening, &counts, [5; 32]).unwrap();
            wide.verify().unwrap();
            narrow.verify().unwrap_or_else(|e| panic!("{name} {opening:?}: {e:?}"));
            let (wb, nb) = (wide.proof.to_bytes(), narrow.proof.to_bytes());
            let (ww, nw) = (wide.words().unwrap().len(), narrow.words().unwrap().len());
            assert!(nb.len() < wb.len() && nw < ww, "{name}: {} bytes and {nw} words against {} and {ww}", nb.len(), wb.len());
            assert_eq!(SemVmBinPcsProof::<BinExt192>::decode(&nb).as_ref(), Some(&narrow.proof));
            // The other field's receiver, and this one's of another target.
            let as_wide = SemVmBinPcsProof::<BinExt>::decode(&nb);
            assert!(as_wide.is_none_or(|p| step_book().verify(&narrow.statement, &p, &opening.policy()).is_err()), "{name}: read over GF(2^320)");
            let other = if opening == Opening1::COMMON { Opening1::EVERYDAY } else { Opening1::COMMON };
            assert!(step_book().verify(&narrow.statement, &narrow.proof, &other.policy().over::<BinExt192>()).is_err(), "{name}: another target");
            // Another batch's statement.
            let (two, _) = batch(2.min(room.transactions as u64 / 2)).prove_l1_in::<BinExt192>(opening, &counts, [6; 32]).unwrap();
            if two.statement != narrow.statement {
                assert!(step_book().verify(&two.statement, &narrow.proof, &narrow.policy()).is_err(), "{name}: another statement");
            }
            // A changed byte: the proof does not decode, or the verifier refuses it.
            let step = nb.len() / 48 + 1;
            for at in (0..nb.len()).step_by(step).chain([nb.len() - 1]) {
                let mut bad = nb.clone();
                bad[at] ^= 1 << (at % 8);
                let taken = SemVmBinPcsProof::<BinExt192>::decode(&bad).is_some_and(|p| step_book().verify(&narrow.statement, &p, &narrow.policy()).is_ok());
                assert!(!taken, "{name} {opening:?}: byte {at} of {} changed", nb.len());
            }
            println!("{name} {:?}: {} proof bytes over GF(2^192), {} over GF(2^320); words for L1 {nw} and {ww}", opening.target, nb.len(), wb.len());
        }
    }
}

/// What a proof over each field is, room by room and opening by opening: the words L1 would be given (as bytes), and the time to
/// prove. The rate of the largest room is `2^-5`, which fits the memory a test has.
#[test]
#[ignore = "a survey; prints"]
fn the_rooms_over_each_field() {
    use crate::sem_vm::ChainOpening;
    use dsig_binfield::BinExt192;
    fn row<E: SemField>(n: u64, opening: Opening1, counts: &SemTileCounts) -> (usize, std::time::Duration, u64) {
        let b = batch(n);
        let acts = b.acts;
        let t = std::time::Instant::now();
        let (p, _) = b.prove_l1_in::<E>(opening, counts, [3; 32]).unwrap();
        let proved = t.elapsed();
        p.verify().unwrap();
        (8 * p.words().unwrap().len(), proved, acts)
    }
    for (name, room, n) in [("small", ROOMS[0].1, 1), ("large", ROOMS[1].1, 10), ("huge", ROOMS[2].1, 42), ("open", ROOMS[3].1, 10)] {
        let counts = room.counts().unwrap();
        let rates: &[usize] = if name == "huge" { &[4, 5] } else { &[4, 6] };
        for (target, log_inv_rate) in [(BinTarget::Everyday80, 4)].into_iter().chain(rates.iter().map(|r| (BinTarget::Common128, *r))) {
            let opening = Opening1 { target, shape: ChainOpening { log_inv_rate, ..ChainOpening::EVEN } };
            let (wide, tw, acts) = row::<BinExt>(n, opening, &counts);
            let (narrow, tn, _) = row::<BinExt192>(n, opening, &counts);
            println!(
                "{name}, {acts} actions, {target:?} 2^-{log_inv_rate}: {narrow} bytes over GF(2^192) ({} transactions of 3,600), proved in {tn:?}; {wide} over GF(2^320) ({}), in {tw:?}",
                narrow.div_ceil(3600),
                wide.div_ceil(3600)
            );
        }
    }
}
