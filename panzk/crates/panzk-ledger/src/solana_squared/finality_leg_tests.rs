// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::{canonical_markets::base_weth_usdc, partition_key::Outcome,
    step::{closing::Place, span::recursive::mosaic::commitment, tx_of}};
use port::{Action, Market};

fn at(key: [u64; 4], nonce: u64, slot: u64) -> Place {
    Place { key, nonce, slot, inst: HERE, tx: tx_of(&[nonce; 4], &[], [key].into_iter()) }
}

#[test]
fn checkpoint_to_partition() {
    let m = Mainnet::load();
    let (base, hood) = (Anchor::OpStack(m.base()), Anchor::Orbit(m.robinhood()));
    let (height, now) = (73_104_360, 1_500_000_000);
    let pin = m.word("l1_hash");
    let market = Market::open([3;4], [&pin].into_iter(), pin, height, now, 10, 18).unwrap();
    assert!(Market::open([3;4], [&pin].into_iter(), [1;32], height, now, 10, 18).is_err());
    let (key, first) = (market.key(), *market.initial());
    let step = |s: &leg::State, i, a: Action<'_>| market.transition(s, commitment(s), at(key, i, i+6), a).unwrap();
    let l1 = step(&first, 0, Action::Ethereum(&m.one("l1_header")));
    let op = step(l1.after(), 1, Action::Rollup(&base));
    let orbit = step(op.after(), 2, Action::Rollup(&hood));
    let show = step(orbit.after(), 3, Action::Slot0 { account: &m.nodes("pool"), storage: &m.nodes("pool_slot0") });
    let outcome = step(show.after(), 4, Action::Resolve);
    let post = outcome.after();
    let together = |slot| market.transition(orbit.after(),commitment(orbit.after()),at(key,3,slot),
        Action::SettleSlot0 {account:&m.nodes("pool"),storage:&m.nodes("pool_slot0")});
    assert_eq!(together(10).unwrap().after(),post);
    assert!(together(9).is_err());
    assert!(together(18).is_err());
    assert_eq!([post[9], post[14], post[23], post[32]], [26_711_054, height, 0x0875_e6cf, 1_540_444_315]);
    let canonical = base_weth_usdc(now, Window::at(height), 10, 18).unwrap();
    assert_eq!(post[33..], canonical.key.pays(&Outcome::Valid(post[32])).unwrap());
    for i in 0..=64 {
        let mut s = *show.after();
        s[32] = 700_000_000 + 25_000_000 * i;
        assert_eq!(step(&s, 4, Action::Resolve).after()[33..], canonical.key.pays(&Outcome::Valid(s[32])).unwrap());
    }

    let mut prev = commitment(&first);
    for (i, t) in [&l1, &op, &orbit, &show, &outcome].iter().enumerate() {
        let crate::solana_squared::step::claims::Claim::Leg { before, commitment: next, .. } = t.claim() else { unreachable!() };
        assert_eq!(before, prev);
        assert_ne!(before, next);
        prev = next;
        let b = t.bytes();
        let words: Vec<_> = b.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        assert_eq!(leg::execute(&words).unwrap(), *t.after());
        assert!(leg::execute(&words[..words.len()-1]).is_err());
        for j in [leg::STATES+4, leg::STATES+14, words.len()-1] {
            let mut altered = words.clone();
            altered[j] ^= 1;
            assert!(leg::execute(&altered).is_err(), "stage {i} word {j}");
        }
        if let Some(dir) = std::env::var_os("SSQ_FINALITY_WITNESS_DIR") {
            let dir = std::path::Path::new(&dir);
            std::fs::write(dir.join(format!("{i}.in")), b).unwrap();
            let out: Vec<_> = t.after().iter().copied().chain([0; 2]).flat_map(u64::to_le_bytes).collect();
            std::fs::write(dir.join(format!("{i}.out")), out).unwrap();
        }
    }
    assert!(market.transition(&first, commitment(&first), at([0;4], 0, 1), Action::Ethereum(&m.one("l1_header"))).is_err());
    assert!(market.transition(&first, commitment(op.after()), at(key, 0, 1), Action::Ethereum(&m.one("l1_header"))).is_err());
    let attempt = |s: &leg::State, p, a: Action<'_>| market.transition(s, commitment(s), p, a);
    let failed = attempt(&first, at(key, 0, 18), Action::Unwind).unwrap();
    assert_eq!(failed.after()[33..], canonical.key.pays(&Outcome::Failure).unwrap());
    assert!(attempt(&first, at(key, 0, 17), Action::Unwind).is_err());
    assert!(attempt(failed.after(), at(key, 1, 19), Action::Unwind).is_err());
    assert!(attempt(&first, at(key, 0, 1), Action::Rollup(&base)).is_err());
    assert!(attempt(op.after(), at(key, 2, 2), Action::Rollup(&base)).is_err());
    for slot in [9, 18] {
        assert!(attempt(show.after(), at(key, 4, slot), Action::Resolve).is_err());
    }
    assert!(attempt(post, at(key, 5, 12), Action::Resolve).is_err());
    let mut wrong = first;
    wrong[0] ^= 1;
    assert!(attempt(&wrong, at(key, 0, 2), Action::Ethereum(&m.one("l1_header"))).is_err());
    let mut other = *l1.after();
    other[4] += 1;
    assert!(attempt(&other, at(key, 1, 2), Action::Rollup(&base)).is_err());
    let mut forged = m.base();
    forged.validity[9][0][3] ^= 1;
    assert!(attempt(l1.after(), at(key, 1, 2), Action::Rollup(&Anchor::OpStack(forged))).is_err());
    let mut forged = m.robinhood();
    forged.position_in_message ^= 1;
    assert!(attempt(l1.after(), at(key, 1, 2), Action::Rollup(&Anchor::Orbit(forged))).is_err());
}

#[test]
fn price_is_the_canonical_read() {
    let c = base_weth_usdc(1_500_000_000, Window::at(1), 10, 18).unwrap();
    let Rule::Path(path) = c.key.rule else { unreachable!() };
    let check = |w: [u64; 4]| {
        let bytes = core::array::from_fn(|i| w[3-i/8].to_be_bytes()[i%8]);
        assert_eq!(leg::price(bytes), path.read.of(&w));
    };
    for x in [0, 1, 168_565, u32::MAX as u64, u64::MAX] {
        for upper in [0, 1, 1 << 31, 1 << 32, u64::MAX] {
            check([u64::MAX, x, upper, !x]);
        }
    }
    let mut x = 1u64;
    for _ in 0..512 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        check([x, x >> 43, x << 32, !x]);
        check([!x, x, 0, x]);
    }
}

/// Mutate the raw tape after it has passed the guest witness builder.
/// Recompute the commitment so malformed openings reach the action rules.
fn altered(book: &crate::sem_vm::SemVmProgram, tape: &[u64], index: usize, value: u64) {
    let mut bad = tape.to_vec();
    bad[index] = value;
    let run = book.execute_with_args(0, 0, 0, &port::TERMS, 1 << 32, commitment(&bad[..leg::STATES]), bad);
    assert!(!run.is_ok_and(|e| e.statement.outcome == crate::sem_vm::SemOutcome::Ok), "accepted changed word {index}");
}

/// Record the five descriptors independently, then prove the sequence
/// at the resulting bound address and check the transmitted proofs.
#[test]
#[ignore = "requires emitted state books and the descriptor emitter"]
fn compact_proofs() {
    compact_cases(true);
}

#[test]
#[ignore = "requires the Lean project"]
fn compact_executions() {
    compact_cases(false);
}

fn installed() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/finality")
}

/// A registered finality proof shares the closing with its batch. Catch
/// oversized blocks before proving. The heavy test covers lanes and wire.
#[test]
#[ignore = "requires the emitted finality descriptors"]
fn every_book_fits_a_program_call() {
    use crate::solana_squared::step::{closing::descriptor, fold::root_room};
    let cap = root_room().arena_words;
    for name in port::BOOKS {
        let shape = descriptor(&installed(), name).unwrap();
        eprintln!("{name} descriptor {} words, block {} words", shape.words().len(), shape.block_words());
        assert!(shape.block_words() <= cap, "{name} exceeds the ordinary program limit of {cap} words");
    }
}

fn compact_cases(prove: bool) {
    use crate::sem_vm::SemVmProgram;
    use crate::solana_squared::step::{claims::Claim, closing::{ProvenKey, ProgramCall, descriptor}};
    use std::{fs, path::PathBuf, process::Command};
    let dir = std::env::temp_dir().join(format!("ssq-finality-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    struct Clean(PathBuf);
    impl Drop for Clean {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let _clean = Clean(dir.clone());
    let lean = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let emitter = lean.join(".lake/build/bin/panzk-verifier-emit");
    let books_emitter = lean.join(".lake/build/bin/ssq-contract-emit");
    let mut build = Command::new("lake");
    build.current_dir(&lean).args(["--log-level=error", "build", "ssq-contract-emit"]);
    if prove { build.arg("panzk-verifier-emit"); }
    assert!(build.status().unwrap().success());
    assert!(Command::new(&books_emitter).arg("--finality").arg(&dir).status().unwrap().success());
    let m = Mainnet::load();
    let checkpoint = m.word("l1_hash");
    let steps = |vk| {
        let market = Market::open(vk, [&checkpoint].into_iter(), checkpoint, 73_104_360, 1_500_000_000, 10, 18).unwrap();
        let step = |s: &leg::State, i, a: Action<'_>| market.transition(s, commitment(s), at(market.key(), i, i+6), a).unwrap();
        let eth = step(market.initial(), 0, Action::Ethereum(&m.one("l1_header")));
        let base = step(eth.after(), 1, Action::Rollup(&Anchor::OpStack(m.base())));
        let hood = step(base.after(), 2, Action::Rollup(&Anchor::Orbit(m.robinhood())));
        let shown = step(hood.after(), 3, Action::Slot0 { account: &m.nodes("pool"), storage: &m.nodes("pool_slot0") });
        let settle = step(shown.after(), 4, Action::Resolve);
        (market, [eth, base, hood, shown, settle])
    };
    let names = port::BOOKS;
    let books = names.map(|name| {
        let bytes = fs::read(dir.join(format!("{name}.semstate"))).unwrap();
        if prove {
            let shipped = fs::read(installed().join(format!("{name}.semstate"))).unwrap();
            assert!(bytes == shipped, "{name} installed book differs from the emitter");
        }
        &*Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()))
    });
    let terms = port::TERMS;
    let (_, sample) = steps([3;4]);
    for (i, transition) in sample.iter().enumerate() {
        let tape = transition.tape();
        let e = transition.execute(books[i], terms).unwrap();
        eprintln!("{} execution {:?}, {} arena words", names[i], e.activation_counts, e.arena_words.len());
        let (room,_) = transition.room(books[i], &e).unwrap();
        let layout = books[i].build_plain_layout(&books[i].shape_in_room(&room)).unwrap();
        eprintln!("{} room {room:?}, vars {}", names[i],layout.committed_vars());
        altered(books[i], &tape, 48, tape[48]+1);
        altered(books[i], &tape, 49, 18);
        altered(books[i], &tape, 58, 0);
        if i < 4 {
            altered(books[i], &tape, 61, tape[61]^1);
            altered(books[i], &tape, transition.bytes().len()/8-1, tape[transition.bytes().len()/8-1]^1);
        }
    }
    let head = sample[0].tape();
    for j in [4,5,6,8,33,59,139] {
        altered(books[0], &head, j, if j == 4 {0} else if j == 6 {18} else {head[j]^1});
    }
    for pos in [0,1,2,3,36,69,90,123,156,189,190,191,448,449,454,459,464,469,480,513,522,527,560,561,566,599] {
        let word = 60 + pos/8;
        altered(books[0], &head, word, head[word] ^ (1 << (8*(pos%8))));
    }
    let last = sample[4].tape();
    for (j, value) in [(8,3),(8,9),(8,16),(8,27),(49,9),(58,32),(5,799_999_999),(5,i64::MAX as u64-799_999_999)] {
        altered(books[4], &last, j, value);
    }
    let (market, actions) = steps([3;4]);
    let shown = *actions[3].after();
    let both = market.transition(actions[2].after(),commitment(actions[2].after()),at(market.key(),3,10),
        Action::SettleSlot0 {account:&m.nodes("pool"),storage:&m.nodes("pool_slot0")}).unwrap();
    assert_eq!(both.after(),actions[4].after());
    both.execute(books[3],terms).unwrap();
    altered(books[3],&both.tape(),49,9);
    altered(books[3],&both.tape(),49,18);
    for i in 0..=64 {
        let mut s = shown;
        s[32] = 700_000_000 + i * 25_000_000;
        market.transition(&s, commitment(&s), at(market.key(), 4, 10), Action::Resolve).unwrap().execute(books[4], terms).unwrap();
    }
    market.transition(&shown, commitment(&shown), at(market.key(),4,17), Action::Resolve).unwrap().execute(books[4], terms).unwrap();
    market.transition(&shown, commitment(&shown), at(market.key(),4,18), Action::Unwind).unwrap().execute(books[4], terms).unwrap();

    sparse_layouts(&books, terms);
    anchor_games(books[0], books[1]);
    if !prove { return; }
    let descriptors = [0,1,2,3,4].map(|i| {
        let folder = dir.join(names[i]);
        fs::create_dir_all(&folder).unwrap();
        let proof = sample[i].record(books[i], terms, [7;32]).unwrap();
        eprintln!("{} verified, proof {} bytes", names[i], proof.proof.to_bytes().len());
        for (name, text) in proof.files().unwrap() {
            fs::write(folder.join(name), text).unwrap();
        }
        assert!(Command::new(&emitter).arg("--descriptor").arg(&folder).status().unwrap().success());
        let shape = descriptor(&dir, names[i]).unwrap();
        eprintln!("{} descriptor {} words, block {} words, header {:?}",names[i],shape.words().len(),shape.block_words(),&shape.words()[..16]);
        let shipped = descriptor(&installed(), names[i]).unwrap();
        assert!(shape.words() == shipped.words(), "{} installed verifier differs from recording", names[i]);
        shipped
    });
    let key = ProvenKey { shapes: descriptors.iter().map(|d| d.digest()).collect(), terms, asset: 0 };
    use crate::solana_squared::step::{Batch, Ledger, closing::{Shown as Evidence, closing_book, room}, fold::Keys};
    let (market, actions) = steps(key.bound_vk());
    let keys = Keys::read(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier")).unwrap();
    let mut opening = Batch::new(HERE, &Ledger::genesis(vec![], &[]).unwrap());
    market.create(&mut opening).unwrap();
    assert!(opening.claims().is_empty());
    for _ in 0..4 { opening.tick(); }
    let (created,mut ledger) = opening.prove_child("open",[6;32]).unwrap();
    created.holds().unwrap();
    assert_eq!(created.statement().settled_root, ledger.root());
    for i in 0..5 {
        let step = &actions[i];
        let claim = step.claim();
        let mut leg = step.prove_book(books[i], &key, &descriptors[i], &claim, [8;32]).unwrap();
        let wire = leg.node_bytes().unwrap();
        eprintln!("{} node proof {} bytes", names[i], wire.len());
        let call = ProgramCall::from_node_bytes(&wire).unwrap();
        call.check_node(&HERE, &claim).unwrap();
        assert_eq!(call.shapes().unwrap(), key.shapes);
        assert!(!call.requires_first());
        assert!(call.check_node(&[5;4], &claim).is_err());
        for j in 0..7 {
            let mut altered = claim.clone();
            let Claim::Leg { nonce, key, tx, slot, commitment, before, moves, .. } = &mut altered else { unreachable!() };
            match j {
                0 => *nonce ^= 1,
                1 => key[0] ^= 1,
                2 => tx[1] ^= 1,
                3 => *slot ^= 1,
                4 => commitment[2] ^= 1,
                5 => before[3] ^= 1,
                _ => moves.lamports = 1,
            }
            assert!(call.check_node(&HERE, &altered).is_err());
        }
        let mut batch = Batch::new(HERE, &ledger);
        while batch.ledger().slot < i as u64 + 6 { batch.tick(); }
        assert!(step.append(&mut batch, [99;4], &call).is_err());
        assert!(batch.claims().is_empty());
        step.append(&mut batch, [i as u64;4], &call).unwrap();
        assert_eq!(batch.claims(), std::slice::from_ref(&claim));
        let (child, next) = batch.prove_child(if i == 0 {"open"} else {"small"}, [i as u8+10;32]).unwrap();
        child.holds().unwrap();
        let closing = closing_book();
        assert!(closing.run(&HERE, &keys, &child, &[]).is_err());
        let left = closing.run(&HERE,&keys,&child,&[Evidence::Left]).unwrap();
        assert_ne!(left.statement.outs[1..5], [0;4]);
        assert!(closing.run(&HERE, &keys, &child, &[Evidence::Proven(&claim, &leg)]).is_err());
        let closed = closing.run(&HERE, &keys, &child, &[Evidence::Bound(&claim, &leg)]).unwrap();
        assert_eq!(closed.activation_counts[18], 1);
        assert_eq!(closed.statement.outs[1..5], [0;4]);
        assert_eq!(closed.statement.settled_root, next.root());
        assert!(crate::sem_vm::SemTileCounts::of(&closed).fits(&room()), "closing room exceeded at stage {i}");
        let received = closing.run(&HERE, &keys, &child, &[Evidence::Transmitted(&claim, &call)]).unwrap();
        assert_eq!(received.activation_counts[18],1);
        assert_eq!(received.statement.outs, closed.statement.outs);
        assert_eq!(received.statement.settled_root,next.root());
        assert!(crate::sem_vm::SemTileCounts::of(&received).fits(&room()));
        ledger = next;
        leg.proof.proof.inner.arena_link.as_mut().unwrap().rv.0[0].0 ^= 1;
        assert!(leg.proof.verify().is_err());
        assert!(closing.run(&HERE, &keys, &child, &[Evidence::Bound(&claim, &leg)]).is_err());
    }
}

/// Give the book authenticated paths for invalid games. A malformed trie or
/// a rejection by the host alone would not exercise the packed slot checks.
fn anchor_games(eth: &crate::sem_vm::SemVmProgram, base: &crate::sem_vm::SemVmProgram) {
    use crate::sem_vm::SemOutcome;
    let raw = header_of(CHAIN_ID_BASE, &[0; 32], &[3; 32], &[4; 32], 191, 12);
    for (version, blacklisted, retired, global, local, stamp, reason) in [
        (1, false, 1, 0, 0, 9, "root claim"),
        (0, true,  1, 0, 0, 9, "blacklisted"),
        (0, false, 2, 0, 0, 9, "retired"),
        (0, false, 1, 8, 0, 7_884_007, "paused"),
        (0, false, 1, 0, 8, 7_884_007, "paused"),
        (0, false, 1, 8, 8, 7_884_008, ""),
    ] {
        let (root, mut anchor) = controlled(&BASE, &raw, version, blacklisted, retired, global, local);
        let Anchor::OpStack(p) = &mut anchor else { unreachable!() };
        p.parent_header = header_of(CHAIN_ID_ETHEREUM, &[0; 32], &root, &[1; 32], 5, stamp);
        let pin = keccak256_hash(&p.parent_header);
        let market = Market::open([3; 4], [&pin].into_iter(), pin, 191, 1_500_000_000, 10, 18).unwrap();
        let start = market.initial();
        let l1 = market.transition(start, commitment(start), at(market.key(), 0, 6), Action::Ethereum(&p.parent_header)).unwrap();
        l1.execute(eth, port::TERMS).unwrap();
        let before = l1.after();
        let pre = commitment(before);
        let place = at(market.key(), 1, 7);
        if reason.is_empty() {
            let ok = market.transition(before, pre, place, Action::Rollup(&anchor)).unwrap();
            ok.execute(base, port::TERMS).unwrap();
        } else {
            let input = Market::input(before, place, Action::Rollup(&anchor)).unwrap();
            let why = leg::execute(&input).unwrap_err();
            assert!(why.contains(reason), "{reason}: {why}");
            let run = base.execute_with_args(0, 0, 0, &port::TERMS, 1 << 32, pre, port::Transition::pad(input)).unwrap();
            assert_eq!(run.statement.outcome, SemOutcome::Trap, "{reason}");
            assert_eq!(run.statement.settled_root, pre);
        }
    }
}

/// Reuse the verifier with another checkpoint, header lengths, height,
/// contract balances, occupancy masks, depth and short storage integers.
/// Construct the Orbit and OP cases separately, since the helper builds
/// a different parent state for each rollup.
fn sparse_layouts(books: &[&crate::sem_vm::SemVmProgram; 5], terms: [u64; 4]) {
    let pool = hex::<20>("d0b53d9277642d899df5c87a3966a349a798f224");
    let mut price = [0;32];
    price[16..24].copy_from_slice(&168_565u64.to_be_bytes());
    // Share exactly three nibbles with the slot-zero path. A root
    // extension points to a sparse branch and then two distinct leaves.
    let key = keccak256_hash(&small(0));
    let mut neighbour = key;
    neighbour[1] ^= 1;
    let slots = Trie::of([(key.to_vec(),trimmed(&price)),(neighbour.to_vec(),int(2))]);
    assert_eq!(slots.hashed_path(&small(0)).len(),3);
    let state = Trie::hashed([(pool.to_vec(), account(&slots, &[0xaa;32])), (vec![1;20],account(&slots,&[0xbb;32]))]);
    for (i,r) in [(1,BASE), (2,ROBINHOOD)] {
        let height = 191;
        let raw = header_of(if i == 1 {CHAIN_ID_BASE} else {CHAIN_ID_ROBINHOOD}, &[0;32], &state.root(), &[3;32], height, 0x1_0000_0001);
        let (root,anchor) = settled(&r,&raw,0);
        let header = match &anchor {
            Anchor::OpStack(p) => p.parent_header.clone(),
            Anchor::Orbit(_) => header_of(1,&[0;32],&root,&[5;32],9,15),
        };
        let pin = keccak256_hash(&header);
        let m = Market::open([3;4],[&pin].into_iter(),pin,height,1_600_000_000,10,18).unwrap();
        let step = |s: &leg::State, n, action: Action<'_>| m.transition(s,commitment(s),at(m.key(),n,n+6),action).unwrap();
        let eth = step(m.initial(),0,Action::Ethereum(&header));
        eth.execute(books[0],terms).unwrap();
        let follow = step(eth.after(),1,Action::Rollup(&anchor));
        follow.execute(books[i],terms).unwrap();
        if i == 1 {
            let observation = step(follow.after(),2,Action::Slot0 {account: &state.hashed_path(&pool),storage: &slots.hashed_path(&small(0))});
            assert_eq!(observation.after()[32],leg::price(price));
            observation.execute(books[3],terms).unwrap();
            let tape = observation.tape();
            let path_offset = 60 + state.hashed_path(&pool).iter().map(|raw| 1 + raw.len().div_ceil(8)).sum::<usize>();
            assert_eq!(tape[path_offset],3);
            for p in [59,path_offset] {
                altered(books[3],&tape,p,tape[p]-1);
                altered(books[3],&tape,p,tape[p]+1);
            }
            altered(books[3],&tape,path_offset+2,tape[path_offset+2]^0x01000000);
            m.transition(observation.after(),commitment(observation.after()),at(m.key(),3,10),Action::Resolve).unwrap().execute(books[4],terms).unwrap();
        }
    }
}
