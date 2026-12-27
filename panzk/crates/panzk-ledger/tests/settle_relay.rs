// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measure a registered binary relay before generating an L1 key.
//! All directories here are local artifacts from trusted emitters.
//! Build panzk-verifier-emit and ssq-relay-emit first and give the ignored
//! test a fresh output directory in SSQ_RELAY_DIR. The same emitted book
//! checks a direct full room and a deposit through ClosingBook and the
//! 19-region custody span book. Neither the child proof nor the prover
//! selects the registered descriptors. Only test seeds are used here.
#![cfg(feature = "full")]

use dsig_binfield::pcs::{OpenedCounts, OpeningEncoding};
use panzk_ledger::{
    sem_vm::{SemOutcome, SemTileCounts, SemVmProgram, StateAbi},
    solana_squared::step::{
        closed::custody_room::ROOM,
        fold::FOLD_OPENING,
        last_wire::{LastOpening, LastWireProof, Permutations},
    },
    verifier_machine::Descriptor,
};
use std::{fs, path::Path, time::Instant};

fn descriptor(dir: &Path) -> Descriptor {
    Descriptor::from_bytes(&fs::read(dir.join("verifier.desc")).unwrap()).unwrap()
}

// Each record is the start/end cell of its loads, gates and word checks.
// The verifier executes these same ranges independently of the proof values.
// See TransparentMachineChild.Head.words and TransparentMachineBook.segsSrc.
fn counts(d: &Descriptor) -> SemTileCounts {
    let w = d.words();
    let slice = |i: usize, factor: usize| &w[factor * w[i] as usize..factor * w[i + 1] as usize];
    let segments = slice(6, 2);
    assert_eq!(segments.len() % 8, 0);
    let cells = |i: usize| segments.chunks_exact(8).map(|s| (s[i + 1] - s[i]) as usize).sum();
    // The high half holds the domain byte. Only the low 32 bits are a
    // word count, as in TransparentMachine.treesSrc.
    let trees = slice(11, 1).iter().map(|entry| (entry & 0xffff_ffff) as usize / 17 + 1).sum();
    SemTileCounts {
        activations: vec![
            1,
            w.len() / 16,
            d.calls().count(),
            trees,
            segments.len() / 8,
            cells(0),
            cells(2),
            cells(4),
            3,
            1,
        ],
        // The post root, twenty outs and the result pair. The main block ends aligned.
        arena_words: d.block_words() + 4 + 2 * (20 + 1),
        hash_ops: 0,
    }
}

fn both(room: &Descriptor, span: &Descriptor) -> SemTileCounts {
    let (mut a, b) = (counts(room), counts(span));
    for (n, m) in a.activations.iter_mut().zip(b.activations) {
        *n = m.max(*n);
    }
    a.arena_words = a.arena_words.max(b.arena_words);
    a
}

fn write(dir: &Path, p: &LastWireProof, frame: &[u64; 32]) {
    p.verify().unwrap();
    let streams = p.streams().unwrap();
    fs::create_dir_all(dir).unwrap();
    for (name, text) in p.files().unwrap() {
        fs::write(dir.join(name), text).unwrap();
    }
    let mut bytes = vec![];
    for stream in &streams {
        bytes.extend(u32::try_from(stream.len()).unwrap().to_le_bytes());
        bytes.extend(stream.iter().flat_map(|x| x.to_le_bytes()));
    }
    fs::write(dir.join("streams.bin"), bytes).unwrap();
    fs::write(dir.join("frame.bin"), frame.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    let s = p.schedule().unwrap();
    let chain_rows = |n: usize| (27 * n).saturating_sub(1);
    let tree_rows: usize = s.calls.iter().map(|c| chain_rows(c.permutations(s.digest))).sum();
    let rows = 64 + chain_rows(s.duplex.len()) + tree_rows;
    println!(
        "{} bytes of binary proof, streams {:?}, {} calls, {tree_rows} tree rows, {rows} total hashing rows",
        p.proof.to_bytes().len(),
        streams.each_ref().map(Vec::len),
        s.duplex.len()
    );
    // Count a hypothetical shared traversal at these exact drawn positions.
    // This does not change the proof, the registered verifier or the encoding.
    let positions: Vec<_> = streams[1][s.places.0..][..s.queries]
        .iter()
        .map(|x| (*x as usize) & ((1 << s.places.1) - 1))
        .collect();
    let params = p.params().unwrap().with_encoding(OpeningEncoding::Merged);
    let merged = OpenedCounts::of_queries(&params, &positions);
    let costs = Permutations::of_trees(&params, Some(&merged));
    println!(
        "same draws with shared paths: {} nodes + {} leaf permutations, before routing",
        costs.nodes, costs.leaves
    );
}

fn read(dir: &Path) -> ([Vec<u64>; 4], [u64; 32]) {
    let data = fs::read(dir.join("streams.bin")).unwrap();
    let mut rest = data.as_slice();
    let streams = std::array::from_fn(|_| {
        let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        let (buf, tail) = rest[4..].split_at(8 * n);
        rest = tail;
        buf.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect()
    });
    assert!(rest.is_empty());
    let frame = fs::read(dir.join("frame.bin")).unwrap();
    assert_eq!(frame.len(), 256);
    (
        streams,
        std::array::from_fn(|i| u64::from_le_bytes(frame[8 * i..][..8].try_into().unwrap())),
    )
}

fn run(book: &Path, swapped: &Path, cap: &SemTileCounts, d: &Descriptor, dir: &Path, out: &Path) {
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&fs::read(book).unwrap()).unwrap()));
    assert_eq!(book.state_abi(), Some(StateAbi { nargs: 4, nouts: 20 }));
    let (streams, frame) = read(dir);
    let start = Instant::now();
    let arena = d.main_block(&streams).unwrap();
    let execute = |arena| {
        book.execute_with_args(9, 0, 0, &frame[..4], 1 << 32, frame[4..8].try_into().unwrap(), arena)
            .unwrap()
    };
    let exec = execute(arena.clone());
    let s = &exec.statement;
    assert_eq!(s.outcome, SemOutcome::Ok);
    assert_eq!(s.args, frame[..4]);
    assert_eq!(s.pre_root, frame[4..8]);
    assert_eq!(s.settled_root, frame[8..12]);
    assert_eq!(s.outs, frame[12..]);
    let actual = SemTileCounts::of(&exec);
    println!("verified {dir:?} in {:?}: {actual:?}, fixed {cap:?}", start.elapsed());
    assert_eq!(actual, counts(d));
    assert!(actual.fits(cap));
    let layout = book.build_plain_layout(&book.shape_in_room(cap)).unwrap();
    let params = FOLD_OPENING.policy().params(&layout).unwrap();
    let trees = Permutations::of_trees(&params, None);
    let leaf_calls = params.queries * params.fold_schedule.len();
    let tree_rows = 26 * (trees.nodes + trees.canopies) + 27 * trees.leaves - leaf_calls;
    println!(
        "2^{} bits, rate 2^-{}, folds {:?}, {} queries, {trees:?}, {} tree rows before columns or transcript",
        layout.committed_vars(),
        params.log_inv_rate,
        params.fold_schedule,
        params.queries,
        tree_rows
    );
    let swapped = SemVmProgram::from_lean_state_book_bytes(&fs::read(swapped).unwrap()).unwrap();
    let refused = swapped
        .execute_with_args(9, 0, 0, &frame[..4], 1 << 32, frame[4..8].try_into().unwrap(), arena.clone())
        .unwrap();
    assert_eq!(refused.statement.outcome, SemOutcome::Trap, "valid child under swapped pins");
    drop(refused);
    let mut wrong = arena.clone();
    wrong[d.words()[4] as usize] ^= 0xff;
    assert_eq!(execute(wrong).statement.outcome, SemOutcome::Trap, "changed absorbed byte");
    let mut wrong = arena;
    wrong[d.words()[9] as usize * 2 + 4 + 19] ^= 0xff;
    assert_eq!(execute(wrong).statement.outcome, SemOutcome::Trap, "changed public output");
    println!("swapped pins and one-byte mutations of the transcript and returned statement refused");
    {
        let start = Instant::now();
        let p = LastWireProof::of(book, exec, FOLD_OPENING, cap, [0; 32]).unwrap();
        println!("binary relay proof in {:?}", start.elapsed());
        write(out, &p, &frame);
    }
}

// This force-window fixture has an empty residual claim list. Reuse the
// custody wrapper's record builder but prove the full 19-region span book.
fn record_span(sem: &Path, dir: &Path) {
    use dsig_solana_wire::{
        bridge_vault::{self as vault, InboxRecordV3},
        claim_run::dg,
        keccak::HostKeccak256,
    };
    use panzk_ledger::solana_squared::step::{
        Batch, Ledger, account, closed::custody::opening, closing::closing_book, fold::Keys, sbpf_closing::custody::CustodyWrap,
    };
    let keys = Keys::read(&sem.join("verifier")).unwrap();
    let vault = [45; 32];
    let opening = opening(&vault, [7; 50]);
    let mut r = InboxRecordV3 {
        seq: 0,
        posted_slot: 1,
        mint: [0; 32],
        amount: 123,
        kind: vault::INBOX_KIND_DEPOSIT,
        refund_to: [11; 32],
        l2_recipient: [3; 32],
        decimals: 0,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[]),
        chain: [0; 32],
    };
    r.chain = vault::inbox_chain_link_v3(
        &HostKeccak256,
        &[0; 32],
        r.seq,
        r.posted_slot,
        &r.mint,
        r.amount,
        &r.refund_to,
        &r.l2_recipient,
        r.kind,
        r.decimals,
        &r.payload_hash,
    );
    let to = dg(&r.l2_recipient);
    let before = Ledger::genesis(vec![(to, account(&[7; 4], &[0; 4]))], &[]).unwrap();
    let inst = opening.instance();
    let mut batch = Batch::new(inst, &before);
    batch.deposit_back(to, r.amount, dg(&r.refund_to)).unwrap();
    let (step, ledger) = batch.prove_child("small", [18; 32]).unwrap();
    let now = Instant::now();
    let closed = closing_book().prove_child(&inst, &keys, &step, &[], [19; 32]).unwrap();
    println!("closed deposit in {:?}", now.elapsed());
    let wrap = CustodyWrap {
        before: &before,
        opening,
        vault,
        records: &[r],
        previous: [0; 32],
        reference_slot: 2,
        child: &closed,
    };
    let book = fs::read(dir.join("solana_squared_custody_span.semstate")).unwrap();
    let program = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&book).unwrap()));
    assert_eq!(program.regions().len(), 19);
    let frame = wrap.statement().unwrap().to_words();
    let exec = wrap.run(program, &keys).unwrap();
    assert_eq!(exec.statement.settled_root, ledger.root());
    let cap = SemTileCounts::of(&exec);
    println!("span execution {cap:?}");
    let now = Instant::now();
    let p = LastWireProof::of(program, exec, FOLD_OPENING, &cap, [20; 32]).unwrap();
    println!("span proof in {:?}", now.elapsed());
    write(dir, &p, &frame);
}

fn emit(path: &Path, args: &[&Path], names: &[u64]) {
    let status = std::process::Command::new(path)
        .args(args)
        .args(names.iter().map(u64::to_string))
        .status()
        .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    assert!(status.success(), "{} failed", path.display());
}

#[test]
#[ignore = "two binary relay proofs, a closed deposit and both pinned descriptors; requires SSQ_RELAY_DIR"]
fn registered_receipts_share_one_circuit() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let bin = root.join("lean/.lake/build/bin");
    let books = root.join("crates/panzk-zkvm/artifacts/sem_vm");
    let relay = bin.join("ssq-relay-emit");
    let verifier = bin.join("panzk-verifier-emit");
    let dest = std::path::PathBuf::from(std::env::var_os("SSQ_RELAY_DIR").expect("a fresh output directory"));
    fs::create_dir(&dest).unwrap();
    let (room, span, swapped) = (dest.join("room"), dest.join("span"), dest.join("swapped"));
    fs::create_dir(&span).unwrap();
    fs::create_dir(&swapped).unwrap();
    let keys = panzk_ledger::solana_squared::step::fold::Keys::read(&books.join("verifier")).unwrap();
    emit(&relay, &[Path::new("--span-book"), &span], &keys.digest());
    let c = ROOM.full().unwrap();
    let frame = c.statement().to_words();
    let (p, _) = c.prove_last_wire(LastOpening::ROOM, &ROOM.counts().unwrap(), [0; 32]).unwrap();
    write(&room, &p, &frame);
    emit(&relay, &[Path::new("--budget"), &room], &[]);
    emit(&verifier, &[&dest, &room], &[]);
    record_span(&books, &span);
    emit(&relay, &[Path::new("--budget"), &span], &[]);
    emit(&verifier, &[&dest, &span], &[]);
    let (a, b) = (descriptor(&room), descriptor(&span));
    // Recompute names with the proved Lean duplex and insist the two
    // descriptors pin the actual books. Cross-check Rust's word packing.
    let native = dest.join("native");
    fs::create_dir(&native).unwrap();
    emit(&relay, &[Path::new("--register"), &dest, &room, &span], &keys.digest());
    emit(&relay, &[&native], [a.digest(), b.digest()].as_flattened());
    emit(&relay, &[&swapped], [b.digest(), a.digest()].as_flattened());
    let book = "solana_squared_relay.semstate";
    assert!(
        fs::read(dest.join(book)).unwrap() == fs::read(native.join(book)).unwrap(),
        "descriptor digest disagreement"
    );
    let output = [dest.join("relay-room"), dest.join("relay-span")];
    for (d, path, out) in [(&a, &room, &output[0]), (&b, &span, &output[1])] {
        run(&dest.join(book), &swapped.join(book), &both(&a, &b), d, path, out);
        emit(&relay, &[Path::new("--budget"), out], &[]);
    }
    for out in &output {
        emit(&relay, &[Path::new("--rows"), out], &[]);
    }
    for file in ["lastproof.rows", "calls.txt", "cursors.txt"] {
        let read = |dir: &Path| fs::read(dir.join(file)).unwrap();
        assert!(read(&output[0]) == read(&output[1]), "{file} depends on which proof was used");
    }
    assert_ne!(
        fs::read(output[0].join("frame.bin")).unwrap(),
        fs::read(output[1].join("frame.bin")).unwrap()
    );
}

// Exercise the descriptor cost calculation in the normal test gate.
// The relay adds one entry and 23 cells to the stock machine run.
#[test]
fn relay_room_counts_match_the_emitted_machine() {
    use panzk_ledger::solana_squared::step::{Batch, Ledger, account};
    let v = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let d = descriptor(&v.join("small"));
    let book = SemVmProgram::from_lean_book_bytes(&fs::read(v.join("verifier.sembook")).unwrap()).unwrap();
    let to = [3; 4];
    let ledger = Ledger::genesis(vec![(to, account(&[7; 4], &[0; 4]))], &[]).unwrap();
    let mut batch = Batch::new([11; 4], &ledger);
    batch.deposit_back(to, 123, [8; 4]).unwrap();
    let (child, _) = batch.prove_child("small", [18; 32]).unwrap();
    let block = d.main_block(&child.proof.streams().unwrap()).unwrap();
    let exec = book.execute(0, 0, 0, 1 << 32, [0; 4], block).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    let mut measured = SemTileCounts::of(&exec);
    measured.activations.push(1);
    measured.arena_words += 46;
    assert_eq!(measured, counts(&d));
    let other = descriptor(&v.join("open"));
    let cap = both(&d, &other);
    assert!(measured.fits(&cap) && counts(&other).fits(&cap));
    assert_eq!(cap, both(&other, &d));
}
