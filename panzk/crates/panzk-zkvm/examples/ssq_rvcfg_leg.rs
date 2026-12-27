// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record and prove a registered `RVCFGK01` RV64IMC guest contract as a bound (`lane 18`)
//! program leg of a recursive `ClosingBook` + L1 root receipt.
//!
//! Workflow:
//! 1. `rv-cfg-key PROGRAM.elf KEYDIR` -> `cfg.key`, `cfg.mosvk`
//! 2. `panzk-verifier-emit --rvcfg-port-leg KEYDIR/cfg.key KEYDIR/cfg.mosvk STATES ASSET WORKDIR/rvcfg.semstate`
//! 3. `ssq_rvcfg_leg make-input INPUT.bin ROUNDS DELTA [SALT_WORD0]`
//! 4. `rv-cfg-wit --steps PROGRAM.elf KEYDIR INPUT.bin WORKDIR/wit` -> `witness.bin`, `output.bin`
//! 5. `ssq_rvcfg_leg record KEYDIR STATES ASSET WORKDIR WORKDIR/wit/witness.bin` -> shape files + `room.txt`
//! 6. `panzk-verifier-emit --descriptor WORKDIR` -> `WORKDIR/verifier.desc`
//! 7. `ssq_rvcfg_leg prove KEYDIR STATES ASSET WORKDIR WORKDIR/wit/witness.bin [SALT_WORD0]` ->
//!    verifies honest execution + witness & arena tampering refusals + cryptographic
//!    `LastWireProof::verify()` + corrupted-proof refusal + `ClosingBook` lane 18 (`Shown::Bound`)
//!    acceptance + lane 14 (`Shown::Proven`) refusal + cross-transaction replay (`Place.tx`) refusal
//!    + `ProgramCall` wire round-trip (when the proof fits `ProgramCall::MAX_BYTES`; unwrapped
//!    `R_step` books exceed `closing::room()` and use a wrapper such as `closing::cpi` for L1
//!    settlement — see `docs/guide/rv-kv.md`).

use std::{fs, path::Path};

use dsig_solana_wire::{bridge_vault::RootPublicFrame, ssqbdec1::Frame};
use panzk_zkvm::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram};
use panzk_zkvm::solana_squared::{
    Account, NATIVE,
    step::{
        Auth, Batch, Keys as Signers, Ledger, Moves, Root, StepError, StepLeg, Transaction, account,
        claims::Claim,
        closing::{Place, ProgramCall, Shown, closing_book, descriptor, room as closing_room},
        fold::{FoldBook, Keys},
        l1::Opening1,
        span::recursive::{
            Discharge, RootStatement, Settlement,
            mosaic::{
                commitment,
                rv_cfg::{PLACE_WORDS, RvCfgProgram},
            },
            registration,
        },
        tx_of,
    },
};

const ZERO: Root = [0; 4];
const INST: Root = [11, 22, 33, 44];
const PROG_ACCT: Root = [71, 0, 0, 0];
const PEER_ACCT: Root = [99, 0, 0, 0];

fn make_salt(tag: u64) -> Root {
    [tag, 0, 0, 0]
}

fn parse_io_from_witness(wit: &[u8], states: usize) -> (Vec<u64>, [u64; PLACE_WORDS], Vec<u64>, [u64; 2]) {
    let mut pos = 8 + 32 + 16; // magic + vk + steps + ops
    let in_len = u64::from_le_bytes(wit[pos..pos + 8].try_into().unwrap()) as usize;
    pos += 8;
    let input = &wit[pos..pos + in_len];
    pos += in_len;
    let out_len = u64::from_le_bytes(wit[pos..pos + 8].try_into().unwrap()) as usize;
    pos += 8;
    let output = &wit[pos..pos + out_len];
    let rd = |b: &[u8], n: usize| -> Vec<u64> {
        b[..8 * n]
            .chunks_exact(8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
            .collect()
    };
    let in_w = rd(input, states + PLACE_WORDS);
    let out_w = rd(output, states + 2);
    let pre = in_w[..states].to_vec();
    let place: [u64; PLACE_WORDS] = in_w[states..states + PLACE_WORDS].try_into().unwrap();
    let post = out_w[..states].to_vec();
    let gains = [out_w[states], out_w[states + 1]];
    (pre, place, post, gains)
}

fn write_room(path: &Path, room: &SemTileCounts) {
    let mut s = format!("{} {}\n", room.arena_words, room.hash_ops);
    for a in &room.activations {
        s.push_str(&format!("{a}\n"));
    }
    fs::write(path, s).unwrap();
}

fn read_room(path: &Path) -> SemTileCounts {
    let text = fs::read_to_string(path).unwrap();
    let mut lines = text.lines();
    let first: Vec<usize> = lines
        .next()
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    let activations: Vec<usize> = lines.map(|x| x.trim().parse().unwrap()).collect();
    SemTileCounts { activations, arena_words: first[0], hash_ops: first[1] }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("");

    if mode == "make-input" {
        assert!(args.len() == 5 || args.len() == 6, "make-input <out> <rounds> <delta> [salt_word0]");
        let out_path = Path::new(&args[2]);
        let rounds: u64 = args[3].parse().unwrap();
        let delta: i64 = args[4].parse().unwrap();
        let salt_tag: u64 = args.get(5).map(|s| s.parse().unwrap()).unwrap_or(7);
        let salt = make_salt(salt_tag);
        let tx = tx_of(&salt, &[], [PEER_ACCT, PROG_ACCT].into_iter());
        let pre: [u64; 2] = [100_000, 42];
        let place = Place { tx, nonce: 0, slot: 0, key: PROG_ACCT, inst: INST }.outs();
        let mut words = Vec::with_capacity(18);
        words.extend_from_slice(&pre);
        words.extend_from_slice(&place);
        words.extend_from_slice(&[rounds, delta as u64]);
        let bytes: Vec<u8> = words.into_iter().flat_map(u64::to_le_bytes).collect();
        fs::write(out_path, &bytes).unwrap();
        println!("wrote {} bytes input (rounds={}, delta={}, tx={:?})", bytes.len(), rounds, delta, tx);
        return;
    }

    assert!(
        args.len() == 7 || args.len() == 8,
        "ssq_rvcfg_leg record|prove <key_dir> <states> <asset> <work_dir> <witness.bin> [salt_word0]"
    );
    let key_dir = Path::new(&args[2]);
    let states: usize = args[3].parse().unwrap();
    let asset: u64 = args[4].parse().unwrap();
    let work_dir = Path::new(&args[5]);
    let wit_path = Path::new(&args[6]);
    let salt_tag: u64 = args.get(7).map(|s| s.parse().unwrap()).unwrap_or(7);

    let key = fs::read(key_dir.join("cfg.key")).unwrap();
    let mut mosvk = fs::read(key_dir.join("cfg.mosvk")).unwrap();
    let wit = fs::read(wit_path).unwrap();
    let book_bytes = fs::read(work_dir.join("rvcfg.semstate")).unwrap();
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&book_bytes).unwrap()));

    let program = RvCfgProgram::with_ports(&key, &mosvk, states, asset, book).unwrap();
    for i in [0, mosvk.len() / 2, mosvk.len() - 1] {
        mosvk[i] ^= 1;
        assert!(RvCfgProgram::with_ports(&key, &mosvk, states, asset, book).is_err());
        mosvk[i] ^= 1;
    }
    // Altered RVCFGK01 text table byte and altered fallback R_step SLBC byte (with pinned mosvk)
    // must both be refused at registration.
    {
        let mut bad_key = key.clone();
        // Text table starts right after magic(8) + sha256(32) + entry(8) + sp(8) + n(4) + fallback(4) + ntext(4) = 68.
        let text_off = 68;
        if text_off < bad_key.len() {
            bad_key[text_off] ^= 1;
            assert!(
                RvCfgProgram::with_ports(&bad_key, &mosvk, states, asset, book).is_err(),
                "altered text row in RVCFGK01 must be refused against pinned SSQMOSVK1"
            );
        }
        let mut bad_rstep = key.clone();
        // Last quarter of cfg.key sits inside the fallback R_step SLBC payload.
        let rstep_off = bad_rstep.len().saturating_sub(32);
        bad_rstep[rstep_off] ^= 1;
        assert!(
            RvCfgProgram::with_ports(&bad_rstep, &mosvk, states, asset, book).is_err(),
            "altered R_step row in RVCFGK01 must be refused against pinned SSQMOSVK1"
        );
    }

    // Direct SemVM execution + negative tampering checks on the RVCFGW01 witness AND raw arena!
    let exec = program.execute(&wit).unwrap();
    println!(
        "RvCfgProgram::execute OK: activations={:?}, arena_words={}",
        exec.activation_counts,
        exec.arena_words.len()
    );
    {
        // Tamper output byte in witness -> refused by SemVM book!
        let mut bad_wit = wit.clone();
        let in_len = u64::from_le_bytes(bad_wit[56..64].try_into().unwrap()) as usize;
        let out_off = 64 + in_len + 8;
        bad_wit[out_off] ^= 1;
        assert!(program.execute(&bad_wit).is_err(), "tampered output byte must be refused");
    }
    {
        // Tamper a RAM read value in mem_ops -> refused by SemVM mem_perm/mem_sorted!
        let mut bad_wit = wit.clone();
        let ops = u64::from_le_bytes(bad_wit[48..56].try_into().unwrap()) as usize;
        let in_len = u64::from_le_bytes(bad_wit[56..64].try_into().unwrap()) as usize;
        let out_len = u64::from_le_bytes(bad_wit[64 + in_len..72 + in_len].try_into().unwrap()) as usize;
        if ops > 0 {
            let mem_off = 72 + in_len + out_len + 8; // skip ops_again
            bad_wit[mem_off + 8] ^= 1; // flip rd of op 0
            assert!(program.execute(&bad_wit).is_err(), "tampered RAM read must be refused");
        }
    }
    {
        // Direct adversarial arena-level refusals (bypassing RvCfgProgram::build_arena):
        // wrong pre-root, skipped frame, swapped inv slot, stale RAM read in sorted,
        // mutated gain word, and mutated Place words in stdin!
        let (good_pre, good_after, good_outs, good_arena) = program.build_arena(&wit).unwrap();
        let arena_ok = |pre: Root, arena: Vec<u64>| -> bool {
            match program.execute_arena(pre, arena) {
                Ok(ex) => {
                    ex.statement.outcome == panzk_zkvm::sem_vm::SemOutcome::Ok
                        && ex.statement.settled_root == good_after
                        && ex.statement.outs == good_outs
                }
                Err(_) => false,
            }
        };
        assert!(arena_ok(good_pre, good_arena.clone()), "honest arena must pass");
        // 1) Wrong pre-root
        let mut bad_pre = good_pre;
        bad_pre[0] ^= 1;
        assert!(!arena_ok(bad_pre, good_arena.clone()), "wrong pre-root must be refused");
        // 2) Skipped frame (num_frames - 1)
        let mut skipped = good_arena.clone();
        skipped[0] = skipped[0].saturating_sub(1);
        assert!(!arena_ok(good_pre, skipped), "skipped frame must be refused");
        // 3) Swapped/duplicate inv slot
        let m = good_arena[2] as usize;
        let inv_cell = good_arena[5] as usize;
        if m >= 2 {
            let mut bad_inv = good_arena.clone();
            bad_inv[2 * inv_cell] = bad_inv[2 * inv_cell + 2];
            assert!(!arena_ok(good_pre, bad_inv), "duplicate inv slot must be refused");
        }
        // 4) Stale RAM read in sorted table (flip rd of first entry in sorted)
        let sorted_cell = good_arena[4] as usize;
        if m >= 1 {
            let mut stale = good_arena.clone();
            stale[2 * sorted_cell + 2] ^= 1;
            assert!(!arena_ok(good_pre, stale), "stale RAM read in sorted must be refused");
        }
        // 5) Each gain word in out_ptr (states, states + 1)
        let out_cell = good_arena[9] as usize;
        for g in 0..2 {
            let mut bad_gain = good_arena.clone();
            bad_gain[2 * out_cell + states + g] ^= 1;
            assert!(!arena_ok(good_pre, bad_gain), "mutated gain word {g} in arena must be refused");
        }
        // 6) Each of the 14 Place words in in_ptr
        let in_cell = good_arena[7] as usize;
        for p in 0..PLACE_WORDS {
            let mut bad_place = good_arena.clone();
            bad_place[2 * in_cell + states + p] ^= 1;
            assert!(!arena_ok(good_pre, bad_place), "mutated place word {p} in arena must be refused");
        }
        println!("direct arena-level adversarial refusal suite PASSED (wrong pre, skipped frame, duplicate inv, stale sorted read, 2 gains, 14 Place words)");
    }

    if mode == "record" {
        let mut room = program.room_for(&wit).unwrap();
        // Give modest headroom (~12.5%) on loop/memory/merkle/rstep regions so runs up to the
        // recorded size share one descriptor without inflating the proving domain 4x.
        for a in &mut room.activations[1..] {
            *a = (*a + *a / 8 + 16).max(32);
        }
        room.arena_words = (room.arena_words + room.arena_words / 8 + 1024).max(32_768);
        room.hash_ops = (room.hash_ops + room.hash_ops / 8 + 64).max(2_048);
        let child = program.prove_in_room(&wit, &room, [7; 32]).unwrap();
        for (name, text) in child.files().unwrap() {
            fs::write(work_dir.join(name), text).unwrap();
        }
        write_room(&work_dir.join("room.txt"), &room);
        println!(
            "recorded rvcfg shape: activations={:?}, arena_words={}, hash_ops={}",
            room.activations, room.arena_words, room.hash_ops
        );
        return;
    }

    assert_eq!(mode, "prove");
    let room = read_room(&work_dir.join("room.txt"));
    let desc = descriptor(
        work_dir.parent().unwrap(),
        work_dir.file_name().unwrap().to_str().unwrap(),
    )
    .unwrap();
    let registered = program.register(desc);
    let vk = registered.vk();
    assert_ne!(vk, registered.key().vk(), "bound port program must use bound_vk (head 23)");
    assert!(registered.leg(registered.key().vk(), &wit, &room, [8; 32]).is_err());

    let leg = registered.leg(vk, &wit, &room, [8; 32]).unwrap();
    let (pre_w, place_w, post_w, gains_w) = parse_io_from_witness(&wit, states);
    let pre = commitment(&pre_w);
    let post = commitment(&post_w);
    let tx_expected: Root = place_w[0..4].try_into().unwrap();
    let nonce_expected = place_w[4];
    let slot_expected = place_w[5];
    let acct_expected: Root = place_w[6..10].try_into().unwrap();
    let inst: Root = place_w[10..14].try_into().unwrap();
    let cash = gains_w[0] as i64;
    let amount = gains_w[1] as i64;
    assert_eq!((leg.proof.statement.pre_root, leg.proof.statement.settled_root), (pre, post));
    assert_eq!(
        leg.proof.statement.outs[3..17],
        Place {
            tx: tx_expected,
            nonce: nonce_expected,
            slot: slot_expected,
            key: acct_expected,
            inst,
        }
        .outs()
    );

    // Cryptographic verification of the proved RV64IMC guest leg + corrupted-proof refusal.
    leg.proof.verify().unwrap();
    let main_block_words = leg.shape.main_block(&leg.proof.streams().unwrap()).unwrap().len();
    let mut bad_leg = leg.clone();
    bad_leg.proof.proof.inner.arena_link.as_mut().unwrap().rv.0[0].0 ^= 1;
    assert!(bad_leg.proof.verify().is_err(), "corrupted proof must fail verify()");

    // Build real ledger batch with counterparty paying/receiving the exact signed delta.
    let peer = Signers::new([3; 32]);
    let make_batch = |tag: u64| {
        let mut prog_acct = account(&vk, &pre);
        let mut peer_acct = account(&peer.vk(), &ZERO);
        if asset != NATIVE {
            if let Account::Vk(v) = &mut prog_acct {
                v.port = vec![(NATIVE, 0), (asset, 500_000)];
            }
            if let Account::Vk(v) = &mut peer_acct {
                v.port = vec![(NATIVE, 0), (asset, 500_000)];
            }
        }
        let from = Ledger::genesis(vec![(acct_expected, prog_acct), (PEER_ACCT, peer_acct)], &[]).unwrap();
        let mut setup = Batch::new(inst, &from);
        setup.deposit(acct_expected, 500_000).unwrap();
        setup.deposit(PEER_ACCT, 500_000).unwrap();
        let mut b = Batch::new(inst, setup.ledger());
        assert_eq!(b.ledger().slot, slot_expected);
        let salt = make_salt(tag);
        let tx = tx_of(&salt, &[], [PEER_ACCT, acct_expected].into_iter());
        let peer_moves = Moves { lamports: -cash, asset, amount: -amount };
        let prog_moves = Moves { lamports: cash, asset, amount };
        let sig = peer.sign(0, &b.leg_digest(&tx, &PEER_ACCT, &ZERO, &peer_moves).unwrap()).unwrap();
        b.transaction(&Transaction {
            salt,
            legs: vec![
                StepLeg { key: PEER_ACCT, commitment: ZERO, moves: peer_moves, auth: Auth::Signed(sig) },
                StepLeg { key: acct_expected, commitment: post, moves: prog_moves, auth: Auth::Claimed },
            ],
            ..Transaction::default()
        })
        .unwrap();
        (b, tx)
    };
    let (b, tx) = make_batch(salt_tag);
    assert_eq!(tx, tx_expected, "witness tx must match tx_of(salt, [peer, acct])");
    let tape = b.proving_tape();
    assert_eq!(tape.claims.len(), 1);
    let claim = &tape.claims[0];

    // Second valid batch with identical (pre, post, moves, key, nonce, slot, inst) and different tx,
    // to verify ClosingBook lane 18 refuses cross-transaction replay of a bound proof!
    let (b_other_tx, tx_other) = make_batch(salt_tag.wrapping_add(100));
    assert_ne!(tx_other, tx_expected);
    let tape_other = b_other_tx.proving_tape();
    let claim_other = &tape_other.claims[0];

    // Run ClosingBook lane 18 (`Shown::Bound`) and all negative refusals on real batch children.
    let vm = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let keys = Keys::read(&vm.join("verifier")).unwrap();
    let (batch_child, after) = b.prove_child("open", [9; 32]).unwrap();
    batch_child.holds().unwrap();
    let (batch_child_other, _) = b_other_tx.prove_child("open", [10; 32]).unwrap();
    batch_child_other.holds().unwrap();

    // Lane 14 (`Shown::Proven`) must REFUSE a boundKey leg!
    assert!(
        closing_book().run(&inst, &keys, &batch_child, &[Shown::Proven(claim, &leg)]).is_err(),
        "lane 14 (Shown::Proven) must refuse a boundKey leg"
    );
    // Corrupted proof must be REFUSED by ClosingBook lane 18!
    assert!(
        closing_book().run(&inst, &keys, &batch_child, &[Shown::Bound(claim, &bad_leg)]).is_err(),
        "corrupted proof must be refused by ClosingBook lane 18"
    );
    // Wrong instance must be REFUSED by ClosingBook lane 18!
    let mut bad_inst = inst;
    bad_inst[0] ^= 1;
    assert!(
        closing_book().run(&bad_inst, &keys, &batch_child, &[Shown::Bound(claim, &leg)]).is_err(),
        "wrong instance must be refused by ClosingBook lane 18"
    );
    // Cross-transaction replay (valid batch with different tx) must be REFUSED by Place.tx check!
    assert!(
        closing_book()
            .run(&inst, &keys, &batch_child_other, &[Shown::Bound(claim_other, &leg)])
            .is_err(),
        "cross-transaction replay with different tx must be refused by ClosingBook lane 18"
    );

    // Honest ClosingBook lane 18 discharge!
    let closed = closing_book()
        .run(&inst, &keys, &batch_child, &[Shown::Bound(claim, &leg)])
        .unwrap();
    assert_eq!(closed.statement.outcome, SemOutcome::Ok);
    assert_eq!(closed.activation_counts[18], 1);
    assert_eq!(closed.statement.outs[1..5], ZERO);
    assert_eq!(closed.statement.settled_root, after.root());
    let closed_counts = SemTileCounts::of(&closed);
    let fits_closing_room = closed_counts.fits(&closing_room());
    println!(
        "ClosingBook lane-18 run PASSED: main_block_words={}, closed_arena_words={}, region7_acts={}, fits_standard_closing_room={}",
        main_block_words,
        closed_counts.arena_words,
        closed_counts.activations[7],
        fits_closing_room
    );

    // Wire transport (`SSQPRG01..03`) + ProgramCall admission checks when the proof fits the wire
    // budget; unwrapped R_step books exceed `root_room().arena_words` and require a recursive
    // wrapper (such as `closing::cpi`) for L1 settlement — see `docs/guide/rv-kv.md`.
    match leg.node_bytes() {
        Ok(wire) => {
            println!("rvcfg ProgramCall wire: {} bytes", wire.len());
            let call = ProgramCall::from_node_bytes(&wire).unwrap();
            call.check_node(&inst, claim).unwrap();

            let mut broken_wire = wire.clone();
            let absorbed_at = u64::from_le_bytes(wire[40..48].try_into().unwrap()) as usize;
            if 8 + 8 * absorbed_at < broken_wire.len() {
                broken_wire[8 + 8 * absorbed_at] ^= 1;
                if let Ok(broken_call) = ProgramCall::from_node_bytes(&broken_wire) {
                    assert!(
                        broken_call.check_node(&inst, claim).is_err(),
                        "flipped proof byte must be refused"
                    );
                }
            }
            assert!(call.check_node(&bad_inst, claim).is_err(), "wrong instance must be refused");
            if let Claim::Leg {
                tx: c_tx,
                key: c_key,
                commitment: c_com,
                moves: c_moves,
                before: c_before,
                vk: c_vk,
                nonce: c_nonce,
                slot: c_slot,
            } = *claim
            {
                let mut wrong_tx = c_tx;
                wrong_tx[0] ^= 1;
                assert!(call.check_node(&inst, &Claim::Leg { tx: wrong_tx, key: c_key, commitment: c_com, moves: c_moves, before: c_before, vk: c_vk, nonce: c_nonce, slot: c_slot }).is_err());
                assert!(call.check_node(&inst, &Claim::Leg { tx: c_tx, key: c_key, commitment: c_com, moves: c_moves, before: c_before, vk: c_vk, nonce: c_nonce + 1, slot: c_slot }).is_err());
                assert!(call.check_node(&inst, &Claim::Leg { tx: c_tx, key: c_key, commitment: c_com, moves: c_moves, before: c_before, vk: c_vk, nonce: c_nonce, slot: c_slot + 1 }).is_err());
                let mut wrong_key = c_key;
                wrong_key[0] ^= 1;
                assert!(call.check_node(&inst, &Claim::Leg { tx: c_tx, key: wrong_key, commitment: c_com, moves: c_moves, before: c_before, vk: c_vk, nonce: c_nonce, slot: c_slot }).is_err());
                let mut wrong_com = c_com;
                wrong_com[0] ^= 1;
                assert!(call.check_node(&inst, &Claim::Leg { tx: c_tx, key: c_key, commitment: wrong_com, moves: c_moves, before: c_before, vk: c_vk, nonce: c_nonce, slot: c_slot }).is_err());
                let wrong_moves = Moves { lamports: c_moves.lamports + 1, ..c_moves };
                assert!(call.check_node(&inst, &Claim::Leg { tx: c_tx, key: c_key, commitment: c_com, moves: wrong_moves, before: c_before, vk: c_vk, nonce: c_nonce, slot: c_slot }).is_err());
            }
            closing_book()
                .run(&inst, &keys, &batch_child, &[Shown::Transmitted(claim, &call)])
                .unwrap();

            if std::env::var_os("SSQ_FULL_CLOSING").is_some() && fits_closing_room {
                let root = FoldBook::read_root(vm, &keys).unwrap();
                let mut expected = RootStatement::from_told(&tape.told().unwrap()).unwrap();
                expected.claims = [0; 4];
                let frame: Frame = RootPublicFrame {
                    pre_root: expected.pre,
                    post_root: expected.post,
                    inputs_chain: expected.inputs,
                    exits_root: expected.exits,
                    ..Default::default()
                }
                .to_decider_words(inst, 0, [0; 6])
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
                let opening = Opening1::EVERYDAY;
                let evidence = [Discharge::Bound(&leg)];
                let mut n = 10u8;
                let (receipt, told) = Settlement::prove_closed(
                    root,
                    &keys,
                    opening,
                    &frame,
                    [(&tape, "open", evidence.as_slice())],
                    || {
                        n += 1;
                        [n; 32]
                    },
                )
                .unwrap();
                assert!(told.claims.is_empty());
                let pin = registration().to_mosvk_bytes();
                receipt.verify_closed(root, &keys, opening, &expected, &frame, &pin).unwrap();
                receipt.last.verify().unwrap();
                println!(
                    "VERIFIED FULL L1 ROOT RECEIPT for RVCFGK01 bound guest! vk={:?}, cash={}, amount={}, receipt_words={}",
                    vk,
                    cash,
                    amount,
                    receipt.last.words().unwrap().len()
                );
            } else {
                println!(
                    "VERIFIED RVCFGK01 bound guest + ClosingBook lane 18 + ProgramCall + all tamper refusals! vk={:?}, cash={}, amount={}",
                    vk, cash, amount
                );
            }
        }
        Err(StepError::Shape("program proof too large")) => {
            assert!(
                !fits_closing_room,
                "unwrapped RVCFGK01 proof fit closing::room() yet failed ProgramCall wire limit"
            );
            println!(
                "VERIFIED RVCFGK01 bound guest + ClosingBook lane 18 + all tamper refusals (unwrapped main_block={} words exceeds ProgramCall / closing::room(); wrap via closing::cpi for L1 settlement)! vk={:?}, cash={}, amount={}",
                main_block_words, vk, cash, amount
            );
        }
        Err(e) => panic!("unexpected node_bytes() error: {e:?}"),
    }
}
