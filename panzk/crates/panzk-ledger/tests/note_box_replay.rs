// SPDX-License-Identifier: AGPL-3.0-or-later
//! A single local payment, read back by NoteBoxReplay. Keep the batch, paired proof,
//! logical tables and public record together. No cluster, indexer or saved fixture.
#![cfg(feature = "full")]

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::process::Command;

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_ledger::sem_vm::{SemPlainTable, SemProveInput, SemProveOptions};
use panzk_ledger::solana_squared::evm_onboarding::memo_digest;
use panzk_ledger::solana_squared::note_box::{self, NoteBox};
use panzk_ledger::solana_squared::shielded_amm::{self as amm, Opening, Shielded, ShieldedKey};
use panzk_ledger::solana_squared::step::claims::Claim;
use panzk_ledger::solana_squared::step::closing::{self, Shown, closing_book};
use panzk_ledger::solana_squared::step::fold::{FOLD_OPENING, Keys};
use panzk_ledger::solana_squared::step::{self, Auth, Batch, Ledger, Moves, Root, StepLeg, Transaction};
use panzk_ledger::solana_squared::NATIVE;

const INST: Root = [5, 6, 7, 8];
const NOTES: Root = [8, 1, 2, 3];

fn words(path: &Path, data: &[u64]) {
    let mut out = BufWriter::new(File::create(path).unwrap());
    for w in data {
        out.write_all(&w.to_le_bytes()).unwrap();
    }
    out.flush().unwrap();
}

// The logical ranges index table.words before the commitment's cuts.
fn table(dir: &Path, name: &str, t: &SemPlainTable) {
    let s = &t.shape;
    assert!(!s.outerlab_pad && s.tiles.is_some());
    let mut meta = File::create(dir.join(format!("{name}.layout"))).unwrap();
    let lg = |x: Option<usize>| x.map_or("-".into(), |k| k.to_string());
    writeln!(meta, "{} {} {} {}", t.words.len(), s.arena.unwrap().log_k,
        s.hash_log_instances.unwrap(), lg(s.intmul_log_n)).unwrap();
    writeln!(meta, "{}", s.region_lane_vars.iter().copied().map(lg).collect::<Vec<_>>().join(" ")).unwrap();
    for seg in t.layout.segments() {
        let r = t.layout.word_range(t.layout.id(&seg.name).unwrap());
        writeln!(meta, "{} {} {}", seg.name, r.start, r.len()).unwrap();
    }
    eprintln!("{name}: {} words, {} segments", t.words.len(), t.layout.segments().len());
    words(&dir.join(format!("{name}.bin")), &t.words);
}

fn leg(claim: &Claim) -> [Root; 8] {
    let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = claim else { panic!("expected leg") };
    let blocks = [*tx, *key, *commitment, moves.words(), *before, *vk, INST, [1, *nonce, *slot, 0]];
    assert_eq!(Some(step::chain(&blocks)), claim.digest(&INST));
    blocks
}

fn capture(dir: &Path) {
    let verifier = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let shape = closing::descriptor(&verifier, note_box::SHAPE).unwrap();
    assert_eq!(shape.digest(), note_box::NOTE_BOX_SHAPE);
    let keys = Keys::read(&verifier).unwrap();

    let sk = [0x2b; 32];
    let wallet = Wallet::from_seed(&[0x6b; 32], &pool5_pk_prf(&sk));
    let payee = wallet.address(&wallet.index(&[1; 8]));
    let (note, record) = amm::pay_to(&payee, NATIVE, 2_000_001, &[0x55; 32]).unwrap();
    assert_eq!(record.open(&wallet, &sk).unwrap().note, note);
    let memo = memo_digest(&record.kem[..], &record.body);
    let b = NoteBox { notes: NOTES, note: note.commitment(), lamports: note.amount, fee: 5_000, memo };
    assert_ne!(memo, [0; 32]);
    assert!(b.accepts_record(Some(&record)) && !b.accepts_record(None));
    fs::write(dir.join("invoice.bin"), b.to_bytes()).unwrap();
    fs::write(dir.join("record.bin"), [&record.cm[..], &record.kem[..], &record.body[..]].concat()).unwrap();

    let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: None };
    let vk = step::short(&key.digest());
    let notes = Shielded::new(key, INST, NOTES, 0);
    let ledger = Ledger::genesis(vec![
        (b.address(), step::account(&b.vk(), &b.commitment())),
        (NOTES, step::account(&vk, &notes.commitment())),
    ], &[b.vk()]).unwrap();
    let mut batch = Batch::new(INST, &ledger);
    batch.deposit(b.address(), b.lamports + b.fee).unwrap();
    let opening = Opening { exits: vec![], keys: vec![b.address(), NOTES] };
    let made = notes.shield(vec![note], 0, opening, batch.ledger().slot).unwrap();
    assert_eq!(made.moved, [b.lamports as i64, 0]);
    batch.transaction(&Transaction {
        salt: amm::shield_salt(&[note], 0),
        fee: b.fee,
        legs: vec![
            StepLeg { key: b.address(), commitment: b.commitment(), moves: Moves::lamports(-b.takes().unwrap()), auth: Auth::Claimed },
            StepLeg { key: NOTES, commitment: made.after.commitment(), moves: Moves::lamports(made.moved[0]), auth: Auth::Claimed },
        ],
        ..Transaction::default()
    }).unwrap();

    let tape = batch.proving_tape();
    let [debit, credit] = &tape.claims[..] else { panic!("expected exactly two claims") };
    let Claim::Leg { key, nonce, slot, .. } = debit else { panic!("expected debit") };
    assert_eq!(*nonce, 0);
    let mut changed = credit.clone();
    let Claim::Leg { moves, .. } = &mut changed else { panic!("expected credit") };
    moves.lamports -= 1;
    assert!(b.check_paired(debit, Some(&changed)).is_err());
    let batch = tape.prove_child("open", [1; 32]).unwrap();
    batch.holds().unwrap();
    let proven = b.prove_paired(&INST, debit, credit, &shape, [2; 32]).unwrap();
    proven.proof.verify().unwrap();
    // prove_paired consumes its execution. Replay the same deterministic inputs
    // and require the very statement and room of the proof used below.
    let exec = b.execute(&INST, key, *nonce, *slot).unwrap();
    assert_eq!(exec.statement, proven.proof.statement);
    let plain = note_box::book().assemble_with_room(&exec, note_box::room()).unwrap();
    assert_eq!(plain.shape, proven.proof.proof.trace_shape);
    table(dir, "box", &plain);
    for (name, text) in proven.proof.files().unwrap() {
        fs::write(dir.join(name), text).unwrap();
    }
    words(&dir.join("descriptor.bin"), shape.words());
    words(&dir.join("absorbed.bin"), &proven.proof.streams().unwrap()[0]);
    fs::write(dir.join("box.statement"), exec.statement.to_bytes()).unwrap();
    fs::write(dir.join("batch.statement"), batch.statement().to_bytes()).unwrap();

    let shown = [Shown::Paired(debit, &proven, credit)];
    let c = closing_book().run(&INST, &keys, &batch, &shown).unwrap();
    let left = credit.digest(&INST).unwrap();
    assert_eq!(c.statement.outs[1..5], step::chain(&[left]));
    let start = 2 * c.arena_words[2] as usize;
    assert_eq!(c.arena_words[start], 21);
    let base = c.arena_words[start + 4 + 8 * 4];
    assert_ne!(base, c.arena_words[0]);
    let mut evidence = vec![base];
    evidence.extend(INST);
    evidence.extend(keys.digest());
    evidence.extend(leg(debit).as_flattened());
    evidence.extend(leg(credit).as_flattened());
    evidence.extend(batch.claims.as_flattened());
    evidence.extend(left);
    words(&dir.join("pair.bin"), &evidence);
    fs::write(dir.join("closing.statement"), c.statement.to_bytes()).unwrap();
    // Run the normal transparent receiver over this exact table. The Lean
    // comparison below inspects the closing interface, not every verifier row.
    let program = closing_book().program();
    let plain = program.assemble_with_room(&c, &closing::room()).unwrap();
    table(dir, "closing", &plain);
    let statement = c.statement;
    let proof = program.prove(
        SemProveInput::PlainTable { statement: &statement, table: plain },
        &SemProveOptions::new(FOLD_OPENING.policy(), [3; 32]),
    ).unwrap();
    assert_eq!(proof.trace_shape, program.shape_in_room(&closing::room()));
    program.verify(&statement, &proof, &FOLD_OPENING.policy()).unwrap();
    eprintln!("Verified the batch, NoteBox and closing on the captured pair.");
}

#[test]
#[ignore = "local Rust + Lean replay, scripts/check-note-box-replay.sh"]
fn paired_invoice_matches_lean() {
    let lane = std::env::var("SWARM_LANE").unwrap_or_else(|_| "note-box-replay".into());
    let dir = Path::new(&std::env::var_os("HOME").unwrap()).join("claude-tmp").join(lane)
        .join(format!("pair-{}", std::process::id()));
    fs::create_dir_all(dir.parent().unwrap()).unwrap();
    fs::create_dir(&dir).unwrap();
    eprintln!("NoteBox replay in {}", dir.display());
    capture(&dir);
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../scripts/check-note-box-replay.sh");
    assert!(Command::new("bash").arg(script).arg(&dir).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}
