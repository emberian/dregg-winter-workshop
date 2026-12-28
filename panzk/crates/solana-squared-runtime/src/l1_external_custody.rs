// SPDX-License-Identifier: AGPL-3.0-or-later
//! A custody vault's batch from its inbox to its payout, by a last proof of the custody book.
//!
//! The vault is the one Lean writes, opened with the name of the circuit that `solift/last-proof-custody` wrote its verifier for. Two entries are in its
//! inbox: lamports, and tokens, which the ledger gives back whole. The batch takes both, its proof is made, and the last proof of that; the verifier checks it in
//! its calls; and once the force window has passed the vault settles, with no committee, and pays the tokens out of the tree that the run made.
use super::*;
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use clean::{ExitLeaf, Kind};
use dsig_lastproof::{circuit::Circuit, prover::Plan, wired};
use dsig_solana_wire::bridge_vault::InboxRecordV3;
use dsig_solana_wire::claim_run::dg;
use panzk_zkvm::solana_squared::step::closed::custody::{Custody, opening};
use panzk_zkvm::solana_squared::step::closed::{Closed, custody_room::ROOM};
use panzk_zkvm::solana_squared::step::last_wire::LastOpening;
use panzk_zkvm::solana_squared::step::Batch;
use crate::l1::litesvm_backend::Spent;
use std::time::Instant;

// spent(program) keeps every successful transaction. Only the list of calls is
// filtered by program. Per-call CU exclude the system and budget instructions.
#[derive(Debug, Default)]
struct Cost {
    total_txs: usize,
    verifier_txs: usize,
    total_cu: u64,
    wire_bytes: usize,
    stage_writes: usize,
    stage_cu: u64,
    verify_cu: u64,
    receipt_close_cu: u64,
}

fn proof_cost(txs: &[Spent]) -> Cost {
    let mut cost = Cost { total_txs: txs.len(), ..Cost::default() };
    for tx in txs {
        cost.total_cu += tx.units;
        cost.wire_bytes += tx.bytes;
        cost.verifier_txs += usize::from(!tx.ops.is_empty());
        for &(op, cu) in &tx.ops {
            match op {
                OP_STAGE_OPEN | OP_STAGE_WRITE | OP_STAGE_CLOSE => {
                    cost.stage_writes += usize::from(op == OP_STAGE_WRITE);
                    cost.stage_cu += cu;
                }
                2 => cost.receipt_close_cu += cu,
                _ => cost.verify_cu += cu,
            }
        }
    }
    cost
}

#[test]
fn settlement_cost_counts_transactions_once() {
    let tx = |units, ops| Spent { units, fee: 5_000, bytes: 100, ops };
    let c = proof_cost(&[
        tx(30, vec![(OP_STAGE_OPEN, 8), (OP_STAGE_WRITE, 12)]),
        tx(51, vec![(0, 50)]),
        tx(71, vec![(1, 70)]),
        tx(8, vec![(OP_STAGE_CLOSE, 7)]),
        tx(40, vec![]), // vault settlement, no verifier call
        tx(6, vec![(2, 5)]),
    ]);
    assert_eq!((c.total_txs, c.verifier_txs, c.wire_bytes), (6, 5, 600));
    assert_eq!((c.stage_writes, c.stage_cu, c.verify_cu, c.receipt_close_cu), (1, 27, 120, 5));
    assert_eq!(c.total_cu, 206);
}

const LAMPORTS: u64 = 12_000_000;
const TOKENS: u64 = 2_000;

#[test]
#[ignore = "proves a last proof of 2^18 rows: 26 GB"]
fn a_custody_batch_settles_by_the_proof_of_its_own_run() {
    let artifact = |name: &str| {
        let at = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts").join(name);
        std::fs::read(&at).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all solift/last-proof-custody)", at.display()))
    };
    let circuit = Circuit::read(&artifact("last_proof.rows")).unwrap();
    let plan = String::from_utf8(artifact(&format!("wired-{}.plan", circuit.k))).unwrap();
    let state: usize = plan.lines().nth(2).unwrap().split(' ').nth(3).unwrap().parse().unwrap();
    let key = wired::Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
    let verifier = artifact("last_proof.so");
    assert_eq!(hex::encode(key.name), String::from_utf8(artifact("last_proof.name")).unwrap().trim(), "the name is the circuit's");
    let cap = key.cap();
    assert!(verifier.windows(cap.len()).any(|w| w == cap.as_slice()), "and the program is of that circuit");

    // The network, and a vault that keeps the circuit's name.
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = (key.name, [0xE3; 32], [0x5E; 32]);
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let (v, payer) = (l.vault_address, l.payer().unwrap().pubkey().to_bytes());

    // What comes in.
    let mint = m.dregg_mint().unwrap();
    let source = associated_token_address(&payer, &mint);
    let tokens = || u64_at(&l.account(&source.into()).unwrap().unwrap().data, 64).unwrap();
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    let recipient = m.finder_pubkey().unwrap();
    l.enqueue(Kind::Deposit, recipient, LAMPORTS, None, &[], None).unwrap();
    l.enqueue(Kind::Deposit, recipient, TOKENS, None, &[], Some((mint, source))).unwrap();
    assert_eq!(tokens(), 5_000 - TOKENS);
    let records: Vec<InboxRecordV3> = (0..2)
        .map(|i| l.inbox_record(i).unwrap())
        .map(|r| InboxRecordV3 {
            seq: r.seq,
            posted_slot: r.posted_slot,
            mint: r.mint,
            amount: r.amount,
            refund_to: r.refund,
            l2_recipient: r.recipient,
            kind: r.kind as u32,
            decimals: r.decimals,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &r.payload),
            chain: r.chain,
        })
        .collect();

    // The batch that takes both, and what the vault is told of it.
    let ledger = m.genesis_ledger().unwrap();
    let names = opening(&v, [0x21; 50]);
    let mut b = Batch::new(names.instance(), &ledger);
    b.deposit_back(dg(&recipient), LAMPORTS, dg(&records[0].refund_to)).unwrap();
    b.tokens(dg(&recipient), TOKENS, dg(&records[1].refund_to), dg(&mint), records[1].decimals).unwrap();
    let closed = Closed::new(b, names, &[]).unwrap();
    let post = ledger_run::bytes(&closed.ledger().root());
    let head = l.head().unwrap();
    l.warp_slots(head.force + 1).unwrap();
    let exits = [ExitLeaf { mint, amount: TOKENS, decimals: records[1].decimals.into(), recipient: payer, call_hash: [0; 32] }];
    let frame = l.settlement_frame(post, &exits, 2, None).unwrap();
    let custody = Custody::new(closed, v, records, [0; 32], frame.statement.l1_ref_slot).unwrap();
    assert_eq!(custody.statement(), frame.statement, "the run's statement is the one the node makes of the vault");

    // Its proof, and the last proof of that.
    let clock = Instant::now();
    let room = ROOM.counts().unwrap();
    let (wire, _) = custody.prove_last_wire(LastOpening::ROOM, &room, [5; 32]).unwrap();
    let streams = wire.streams().unwrap();
    eprintln!("{:.1?}: the batch, its proof, and the streams of {:?} words", clock.elapsed(), streams.each_ref().map(Vec::len));
    let (table, statement) = key.circuit.fill(&streams).unwrap_or_else(|e| {
        let allocated = key.circuit.streams.each_ref().map(|s| s.at.len());
        panic!("fill {} failed: {e}. Check the recorded shape against the prover. Supplied {:?}, circuit slots {allocated:?}",
            hex::encode(key.name), streams.each_ref().map(Vec::len))
    });
    let said = wired::statement_bytes(&statement);
    assert_eq!(said[..256], frame.bytes(), "the public words are the vault's");
    assert_eq!(said[256..], [0; 56]);
    // A changed inner proof is no witness: the root after or the exits' root in what its transcript absorbed, or a word of a leaf of its trees.
    for (stream, at) in [(0, key.circuit.statement[8] as usize), (0, key.circuit.statement[16] as usize), (3, 5)] {
        let mut forged = streams.clone();
        forged[stream][at] ^= 1;
        assert!(key.circuit.fill(&forged).is_err(), "word {at} of stream {stream} of the inner proof");
    }
    let clock = Instant::now();
    let proof = [said, wired::prove(&key, &table, &statement)].concat();
    drop(table);
    eprintln!("{:.1?}: the last proof, {} bytes", clock.elapsed(), proof.len());

    // Another frame under this proof, one bit of each word after the vault's key, and a changed proof under this frame: the verifier writes no receipt.
    let refused = |bytes: &[u8]| {
        let e = l.verify_external(bytes, state, false).unwrap_err();
        assert!(e.contains("verifier phase"), "{e}");
    };
    for word in 4..32 {
        let mut forged = proof.clone();
        forged[8 * word] ^= 1;
        refused(&forged);
    }
    let mut forged = proof.clone();
    *forged.last_mut().unwrap() ^= 1;
    refused(&forged);
    // Nor does the path that settles pay on either: a frame that takes the whole reserve out, and the changed proof.
    let before = l.vault_data().unwrap();
    assert!(l.verify_and_settle(&frame, &forged, state).unwrap_err().contains("verifier phase"));
    let greedy = clean::Frame { statement: vault::SettleStatementV3 { exits_sol_total: LAMPORTS, ..frame.statement }, ..frame };
    let mut forged = proof.clone();
    forged[..256].copy_from_slice(&greedy.bytes());
    assert!(l.verify_and_settle(&greedy, &forged, state).unwrap_err().contains("verifier phase"));
    assert_eq!(l.vault_data().unwrap(), before, "the vault has not moved");

    // The vault settles by the receipt, and the tokens leave by the tree.
    let decider_id = m.custody.as_ref().unwrap().decider;
    let payer_pk = l.payer().unwrap().pubkey();
    let spent_before = l.rpc.spent(&decider_id).len();
    let fees_before = l.rpc.fees_paid(&payer_pk);
    let units = l.verify_and_settle(&frame, &proof, state).unwrap();
    let fees_used = l.rpc.fees_paid(&payer_pk) - fees_before;
    let ran_txs: Vec<_> = l.rpc.spent(&decider_id).into_iter().skip(spent_before).collect();
    let ran: Vec<_> = ran_txs.iter().flat_map(|tx| tx.ops.iter().copied()).collect();
    let Cost { total_txs, verifier_txs, total_cu, wire_bytes, stage_writes, stage_cu, verify_cu, receipt_close_cu } =
        proof_cost(&ran_txs);
    assert_eq!(stage_writes, proof.len().div_ceil(WRITE_SIZE));
    assert_eq!(ran.iter().filter(|&&(op, _)| op == 2).count(), 1, "one receipt closed");
    assert_eq!(fees_used, ran_txs.iter().map(|tx| tx.fee).sum::<u64>());
    // This two-entry fixture bundles both inbox closes into the settlement.
    let vault = l.rpc.spent(&l.program_id);
    let settled = &vault[spent_before..];
    assert_eq!(settled.len(), total_txs);
    assert_eq!(settled.iter().flat_map(|tx| &tx.ops).filter(|&&(op, _)| op == vault::OP_SETTLE).count(), 1);
    assert_eq!(total_txs, verifier_txs + 1);
    assert_eq!(ran_txs.iter().filter(|tx| tx.ops.is_empty()).map(|tx| tx.units).sum::<u64>(), units);
    eprintln!(
        "Custody 1-batch LastProof measured (LiteSVM, {} B, WRITE_SIZE={WRITE_SIZE}): \
         total_txs={total_txs} (stage_writes={stage_writes}, verifier_txs={verifier_txs}, settle_txs=1), wire_bytes={wire_bytes}, \
         stage_cu={stage_cu}, verify_cu={verify_cu}, receipt_close_cu={receipt_close_cu}, settle_cu={units}, \
         total_cu={total_cu}, fees_lamports={fees_used}; ops={ran:?}",
        proof.len(),
    );
    let head = l.head().unwrap();
    assert_eq!((head.state, head.consumed, head.batch, head.reserve), (post, 2, 1, LAMPORTS));
    l.claim_exit(0, &exits, 0, Some(source)).unwrap();
    assert_eq!(tokens(), 5_000);
    assert!(l.claim_exit(0, &exits, 0, Some(source)).is_err(), "an exit is paid once");
}
