// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the actual proof buffer, verifier and clean custody programs.
use super::*;
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use clean::{ExitLeaf, Kind};
use panzk_zkvm::solana_squared::slot_encrypt::{
    GgmTicketMaster, L1_WINDOW_LOG2_DEFAULT, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, Setup,
    l1_entry_header, l1_window_of_slot, seal_l1_window_ticket,
};
use ssqbdec1::Circuit;

const SOL: u64 = 1_500_000;
const CALL: u64 = 4_000_000;
const ESCAPE: u64 = 1_000_000;

// These test circuits cover the transport. Two gates constrain
// public words 20 and 21 (count/decimals and amount). Two more check the
// witness against both halves of the public frame in the binary tower.
fn circuit(count_or_decimals: u64, amount: u64) -> Circuit {
    let mut m = [[Ext3::ZERO; 256]; 4];
    for (g, value) in [count_or_decimals, amount].into_iter().enumerate() {
        m[2][4 * (2 * (20 + g) + 1) + g] = Ext3::ONE;
        m[3][g] = Ext3([value, 0, 0]);
    }
    for j in 0..32 {
        m[j / 16][4 * (2 * j + 1) + 2] = weight(j);
    }
    m[2][2] = Ext3::ONE;
    m[0][3] = Ext3::ONE;
    m[1][3 + 4] = Ext3::ONE;
    m[2][3 + 8] = Ext3::ONE;
    m[3][3] = Ext3::ONE;
    Circuit(m)
}

fn weight(j: usize) -> Ext3 {
    Ext3([1 + j as u64, 3, 5])
}

fn witness(frame: &[u8; 256]) -> [Ext3; 32] {
    let word = |j| Ext3([u64_at(frame, 8 * j).unwrap(), 0, 0]);
    let mut half = [Ext3::ZERO; 2];
    for j in 0..32 {
        half[j / 16] += weight(j) * word(j);
    }
    let mut w = [Ext3::ZERO; 32];
    w[0] = half[0] * half[1];
    w[1] = w[0] * word(0) + Ext3::ONE;
    w
}

// A rejected transaction also pays a fee. Compare the payer's balance net
// of all fees so a stranded account of any size fails the assertion.
fn funds(l: &InMemoryLiteSvmL1) -> u64 {
    let payer = l.payer().unwrap().pubkey();
    l.balance(payer.as_array()).unwrap() + l.rpc.fees_paid(&payer)
}

fn account(l: &InMemoryLiteSvmL1, key: Address) -> L1Account {
    l.account(&key.into()).unwrap().unwrap()
}

fn receipt(l: &InMemoryLiteSvmL1, at: Address, proof: &[u8], key: Address) {
    let a = account(l, at);
    let payer = l.payer().unwrap().pubkey();
    let verifier = Pubkey::new_from_array(l.settings().unwrap().programs.decider);
    let (_, _, buffer, _) = proof_accounts(&payer, &verifier, &sha256(proof)).unwrap();
    assert!(l.account(&buffer).unwrap().is_none());
    assert_eq!(a.owner, l.settings().unwrap().programs.decider);
    assert_eq!(a.data.len(), 448);
    assert_eq!(u64_at(&a.data, 0).unwrap(), CHECKED);
    assert_eq!(a.data[8..40], key);
    assert_eq!(a.data[40..72], buffer.to_bytes());
    assert_eq!(a.data[72..104], sha256(&proof[..ssqbdec1::HEADER]));
    assert_eq!(a.data[104..136], payer.to_bytes());
    assert_eq!(a.data[136..392], proof[..256]);
    assert_eq!(a.data[392..], [0; 56]);
}

// Bypass the client's receipt preflight, so the rejection comes from
// vault_node.so. Stm.refusal encodes check n as Custom(n + 1).
fn refused_settle(l: &InMemoryLiteSvmL1, at: Address, check: u32) {
    let payer = l.payer().unwrap();
    let v = l.vault_address;
    let out = l.record(vault::OUTBOX_V3_SEED, 0);
    let accounts = vault::settle_v3_accounts(
        payer.pubkey().to_bytes(),
        v,
        at,
        out.to_bytes(),
        [0; 32],
        v,
        v,
    )
    .map(|m| AccountMeta {
        pubkey: m.pubkey.into(),
        is_signer: m.is_signer,
        is_writable: m.is_writable,
    });
    let ix = l.ix(accounts.into(), vault::encode_settle_v3(None));
    let before = l.vault_data().unwrap();
    let err = l.send(&[ix], &[payer], HEAVY_UNITS).unwrap_err();
    assert!(err.contains(&format!("Custom({})", check + 1)), "{err}");
    assert_eq!(l.vault_data().unwrap(), before);
    assert!(l.account(&out).unwrap().is_none());
}

fn reject_bad_proofs(
    l: &InMemoryLiteSvmL1,
    m: &NetworkManifest,
    frame: &clean::Frame,
    proof: &[u8],
) {
    let before = funds(l);
    // Descriptor and first outer sumcheck word. Both must fail in call 1.
    for offset in [256, 400] {
        let mut bad = proof.to_vec();
        bad[offset] ^= 1;
        let err = l.verify_external(&bad, DECIDER_STATE, false).unwrap_err();
        assert!(err.contains("verifier phase 0:"), "{err}");
        assert_eq!(funds(l), before);
    }

    // Corrupt the last structure sibling and refresh its batch hash. This
    // reaches the fourth crank's Merkle checks with a consistent header.
    let mut bad = proof.to_vec();
    *bad.last_mut().unwrap() ^= 1;
    let batch = (bad.len() - ssqbdec1::HEADER) / ssqbdec1::CRANKS;
    let hash = sha256(&bad[bad.len() - batch..]);
    bad[ssqbdec1::HEADER - 32..ssqbdec1::HEADER].copy_from_slice(&hash);
    let err = l.verify_external(&bad, DECIDER_STATE, false).unwrap_err();
    assert!(err.contains("verifier phase 5:"), "{err}");
    assert_eq!(funds(l), before);

    // A different registration can prove this same frame. Even a checked
    // receipt from the right program cannot substitute for the pinned key.
    let mut other = circuit(3, SOL + CALL);
    other.0[3][3] = Ext3::ZERO;
    let mut w = witness(&frame.bytes());
    w[1] += Ext3::ONE;
    let id = other.key_id(sha256);
    let wrong = other.prove(sha256, id, &frame.bytes(), &w).unwrap();
    assert!(l.prove_decider_settlement(frame, &other, &w).is_err());
    let err = l.verify_external(&wrong, DECIDER_STATE, false).unwrap_err();
    assert!(err.contains("another proof or circuit"), "{err}");
    assert_eq!(funds(l), before);
    let mut alternative = m.clone();
    alternative.custody.as_mut().unwrap().batch_circuit = id;
    let prover = VaultClient::new(l.rpc.clone(), &alternative, l.payer.clone(), None).unwrap();
    let at = prover
        .verify_external(&wrong, DECIDER_STATE, false)
        .unwrap();
    receipt(l, at, &wrong, id);
    refused_settle(l, at, 309);
    prover.close_receipt(at).unwrap();
    assert_eq!(funds(l), before);
}

fn calls(l: &InMemoryLiteSvmL1, id: &Address) -> Vec<u8> {
    l.rpc
        .spent(id)
        .into_iter()
        .flat_map(|tx| tx.ops.into_iter().map(|(op, _)| op))
        .collect()
}

fn four_cranks_and_close(l: &InMemoryLiteSvmL1, id: &Address, start: usize, proof_len: usize) {
    let calls: Vec<_> = l
        .rpc
        .spent(id)
        .into_iter()
        .flat_map(|tx| tx.ops)
        .skip(start)
        .collect();
    let verify: Vec<_> = calls
        .iter()
        .copied()
        .filter(|&(op, _)| op < OP_STAGE_OPEN)
        .collect();
    let stage: Vec<_> = calls
        .iter()
        .copied()
        .filter(|&(op, _)| op >= OP_STAGE_OPEN)
        .collect();
    assert_eq!(verify.iter().map(|c| c.0).collect::<Vec<_>>(), [1, 3, 3, 3, 2]);
    let expected_writes = proof_len.div_ceil(WRITE_SIZE);
    assert_eq!(stage.iter().filter(|&&(op, _)| op == OP_STAGE_OPEN).count(), 1);
    assert_eq!(stage.iter().filter(|&&(op, _)| op == OP_STAGE_WRITE).count(), expected_writes);
    assert_eq!(stage.iter().filter(|&&(op, _)| op == OP_STAGE_CLOSE).count(), 1);
    let stage_cu: u64 = stage.iter().map(|&(_, cu)| cu).sum();
    let verify_cu: u64 = verify.iter().map(|&(_, cu)| cu).sum();
    eprintln!(
        "SSQBDEC1 measured (LiteSVM, {proof_len} B, WRITE_SIZE={WRITE_SIZE}): stage_txs={} ({expected_writes} writes, {stage_cu} CU), verify_ops={verify:?} ({verify_cu} CU), total_verifier_txs={}",
        stage.len(),
        calls.len()
    );
}

// Lose one reply either before or after the indicated instruction runs.
// A new client and a new RPC wrapper at every cut discard all local progress.
struct Cut {
    inner: Arc<LiteSvmRpc>,
    program: Pubkey,
    opcode: u8,
    after: bool,
    confirmed: bool,
}

impl L1Rpc for Cut {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.inner.accounts(keys)
    }

    fn finalized_accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.inner.finalized_accounts(keys)
    }

    fn finalized_naming(&self, key: &Pubkey, most: usize) -> Result<Vec<crate::l1::FinalizedTx>, String> {
        self.inner.finalized_naming(key, most)
    }

    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.inner.heads(keys, len)
    }

    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.inner.owned(program, len)
    }

    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        self.inner.rent_exempt_minimum(len)
    }

    fn latest_blockhash(&self) -> Result<Hash, String> {
        self.inner.latest_blockhash()
    }

    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let keys = tx.message.static_account_keys();
        if tx.message.instructions().iter().any(|ix| {
            keys[ix.program_id_index as usize] == self.program && ix.data.first() == Some(&self.opcode)
        }) {
            if self.after {
                self.inner.submit(tx)?;
            }
            return Err(Unlanded::Unanswered("lost reply".into()));
        }
        self.inner.submit(tx)
    }

    fn fate(&self, signature: &str, hash: &Hash) -> Result<Fate, String> {
        if self.confirmed && self.inner.naming(&self.program, 1)?.iter().any(|tx| {
            tx.signatures[0].to_string() == signature && tx.message.recent_blockhash() == hash
        }) {
            return Ok(Fate::Landed);
        }
        Ok(Fate::Open)
    }
}

fn restart_at_every_phase(
    l: &InMemoryLiteSvmL1,
    m: &NetworkManifest,
    frame: &clean::Frame,
    proof: &[u8],
) {
    let before = funds(l);
    let payer = l.payer().unwrap().pubkey();
    let verifier = Pubkey::new_from_array(l.settings().unwrap().programs.decider);
    let (_, _, buffer, state) = proof_accounts(&payer, &verifier, &sha256(proof)).unwrap();
    let cut = |program, opcode, after| {
        let rpc = Arc::new(Cut { inner: l.rpc.clone(), program, opcode, after, confirmed: false });
        let fresh = VaultClient::new(rpc, m, l.payer.clone(), None).unwrap();
        let e = fresh.verify_and_settle(frame, proof, DECIDER_STATE).unwrap_err();
        assert!(e.contains("lost reply") && e.contains("pending rent"), "{e}");
    };
    let held = |key| l.account(&key).unwrap().unwrap().lamports;
    let inbox_rent: u64 = (0..3)
        .map(|seq| held(l.record(vault::INBOX_V3_SEED, seq)))
        .sum();

    // A second payer was interrupted with *both* accounts funded. The
    // other payer's success must neither strand its rent nor be taken as its
    // own settlement confirmation.
    let rival_key = Arc::new(Keypair::new_from_array([0xbc; 32]));
    let rival_payer = rival_key.pubkey();
    l.airdrop(rival_payer.as_array(), 5_000_000_000).unwrap();
    let rival = VaultClient::new(l.rpc.clone(), m, Some(rival_key), None).unwrap();
    let rival_before = funds(&rival);
    let (_, _, rival_buffer, rival_state) = proof_accounts(&rival_payer, &verifier, &sha256(proof)).unwrap();
    assert_eq!(rival.crank_decider(proof, false).unwrap(), (rival_state.to_bytes(), false));
    assert_eq!(funds(&rival) + held(rival_buffer) + held(rival_state), rival_before);

    // A live verifier-owned staging buffer tagged with STAGE_MAGIC must never pass vault_node.so's OP_SETTLE.
    refused_settle(l, rival_buffer.to_bytes(), 307);

    cut(verifier, OP_STAGE_OPEN, false);
    assert_eq!(funds(l), before);
    assert!(l.account(&buffer).unwrap().is_none());
    cut(verifier, OP_STAGE_OPEN, true);
    assert_eq!(funds(l) + held(buffer), before);
    assert!(l.account(&state).unwrap().is_none());
    cut(verifier, OP_STAGE_WRITE, false);
    assert_eq!(funds(l) + held(buffer), before);
    cut(verifier, OP_STAGE_WRITE, true);
    assert_eq!(funds(l) + held(buffer), before);
    for (opcode, phase) in [(1, 3), (3, 4), (3, 5), (3, CHECKED)] {
        let staged = l.account(&state).unwrap();
        cut(verifier, opcode, false);
        assert_eq!(l.account(&state).unwrap(), staged);
        cut(verifier, opcode, true);
        assert_eq!(u64_at(&account(l, state.to_bytes()).data, 0).unwrap(), phase);
        assert_eq!(funds(l) + held(buffer) + held(state), before);
    }
    cut(verifier, OP_STAGE_CLOSE, false);
    assert_eq!(funds(l) + held(buffer) + held(state), before);
    cut(verifier, OP_STAGE_CLOSE, true);
    assert!(l.account(&buffer).unwrap().is_none());
    assert_eq!(funds(l) + held(state), before);
    let vault = l.program_id.into();
    cut(vault, 3, false);
    assert_eq!(l.head().unwrap().batch, frame.batch);
    cut(vault, 3, true);
    assert_eq!(l.head().unwrap().batch, frame.batch + 1);
    for seq in 0..3 {
        assert!(l.account(&l.record(vault::INBOX_V3_SEED, seq)).unwrap().is_none());
    }
    let out = l.record(vault::OUTBOX_V3_SEED, frame.batch);
    let after_settle = before + inbox_rent;
    assert_eq!(funds(l) + held(state) + held(out), after_settle);

    // Submit the accepted instruction again, once with the checked receipt
    // still funded, once after cleanup. A fresh hash and signature exclude
    // transaction-cache deduplication as the reason the vault cannot pay twice.
    let accepted = l.rpc.naming(&vault, 1).unwrap().pop().unwrap();
    let reject_replay = || {
        let mut message = accepted.message.clone();
        message.set_recent_blockhash(l.rpc.latest_blockhash().unwrap());
        let replay = VersionedTransaction::try_new(message, &[l.payer().unwrap()]).unwrap();
        assert_ne!(replay.signatures[0], accepted.signatures[0]);
        let vault_data = l.vault_data().unwrap();
        let outbox = account(l, out.to_bytes());
        let rejected = l.rpc.submit(&replay).unwrap_err();
        assert!(matches!(rejected, Unlanded::Refused(_)), "{rejected}");
        assert_eq!(l.vault_data().unwrap(), vault_data);
        assert_eq!(account(l, out.to_bytes()), outbox);
    };
    reject_replay();

    // A confirmed advance and a live receipt coexist. Losing the refund
    // twice (first before, then after its effect) cannot trigger another pay.
    cut(verifier, 2, false);
    assert_eq!(funds(l) + held(state) + held(out), after_settle);
    cut(verifier, 2, true);
    assert!(l.account(&state).unwrap().is_none());
    reject_replay();
    assert_eq!(funds(l) + held(out), after_settle);
    let e = l.verify_and_settle(frame, proof, DECIDER_STATE).unwrap_err();
    assert!(e.contains("unconfirmed") && e.contains("accounts cleared"), "{e}");
    assert!(l.account(&buffer).unwrap().is_none());
    assert!(l.account(&state).unwrap().is_none());
    assert_eq!(calls(l, &l.program_id), [1, 2, 2, 2, 3, 5, 5, 5]);
    let e = rival.verify_and_settle(frame, proof, DECIDER_STATE).unwrap_err();
    assert!(e.contains("unconfirmed") && e.contains("accounts cleared"), "{e}");
    assert_eq!(funds(&rival), rival_before);
    assert!(l.account(&rival_buffer).unwrap().is_none());
    assert!(l.account(&rival_state).unwrap().is_none());
    let verify_ops: Vec<u8> = calls(l, verifier.as_array())
        .into_iter()
        .filter(|&op| op < OP_STAGE_OPEN)
        .collect();
    assert_eq!(verify_ops, [1, 1, 3, 3, 3, 2, 2]);
    assert_eq!(calls(l, &l.program_id), [1, 2, 2, 2, 3, 5, 5, 5]);
    assert_eq!(funds(l) + held(out), after_settle);
}

fn noncurrent_header(l: &InMemoryLiteSvmL1, circuit: &Circuit) {
    use panzk_zkvm::solana_squared::solana_key;

    let before = funds(l);
    let exits = [
        Exit::pay([0xa1; 32], SOL),
        Exit::pay([0xa2; 32], 1),
        Exit::pay([0xa3; 32], CALL - 1),
    ];
    let crossings = exits.each_ref().map(Exit::crossing);
    let leaves = clean::leaves(&exits).unwrap();
    let bank = l.head().unwrap();
    assert!(!bank.frozen);
    let verifier = Pubkey::new_from_array(l.settings().unwrap().programs.decider);
    let payer = l.payer().unwrap().pubkey();
    let history = calls(l, &l.program_id);
    for future in [false, true] {
        let mut other = bank;
        if future {
            other.batch += 1;
        } else {
            other.state[0] ^= 1;
        }
        let frame = other.frame(l.vault_address, [0x71; 32], &leaves, other.total, other.tip, None, None).unwrap();
        let bytes = l.prove_decider_settlement(&frame, circuit, &witness(&frame.bytes())).unwrap();
        let (_, _, buffer, state) = proof_accounts(&payer, &verifier, &sha256(&bytes)).unwrap();
        assert_eq!(l.crank_decider(&bytes, false).unwrap(), (state.to_bytes(), false));
        let header = Header {
            instance: l.vault_address,
            seq: other.batch,
            epoch: other.epoch,
            prev_state: solana_key(&other.state),
            post_state: solana_key(&frame.statement.post_root),
            inbox: other.total,
            inbox_chain: other.tip,
            exits_root: panzk_zkvm::solana_squared::batch::exit_tree(&l.vault_address, other.batch, &exits).0,
            exits_total: SOL + CALL,
            zoda: [0; 144],
            tip: Tip::GENESIS,
            trail: [0; 32],
        };
        let retry = |h: &Header| {
            let proof = LastProof {
                program: verifier.to_bytes(),
                circuit: l.settings().unwrap().programs.batch_circuit,
                state: DECIDER_STATE,
                bytes: bytes.clone(),
            };
            let work = Work::Last(settling::LastCheck { proof: &proof, flows: [&[], &crossings] });
            l.settle(h, &Warrant::Stake { block: [0; 32] }, work, false)
        };

        // The wrong header must not close a different proof's accounts.
        let mut wrong = header;
        wrong.post_state[0] ^= 1;
        let err = retry(&wrong).unwrap_err();
        assert!(err.contains("does not follow"), "{err}");
        assert_eq!(funds(l) + account(l, buffer.to_bytes()).lamports
            + account(l, state.to_bytes()).lamports, before);

        // The exact header has a noncurrent predecessor or height.
        let err = retry(&header).unwrap_err();
        assert!(err.contains("unconfirmed") && err.contains("accounts cleared"), "{err}");
        assert_eq!(calls(l, &l.program_id), history);
        assert!(l.account(&buffer).unwrap().is_none());
        assert!(l.account(&state).unwrap().is_none());
        assert_eq!(funds(l), before);
    }
}

enum Scenario {
    Recover,
    Noncurrent,
    Complete,
}

#[test]
fn ssqbdec1_noncurrent_header_recovers_both_accounts() {
    exercise_decider(Scenario::Noncurrent);
}

#[test]
fn ssqbdec1_restart_returns_both_rents_without_repeating_settlement() {
    exercise_decider(Scenario::Recover);
}

#[test]
fn ssqbdec1_clean_vault_settles_claims_and_escapes() {
    exercise_decider(Scenario::Complete);
}

fn exercise_decider(scenario: Scenario) {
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
    let seed = [0x55u8; 32];
    let setup = Setup::new_single_use(seed, 7).unwrap();
    let clock0: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
    let first_slab = (l1_window_of_slot(clock0.slot, L1_WINDOW_LOG2_DEFAULT) >> 4) as u32;
    let masters: Vec<_> = (0..7).map(|i| GgmTicketMaster::from_seed(i, 0, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 4, first_slab, 1).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed, epoch: 0, threshold: 5, tickets_log2: 4, slabs_log2: 1, first_slab,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys).unwrap();
    let batch = circuit(3, SOL + CALL);
    let escape = circuit(0, ESCAPE);
    m.forced_windows = None;
    let p = m.custody.as_mut().unwrap();
    p.seal_window_log2 = L1_WINDOW_LOG2_DEFAULT;
    p.epoch_key_hash = w_epoch.key_hash();
    p.batch_circuit = batch.key_id(sha256);
    p.escape_circuit = escape.key_id(sha256);
    let p = p.clone();
    let verifier = vault_program::decider_of(None)
        .unwrap()
        .expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier))
        .unwrap();
    let v = l.vault_address;
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let initial = vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap();
    assert_eq!(initial.decider_program, p.decider);
    assert_eq!(
        initial.vk_hash,
        vault::settle_vk_hash_v3(&HostKeccak256, &p.decider, &p.batch_circuit, &v)
    );
    assert_eq!(
        initial.escape_vk_hash,
        vault::escape_vk_hash_v3(&HostKeccak256, &p.decider, &p.escape_circuit, &v)
    );
    assert!(!calls(&l, &p.stake).is_empty());

    let mint = m.dregg_mint().unwrap();
    let source = associated_token_address(&payer, &mint);
    let recipient = m.finder_pubkey().unwrap();
    let dest = m.finder_tokens().unwrap();
    let tokens = |at| u64_at(&account(&l, at).data, 64).unwrap();
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    // Seal before either deposit, without knowing a final queue position.
    let w0 = l1_window_of_slot(l.head().unwrap().slot, L1_WINDOW_LOG2_DEFAULT);
    let cols: Vec<_> = (0..7).map(|i| trees[i].column(&setup, &masters[i], w0).unwrap()).collect();
    let ticket = w_epoch.ticket(w0, &cols).unwrap();
    let header = l1_entry_header(&[0; 32], 0, &payer, &recipient, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let (payload, _) = seal_l1_window_ticket(&ticket, &v, &header, b"order", &[0xdd; 32]).unwrap();
    l.enqueue(Kind::Deposit, recipient, 12_000_000, None, &[], None)
        .unwrap();
    l.enqueue(
        Kind::Deposit,
        recipient,
        2_000,
        None,
        &[],
        Some((mint, source)),
    )
    .unwrap();
    l.seal_envelope(0, &recipient, &payload, None)
        .unwrap();
    let last = l.inbox_record(2).unwrap();
    assert_eq!(
        (last.kind, last.payload),
        (Kind::EpochEnvelope, payload)
    );
    assert_eq!(tokens(source), 3_000);
    assert_eq!(l.head().unwrap().reserve, 12_000_000);

    if matches!(scenario, Scenario::Noncurrent) {
        return noncurrent_header(&l, &batch);
    }

    let from = [0x33; 32];
    let tramp = m.trampoline_program_id().unwrap().unwrap();
    let caller = Pubkey::find_program_address(&[vault::CALLER_SEED, &v, &from], &tramp.into()).0;
    let payee = [0x52; 32];
    l.airdrop(caller.as_array(), 2_000_000).unwrap();
    l.airdrop(&payee, 2_000_000).unwrap();
    let call = [
        SYSTEM.as_ref(),
        &[0, 2],
        caller.as_ref(),
        &[1],
        &payee,
        &[1],
        &2u32.to_le_bytes(),
        &3_000_000u64.to_le_bytes(),
    ]
    .concat();
    let sol = ExitLeaf {
        mint: [0; 32],
        amount: SOL,
        decimals: 0,
        recipient,
        call_hash: [0; 32],
    };
    let exits = [
        sol,
        ExitLeaf {
            mint,
            amount: 400,
            decimals: 6,
            ..sol
        },
        ExitLeaf {
            recipient: caller.to_bytes(),
            amount: CALL,
            call_hash: ledger_run::bytes(&vault::call_digest(&from, &call)),
            ..sol
        },
    ];
    let frame = l.settlement_frame([0x71; 32], &exits, 3, None).unwrap();
    assert_eq!(frame.statement.consumed_inbox_chain, last.chain);
    let proof = l
        .prove_decider_settlement(&frame, &batch, &witness(&frame.bytes()))
        .unwrap();
    ssqbdec1::verify(sha256, p.batch_circuit, &frame.bytes(), &proof).unwrap();
    assert_eq!(proof.len(), 392_152);
    if matches!(scenario, Scenario::Recover) {
        return restart_at_every_phase(&l, m, &frame, &proof);
    }
    reject_bad_proofs(&l, m, &frame, &proof);

    let before = funds(&l);
    let inbox_rent: u64 = (0..3)
        .map(|seq| account(&l, l.record(vault::INBOX_V3_SEED, seq).to_bytes()).lamports)
        .sum();
    let (partial, checked) = l.crank_decider(&proof, false).unwrap();
    assert!(!checked);
    refused_settle(&l, partial, 307);
    l.cancel_decider(&proof).unwrap();
    assert_eq!(funds(&l), before);
    let start = calls(&l, &p.decider).len();
    let (at, checked) = l.crank_decider(&proof, false).unwrap();
    assert!(!checked);
    assert_eq!(u64_at(&account(&l, at).data, 0).unwrap(), 3);
    assert_eq!(l.verify_external(&proof, DECIDER_STATE, false).unwrap(), at);
    receipt(&l, at, &proof, p.batch_circuit);
    assert_eq!(funds(&l) + account(&l, at).lamports, before);
    // Lose the settlement reply, then establish the exact signature and
    // blockhash from the bank. The consumed units are unavailable.
    let rpc = Arc::new(Cut {
        inner: l.rpc.clone(),
        program: l.program_id.into(),
        opcode: 3,
        after: true,
        confirmed: true,
    });
    let fresh = VaultClient::new(rpc, m, l.payer.clone(), None).unwrap();
    assert_eq!(fresh.verify_and_settle(&frame, &proof, DECIDER_STATE).unwrap(), 0);
    four_cranks_and_close(&l, &p.decider, start, proof.len());
    assert!(l.account(&at.into()).unwrap().is_none());
    for seq in 0..3 {
        assert!(l.account(&l.record(vault::INBOX_V3_SEED, seq)).unwrap().is_none());
    }
    let out = l
        .account(&l.record(vault::OUTBOX_V3_SEED, 0))
        .unwrap()
        .unwrap();
    assert_eq!(funds(&l) + out.lamports, before + inbox_rent);
    let head = l.head().unwrap();
    assert_eq!(
        (head.batch, head.consumed, head.state),
        (1, 3, frame.statement.post_root)
    );
    assert_eq!(calls(&l, &l.program_id), [1, 2, 2, 2, 3, 5, 5, 5]);

    let balance = l.balance(&recipient).unwrap();
    let previous = tokens(dest);
    l.claim_exit(0, &exits, 0, None).unwrap();
    assert_eq!(l.balance(&recipient).unwrap(), balance + SOL);
    l.claim_exit(0, &exits, 1, Some(dest)).unwrap();
    assert_eq!(tokens(dest), previous + 400);
    l.invoke_exit(0, &exits, 2, &from, &call, [0; 32], vec![])
        .unwrap();
    assert_eq!(l.balance(&payee).unwrap(), 5_000_000);
    assert_eq!(l.balance(caller.as_array()).unwrap(), 3_000_000);
    assert!(l.unclaimed(0, 3).unwrap().is_empty());
    assert_eq!(calls(&l, &tramp).len(), 1);

    l.warp_slots(head.wind + 1).unwrap();
    let item = vault::EscapeStatementV3 {
        instance_id: v,
        frozen_state_root: head.state,
        escape_item_id: [0xab; 32],
        mint: [0; 32],
        recipient,
        decimals: 0,
        amount: ESCAPE,
    };
    let proof = l
        .prove_decider_escape(&item, &escape, &witness(&item.to_bytes()))
        .unwrap();
    ssqbdec1::verify(sha256, p.escape_circuit, &item.to_bytes(), &proof).unwrap();
    let start = calls(&l, &p.decider).len();
    let before = funds(&l);
    let at = l.verify_external(&proof, DECIDER_STATE, true).unwrap();
    receipt(&l, at, &proof, p.escape_circuit);
    let balance = l.balance(&recipient).unwrap();
    l.escape_frozen(at, None).unwrap();
    assert!(l.escape_frozen(at, None).is_err());
    assert_eq!(l.balance(&recipient).unwrap(), balance + ESCAPE);
    l.close_receipt(at).unwrap();
    four_cranks_and_close(&l, &p.decider, start, proof.len());
    assert!(l.account(&at.into()).unwrap().is_none());
    let nullifier = l.pda(&[b"SSQESCAP", &v, &item.escape_item_id]);
    let rent = l.account(&nullifier).unwrap().unwrap().lamports;
    assert_eq!(funds(&l) + rent, before);
    assert_eq!(l.head().unwrap().reserve, 12_000_000 - SOL - CALL - ESCAPE);
}

/// Executable instance of the archive's claim history. Two independent
/// batches return two deposits. The first claim leaves the other leaf
/// claimable under the same outbox, without any inbox record to consult.
/// Execute the custody book, then exercise the L1 receipt with the small
/// decider circuit used in this module.
#[test]
fn archived_claim_after_two_batches_and_an_intervening_claim() {
    use dsig_solana_wire::claim_run::dg;
    use panzk_zkvm::solana_squared::step::{Batch, span::Span};
    use panzk_zkvm::solana_squared::step::closed::{Closed, custody::{Custody, opening}};

    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false, custody: true, execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        max_rounds: 1, max_seqs: 4, ticket_bits: 0, tickets: 0, relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &mut made.manifest;
    let circuit = circuit(2, 0);
    let pin = circuit.key_id(sha256);
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = (pin, [0xe3; 32]);
    let verifier = vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let checkpoint = l.head().unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let mint = m.dregg_mint().unwrap();
    let source = associated_token_address(&payer, &mint);
    let tokens = || u64_at(&account(&l, source).data, 64).unwrap();
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    let to = m.finder_pubkey().unwrap();
    for amount in [1_200, 2_300] {
        l.enqueue(Kind::Deposit, to, amount, None, &[], Some((mint, source))).unwrap();
    }
    assert_eq!(tokens(), 1_500);
    let records = l.observe_vault().unwrap().pending_deposits.iter()
        .map(|d| d.custody_record().unwrap()).collect::<Vec<_>>();
    let names = opening(&l.vault_address, [0x21; 50]);
    let returning = |mut b: Batch, i: usize| {
        let r = &records[i];
        b.tokens(dg(&to), r.amount, dg(&payer), dg(&mint), r.decimals).unwrap();
        assert_eq!(b.exits().len(), 1);
        b
    };
    let first = returning(Batch::new(names.instance(), &m.genesis_ledger().unwrap()), 0);
    let second = returning(Batch::new(names.instance(), first.ledger()), 1);
    let batches = [&first, &second].map(|b| (ledger_run::bytes(&b.ledger().root()), b.exits().iter().map(Exit::of).collect::<Vec<_>>()));
    let mut span = Span::new(first);
    span.push(second).unwrap();
    let closed = Closed::new(span.into_whole(), names, &[]).unwrap();
    let exits = records.iter().map(|r| ExitLeaf {
        mint, amount: r.amount, decimals: r.decimals.into(), recipient: payer, call_hash: [0; 32],
    }).collect::<Vec<_>>();
    l.warp_slots(checkpoint.force + 1).unwrap();
    let post = ledger_run::bytes(&closed.ledger().root());
    let frame = l.settlement_frame(post, &exits, 2, None).unwrap();
    let custody = Custody::new(closed, l.vault_address, records, checkpoint.tip, frame.statement.l1_ref_slot).unwrap();
    assert_eq!(custody.statement(), frame.statement);
    custody.run().unwrap();
    let proof = l.prove_decider_settlement(&frame, &circuit, &witness(&frame.bytes())).unwrap();
    let at = l.verify_external(&proof, DECIDER_STATE, false).unwrap();
    receipt(&l, at, &proof, pin);
    l.settle_receipt(at, &frame).unwrap();
    let settled = l.head().unwrap();
    assert_eq!((settled.state, settled.consumed, settled.batch), (post, 2, 1));
    let root = frame.statement.exits_merkle_root;
    assert_eq!(l.outbox(0).unwrap().unwrap().exits_merkle_root, root);
    l.claim_exit(0, &exits, 1, Some(source)).unwrap();
    let held = l.outbox(0).unwrap().unwrap();
    assert_eq!(held.exits_merkle_root, root);
    assert!(held.is_claimed(1) && !held.is_claimed(0));
    assert_eq!(tokens(), 3_800);
    let read = |n: u64| {
        let mut header = Header::from_bytes(&[0; vault::HEADER_BYTES]);
        header.instance = l.vault_address;
        header.seq = n;
        header.inbox = n + 1;
        header.prev_state[..32].copy_from_slice(if n == 0 { &checkpoint.state } else { &batches[0].0 });
        let (post, xs) = &batches[n as usize];
        header.post_state[..32].copy_from_slice(post);
        Ok((header, xs.clone()))
    };
    for seq in 0..2 {
        let paid = l.settled_with(seq, read).unwrap().unwrap();
        assert_eq!((paid.first, paid.last, paid.outbox), (0, 1, 0));
        assert_eq!(paid.own, seq as usize..seq as usize + 1);
        assert_eq!(l.unclaimed(paid.outbox, paid.exits.len()).unwrap(), [0]);
    }
    // The same outbox and tip with an empty header between the two
    // payments. The final header must be reached in exactly three steps.
    let three = |n: u64| {
        let (mut h, mut exits) = read(n.min(1))?;
        h.seq = n;
        if n == 1 {
            h.inbox = 1;
            h.post_state.fill(0x36);
            exits.clear();
        } else if n == 2 {
            h.prev_state.fill(0x36);
        }
        Ok((h, exits))
    };
    let paid = l.settled_with(2, three).unwrap().unwrap();
    assert_eq!((paid.first, paid.last, paid.outbox, paid.own), (0, 2, 0, 1..2));
    assert!(l.settled_with(1, three).unwrap().is_none());
    assert!(l.settled_with(2, |n| {
        let (mut h, exits) = three(n)?;
        if n == 2 { h.epoch += 1; }
        Ok((h, exits))
    }).is_err());
    assert!(l.claim_exit(0, &exits, 1, Some(source)).is_err());
    let mut reversed = exits.clone();
    reversed.reverse();
    assert!(l.claim_exit(0, &reversed, 0, Some(source)).is_err());
    assert_eq!(tokens(), 3_800);
    l.claim_exit(0, &exits, 0, Some(source)).unwrap();
    assert_eq!(tokens(), 5_000);
    assert!(l.outbox(0).unwrap().is_none());
    assert!(l.claim_exit(0, &exits, 0, Some(source)).is_err());

    // Separately simulate four headers in three settlements. The second
    // outbox might pay batch 1 or batch 2, depending on whether the first
    // or last settlement was a double. Equal exits cannot decide this.
    let mut v = vault::VaultV3::from_bytes(&account(&l, l.vault_address).data).unwrap();
    v.batch_seq = 3;
    v.state_root = [4; 32];
    let xs = &batches[0].1;
    let record = vault::BatchOutboxV3 {
        exits_merkle_root: clean::payout_tree(&l.vault_address, 1, xs).unwrap().root(),
        exits_count: 1, claimed_count: 0, claimed_bitmap: [0; 256], ..held
    };
    l.rpc.put(&l.vault_address, &l.program_id, v.to_bytes().to_vec()).unwrap();
    let key = l.record(vault::OUTBOX_V3_SEED, 1);
    l.rpc.put(&key.to_bytes(), &l.program_id, record.to_bytes().to_vec()).unwrap();
    let identical = |n: u64| {
        let mut header = Header::from_bytes(&[0; vault::HEADER_BYTES]);
        header.instance = l.vault_address;
        header.seq = n;
        header.inbox = v.consumed_seq;
        header.prev_state[..32].fill(n as u8);
        header.post_state[..32].fill(n as u8 + 1);
        Ok((header, xs.clone()))
    };
    assert_eq!(l.settled_with(1, identical).unwrap_err(), "ambiguous batch range for custody outbox");

    // If batch 2 is empty, outbox 1 may cover just batch 1 or both
    // batches. Either way, the leaf and the claim bit for 1 are the same.
    let empty_next = |n| {
        let (header, exits) = identical(n)?;
        Ok((header, if n == 1 { exits } else { vec![] }))
    };
    let payout = l.settled_with(1, empty_next).unwrap().unwrap();
    assert_eq!((payout.outbox, payout.first, payout.last, payout.own), (1, 1, 1, 0..1));
    assert_eq!(payout.exits, *xs);
    assert!(l.settled_with(2, empty_next).unwrap().is_none());
}
