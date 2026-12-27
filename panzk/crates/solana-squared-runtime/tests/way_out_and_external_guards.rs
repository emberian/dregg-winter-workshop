// SPDX-License-Identifier: AGPL-3.0-or-later
//! L1 frozen-escape receipt binding and external verifier receipt-guard tests driven through public
//! `VaultClient` APIs with an in-memory mock `L1Rpc`:
//! - `VaultClient::way_out` (`l1_way_out.rs`): refuses a receipt whose statement bytes
//!   (`data[136..392]`) differ from the requested `(vault, state, item, recipient, lamports)` OR
//!   whose owner differs from the pinned escape verifier program, before invoking `escape_frozen`.
//! - `VaultClient::way_out_token` (`l1_way_out_bridged.rs`): refuses a bridged-token receipt whose
//!   statement bytes (`data[136..392]`) differ from the requested `(vault, state, id, mint,
//!   recipient, decimals, balance)` OR whose owner differs from the pinned escape verifier program,
//!   before invoking `escape_frozen`.
//! - `VaultClient::verify_external` (`l1_external.rs`): refuses a `CHECKED` verifier state account
//!   with any nonzero byte in the 56-byte receipt guard (`data[392..448]`), while accepting an
//!   all-zero guard when `CHECKED` and tolerating nonzero scratch bytes while still in-progress.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use dsig_solana_wire::bridge_vault::{
    SettlePinV3, VAULT_SEED, VERIFIED_RECEIPT_V3_MIN_LEN, VaultV3, escape_vk_hash_v3,
};
use dsig_solana_wire::claim_run::{bytes, dg};
use dsig_solana_wire::escape_item::{self as item, bridged as wire_bridged};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::last_proof::{CHECKED, P_STATEMENT};
use dsig_solana_wire::wind_out::{self, SELF};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::step::claims::vk_of;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, home_of, wide};
use sha2::{Digest as _, Sha256};
use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_runtime::book::PLAIN;
use solana_squared_runtime::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_runtime::config::{BridgedMint, L1ExecutionKind, NetworkManifest};
use solana_squared_runtime::l1::clean::Programs;
use solana_squared_runtime::l1::way_out::{BridgedToken, Holder, WayOut, escape_pins};
use solana_squared_runtime::l1::{L1Account, L1Rpc, Unlanded, VaultClient};
use solana_transaction::versioned::VersionedTransaction;

const SYSVAR_CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
const TOKEN_PROGRAM: Pubkey = Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ASSOCIATED_TOKEN_PROGRAM: Pubkey =
    Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const STAGE_MAGIC: [u8; 8] = 0x5354_4147_4542_5546u64.to_le_bytes();

type OnSubmit = Box<dyn Fn(&mut HashMap<Pubkey, L1Account>, &VersionedTransaction) + Send + Sync>;

struct MockL1Rpc {
    accounts: Mutex<HashMap<Pubkey, L1Account>>,
    submits: Mutex<Vec<([u8; 32], Option<u8>)>>,
    on_submit: Mutex<Option<OnSubmit>>,
}

impl MockL1Rpc {
    fn new(map: HashMap<Pubkey, L1Account>) -> Self {
        Self {
            accounts: Mutex::new(map),
            submits: Mutex::new(Vec::new()),
            on_submit: Mutex::new(None),
        }
    }

    fn put(&self, k: Pubkey, a: L1Account) {
        self.accounts.lock().unwrap().insert(k, a);
    }

    fn set_on_submit(&self, f: impl Fn(&mut HashMap<Pubkey, L1Account>, &VersionedTransaction) + Send + Sync + 'static) {
        *self.on_submit.lock().unwrap() = Some(Box::new(f));
    }

    fn clear_submits(&self) {
        self.submits.lock().unwrap().clear();
    }

    fn submits_to(&self, program: [u8; 32]) -> usize {
        self.submits.lock().unwrap().iter().filter(|(p, _)| *p == program).count()
    }
}

impl L1Rpc for MockL1Rpc {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        let m = self.accounts.lock().unwrap();
        Ok(keys.iter().map(|k| m.get(k).cloned()).collect())
    }

    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        let m = self.accounts.lock().unwrap();
        Ok(keys
            .iter()
            .map(|k| {
                m.get(k).cloned().map(|mut a| {
                    a.data.truncate(len);
                    a
                })
            })
            .collect())
    }

    fn owned(&self, _program: &Pubkey, _len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        Ok(vec![])
    }

    fn rent_exempt_minimum(&self, _len: usize) -> Result<u64, String> {
        Ok(2_000_000)
    }

    fn latest_blockhash(&self) -> Result<solana_hash::Hash, String> {
        Ok(solana_hash::Hash::new_from_array([0x55; 32]))
    }

    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let keys = tx.message.static_account_keys();
        {
            let mut log = self.submits.lock().unwrap();
            for ix in tx.message.instructions() {
                let pid = keys[usize::from(ix.program_id_index)].to_bytes();
                log.push((pid, ix.data.first().copied()));
            }
        }
        if let Some(cb) = self.on_submit.lock().unwrap().as_ref() {
            let mut m = self.accounts.lock().unwrap();
            cb(&mut m, tx);
        }
        Ok(123_456)
    }
}

struct FrozenFixture {
    _dir: tempfile::TempDir,
    manifest: NetworkManifest,
    rpc: Arc<MockL1Rpc>,
    client: VaultClient<MockL1Rpc>,
    payer: Arc<Keypair>,
    vault_program_id: [u8; 32],
    vault_addr: [u8; 32],
    decider: [u8; 32],
    batch_circuit: [u8; 32],
    escape_verifier: [u8; 32],
    escape_circuit: [u8; 32],
}

fn frozen_vault_fixture(
    bridged_mints: Vec<BridgedMint>,
    build_ledger: impl FnOnce(&NetworkManifest) -> Ledger,
) -> (FrozenFixture, Ledger) {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        custody: true,
        bridged_mints,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();

    let decider = [0xD1; 32];
    let trampoline = [0xD2; 32];
    let stake = [0xD3; 32];
    let batch_circuit = [0xC1; 32];
    let escape_verifier = [0x5E; 32];
    let escape_circuit = escape_pins(&made.manifest).unwrap().circuit_id();

    made.manifest.trampoline_program_id_hex = hex::encode(trampoline);
    made.manifest.custody = Some(Programs {
        stake,
        decider,
        batch_circuit,
        batch_verifiers: vec![],
        escape_circuit,
        epoch_key_hash: [0; 32],
        force_window: 50,
        forced_fee: 0,
        seal_window_log2: 0,
        crossing: None,
        escape_verifier: Some(escape_verifier),
        allow_forced_public_tx: false,
    });
    let m = made.manifest.clone();
    let ledger = build_ledger(&m);

    let payer = Arc::new(Keypair::new_from_array([0x41; 32]));
    let program_id = m.program_id().unwrap();
    let authority = m.authority_pubkey().unwrap();
    let namespace = m.namespace().unwrap();
    let (vault_pk, bump) = Pubkey::find_program_address(
        &[VAULT_SEED, &authority, &namespace],
        &Pubkey::new_from_array(program_id),
    );
    let vault_addr = vault_pk.to_bytes();
    let vk_hash = SettlePinV3::new(
        &HostKeccak256,
        &vault_addr,
        &[(decider, batch_circuit)],
        (decider, batch_circuit),
    )
    .unwrap()
    .root;
    let escape_vk_hash =
        escape_vk_hash_v3(&HostKeccak256, &escape_verifier, &escape_circuit, &vault_addr);
    let state_root = *bytes(&ledger.root());

    let vault_v3 = VaultV3 {
        authority,
        namespace,
        decider_program: decider,
        trampoline_program: trampoline,
        vk_hash,
        escape_vk_hash,
        committee_root: [0x33; 32],
        epoch_enc_key_hash: [0; 32],
        state_root,
        epoch: 0,
        batch_seq: 1,
        inbox_seq: ledger.inbox,
        inbox_chain: [0; 32],
        consumed_seq: ledger.inbox,
        last_l1_ref_slot: 100,
        last_settle_slot: 100,
        lag_slots: 10,
        allow_forced_public_tx: false,
        force_window: 50,
        wind_slots: 200,
        sol_reserve: 50_000_000,
        bump,
        frozen: true,
        last_inbox_progress_slot: 100,
        forced_fee: 0,
        seal_window_log2: 0,
    };

    let mut clock_data = vec![0u8; 40];
    clock_data[..8].copy_from_slice(&500u64.to_le_bytes());

    let mut accounts = HashMap::new();
    accounts.insert(
        vault_pk,
        L1Account {
            lamports: 100_000_000,
            owner: program_id,
            executable: false,
            data: vault_v3.to_bytes().to_vec(),
        },
    );
    accounts.insert(
        SYSVAR_CLOCK,
        L1Account { lamports: 1, owner: [0; 32], executable: false, data: clock_data },
    );

    let rpc = Arc::new(MockL1Rpc::new(accounts));
    let client = VaultClient::new(rpc.clone(), &m, Some(payer.clone()), None).unwrap();

    (
        FrozenFixture {
            _dir: dir,
            manifest: m,
            rpc,
            client,
            payer,
            vault_program_id: program_id,
            vault_addr,
            decider,
            batch_circuit,
            escape_verifier,
            escape_circuit,
        },
        ledger,
    )
}

fn make_escape_receipt(owner: [u8; 32], escape_circuit: [u8; 32], statement: [u8; 256]) -> L1Account {
    let mut data = vec![0u8; VERIFIED_RECEIPT_V3_MIN_LEN];
    data[..8].copy_from_slice(&CHECKED.to_le_bytes());
    data[8..40].copy_from_slice(&escape_circuit);
    data[136..392].copy_from_slice(&statement);
    L1Account { lamports: 2_000_000, owner, executable: false, data }
}

/// M79 (`l1_way_out.rs`): `VaultClient::way_out` must refuse any withdrawal receipt whose
/// statement bytes (`data[136..392]`) differ from the requested `(vault, state, item, recipient,
/// amount)` — even when the receipt passes `escape_frozen`'s own status/circuit/vault/state/zero
/// checks — and must refuse a receipt owned by another program, before submitting `escape_frozen`.
#[test]
fn way_out_refuses_mismatched_receipt_statement_and_wrong_owner() {
    let ann = Keypair::new_from_array([0x11; 32]);
    let ann_key = dg(ann.pubkey().as_array());
    let balance = 4_000_000u64;

    let (fx, ledger) = frozen_vault_fixture(vec![], |m| {
        let mut b = Batch::new(m.step_chain().unwrap().instance(), &m.genesis_ledger().unwrap());
        b.deposit(ann_key, balance).unwrap();
        b.ledger().clone()
    });

    let opening = ledger.escape(&ann_key, SELF).unwrap().split_off(1);
    let to = [0xB0; 32];
    let attacker = [0xEE; 32];
    let state_root = *bytes(&ledger.root());
    let id = item::account_id(&HostKeccak256, &ann_key);

    let expected_stmt = item::statement(&fx.vault_addr, &state_root, id, &to, balance).to_bytes();
    let wrong_recipient_stmt =
        item::statement(&fx.vault_addr, &state_root, id, &attacker, balance).to_bytes();
    let wrong_amount_stmt =
        item::statement(&fx.vault_addr, &state_root, id, &to, 1).to_bytes();

    let install_receipt_on_account_ix = |receipt: L1Account| {
        let escape_prog = fx.escape_verifier;
        fx.rpc.clear_submits();
        fx.rpc.set_on_submit(move |accounts, tx| {
            let keys = tx.message.static_account_keys();
            for ix in tx.message.instructions() {
                if keys[usize::from(ix.program_id_index)].to_bytes() == escape_prog
                    && ix.data.first() == Some(&item::ACCOUNT)
                {
                    let receipt_pk = keys[usize::from(ix.accounts[1])];
                    accounts.insert(receipt_pk, receipt.clone());
                }
            }
        });
    };

    let call = || {
        fx.client.way_out(
            &fx.manifest,
            &WayOut {
                key: ann_key,
                to,
                opening: &opening,
                unmade: None,
                holder: Holder::Itself(&ann),
            },
        )
    };

    // 1. Tampered recipient in receipt statement (otherwise valid checked escape receipt).
    install_receipt_on_account_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        wrong_recipient_stmt,
    ));
    let err_recip = call().unwrap_err();
    assert!(
        err_recip.contains("does not match the requested vault, state, item, recipient"),
        "tampered receipt recipient must be refused at way_out guard: {err_recip}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 2. Tampered amount in receipt statement (otherwise valid checked escape receipt).
    install_receipt_on_account_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        wrong_amount_stmt,
    ));
    let err_amt = call().unwrap_err();
    assert!(
        err_amt.contains("does not match the requested vault, state, item, recipient"),
        "tampered receipt amount must be refused at way_out guard: {err_amt}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 3. Wrong owner with matching statement bytes: must be refused at way_out guard itself
    //    (not delegated to escape_frozen's different error).
    install_receipt_on_account_ix(make_escape_receipt(
        [0x99; 32],
        fx.escape_circuit,
        expected_stmt,
    ));
    let err_owner = call().unwrap_err();
    assert!(
        err_owner.contains("does not match the requested vault, state, item, recipient"),
        "wrong receipt owner must be refused at way_out guard: {err_owner}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 4. Positive control: matching owner and exact statement proceeds to escape_frozen.
    install_receipt_on_account_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        expected_stmt,
    ));
    call().unwrap();
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 1, "valid receipt submits escape_frozen");
}

/// M79-bridged (`l1_way_out_bridged.rs`): `VaultClient::way_out_token` must refuse any bridged
/// withdrawal receipt whose statement bytes (`data[136..392]`) differ from the requested
/// `(vault, state, id, mint, recipient, decimals, balance)` OR whose owner differs from the
/// pinned escape verifier program, before invoking `escape_frozen`.
#[test]
fn way_out_token_refuses_mismatched_receipt_statement_and_wrong_owner() {
    let usdc_mint = [0x5C; 32];
    let usdc_dec = 6u8;
    let holder_kp = Keypair::new_from_array([0x14; 32]);
    let holder_vk = vk_of(&VkDesc::Signer(holder_kp.pubkey().to_bytes()));
    let holder_key = home_of(&holder_vk, None, &PLAIN, 0);
    let token_bal = 500_000u64;

    let (fx, ledger) = frozen_vault_fixture(vec![BridgedMint::of(&usdc_mint, usdc_dec)], |m| {
        let mut b = Batch::new(m.step_chain().unwrap().instance(), &m.genesis_ledger().unwrap());
        b.register(holder_vk).unwrap();
        b.create(holder_vk, None, PLAIN, 0).unwrap();
        b.deposit(holder_key, 2_000_000).unwrap();
        assert!(b.tokens(holder_key, token_bal, holder_key, dg(&usdc_mint), usdc_dec).unwrap());
        b.ledger().clone()
    });

    let to = [0xB2; 32];
    let attacker = [0xEE; 32];

    // Seed SPL mint account and recipient ATA so `ensure_ata` and `escape_frozen` see them on L1.
    let mut mint_data = vec![0u8; 82];
    mint_data[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
    mint_data[44] = usdc_dec;
    mint_data[45] = 1;
    fx.rpc.put(
        Pubkey::new_from_array(usdc_mint),
        L1Account { lamports: 2_000_000, owner: TOKEN_PROGRAM.to_bytes(), executable: false, data: mint_data },
    );
    let recipient_ata = Pubkey::find_program_address(
        &[&to, TOKEN_PROGRAM.as_ref(), &usdc_mint],
        &ASSOCIATED_TOKEN_PROGRAM,
    )
    .0;
    let mut ata_data = vec![0u8; 165];
    ata_data[..32].copy_from_slice(&usdc_mint);
    ata_data[32..64].copy_from_slice(&to);
    ata_data[108] = 1;
    fx.rpc.put(
        recipient_ata,
        L1Account { lamports: 2_000_000, owner: TOKEN_PROGRAM.to_bytes(), executable: false, data: ata_data },
    );

    let account_open = ledger.account_opening(&holder_key).unwrap();
    let bridge_open = ledger.bridge_opening(&dg(&usdc_mint), usdc_dec).unwrap();
    let sig: [u8; 64] = holder_kp
        .sign_message(&wide(&wind_out::consent(&fx.vault_addr, &holder_key, &to)))
        .into();

    let state_root = *bytes(&ledger.root());
    let id = wire_bridged::account_token_id(&HostKeccak256, &holder_key, &usdc_mint);
    let expected_stmt = wire_bridged::statement_asset(
        &fx.vault_addr,
        &state_root,
        id,
        &usdc_mint,
        &to,
        usdc_dec,
        token_bal,
    )
    .to_bytes();
    let wrong_recipient_stmt = wire_bridged::statement_asset(
        &fx.vault_addr,
        &state_root,
        id,
        &usdc_mint,
        &attacker,
        usdc_dec,
        token_bal,
    )
    .to_bytes();
    let wrong_amount_stmt = wire_bridged::statement_asset(
        &fx.vault_addr,
        &state_root,
        id,
        &usdc_mint,
        &to,
        usdc_dec,
        1,
    )
    .to_bytes();

    let install_receipt_on_token_ix = |receipt: L1Account| {
        let escape_prog = fx.escape_verifier;
        fx.rpc.clear_submits();
        fx.rpc.set_on_submit(move |accounts, tx| {
            let keys = tx.message.static_account_keys();
            for ix in tx.message.instructions() {
                if keys[usize::from(ix.program_id_index)].to_bytes() == escape_prog
                    && ix.data.first() == Some(&wire_bridged::ACCOUNT_TOKEN)
                {
                    let receipt_pk = keys[usize::from(ix.accounts[1])];
                    accounts.insert(receipt_pk, receipt.clone());
                }
            }
        });
    };

    let call = || {
        fx.client.way_out_token(
            &fx.manifest,
            &WayOut {
                key: holder_key,
                to,
                opening: &account_open,
                unmade: None,
                holder: Holder::Signer(sig, holder_kp.pubkey().to_bytes()),
            },
            &BridgedToken {
                mint: usdc_mint,
                decimals: usdc_dec,
                bridge_opening: &bridge_open,
                destination: None,
            },
        )
    };

    // 1. Tampered recipient in bridged receipt statement.
    install_receipt_on_token_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        wrong_recipient_stmt,
    ));
    let err_recip = call().unwrap_err();
    assert!(
        err_recip.contains("does not match the requested vault, state, mint, recipient"),
        "tampered bridged receipt recipient must be refused: {err_recip}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 2. Tampered token amount in bridged receipt statement.
    install_receipt_on_token_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        wrong_amount_stmt,
    ));
    let err_amt = call().unwrap_err();
    assert!(
        err_amt.contains("does not match the requested vault, state, mint, recipient"),
        "tampered bridged receipt amount must be refused: {err_amt}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 3. Wrong owner with matching bridged statement bytes.
    install_receipt_on_token_ix(make_escape_receipt(
        [0x99; 32],
        fx.escape_circuit,
        expected_stmt,
    ));
    let err_owner = call().unwrap_err();
    assert!(
        err_owner.contains("does not match the requested vault, state, mint, recipient"),
        "wrong bridged receipt owner must be refused at way_out_token guard: {err_owner}"
    );
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 0, "must not submit escape_frozen");

    // 4. Positive control: matching owner and exact bridged statement proceeds to escape_frozen.
    install_receipt_on_token_ix(make_escape_receipt(
        fx.escape_verifier,
        fx.escape_circuit,
        expected_stmt,
    ));
    call().unwrap();
    assert_eq!(fx.rpc.submits_to(fx.vault_program_id), 1, "valid bridged receipt submits escape_frozen");
}

/// M80 (`l1_external.rs`): `VaultClient::verify_external` (`drive_external`) must refuse any
/// `CHECKED` verifier state account that has a nonzero byte anywhere in `d[392..448]` ("verifier
/// returned a nonzero receipt guard"), while accepting all-zero `d[392..448]` when `CHECKED` and
/// allowing nonzero work bytes in `d[392..448]` while a non-`CHECKED` phase is still running.
#[test]
fn drive_external_refuses_nonzero_receipt_guard_when_checked() {
    let (fx, _ledger) = frozen_vault_fixture(vec![], |m| m.genesis_ledger().unwrap());

    let state_size = VERIFIED_RECEIPT_V3_MIN_LEN;
    let mut proof = vec![0u8; 512];
    proof[..32].copy_from_slice(&fx.vault_addr);
    // Non-decider proof requires bytes[256..312] == [0; 56].
    proof[312..].fill(0xA5);

    let digest: [u8; 32] = Sha256::digest(&proof).into();
    let verifier = Pubkey::new_from_array(fx.decider);
    let me = fx.payer.pubkey();
    let state_seed = hex::encode(&digest[..16]);
    let buf_seed = format!("s{}", hex::encode(&digest[..15]));
    let buffer = Pubkey::create_with_seed(&me, &buf_seed, &verifier).unwrap();
    let state = Pubkey::create_with_seed(&me, &state_seed, &verifier).unwrap();

    let make_state = |phase: u64, guard_offset: Option<usize>| -> L1Account {
        let mut d = vec![0u8; state_size];
        d[..8].copy_from_slice(&phase.to_le_bytes());
        d[8..40].copy_from_slice(&fx.batch_circuit);
        d[40..72].copy_from_slice(buffer.as_ref());
        d[72..104].copy_from_slice(&digest);
        d[104..136].copy_from_slice(me.as_ref());
        d[136..392].copy_from_slice(&proof[..256]);
        if let Some(off) = guard_offset {
            d[off] = 0x01;
        }
        L1Account { lamports: 2_000_000, owner: fx.decider, executable: false, data: d }
    };

    // 1. CHECKED with nonzero first receipt-guard byte (d[392]).
    fx.rpc.put(state, make_state(CHECKED, Some(392)));
    let err_lo = fx.client.verify_external(&proof, state_size, false).unwrap_err();
    assert!(
        err_lo.contains("verifier returned a nonzero receipt guard"),
        "CHECKED state with nonzero d[392] must be refused: {err_lo}"
    );

    // 2. CHECKED with nonzero last receipt-guard byte (d[447]).
    fx.rpc.put(state, make_state(CHECKED, Some(447)));
    let err_hi = fx.client.verify_external(&proof, state_size, false).unwrap_err();
    assert!(
        err_hi.contains("verifier returned a nonzero receipt guard"),
        "CHECKED state with nonzero d[447] must be refused: {err_hi}"
    );

    // 3. Positive control: CHECKED with all-zero d[392..448] succeeds and returns the receipt.
    fx.rpc.put(state, make_state(CHECKED, None));
    assert_eq!(fx.client.verify_external(&proof, state_size, false).unwrap(), state.to_bytes());

    // 4. In-progress control (kills single-clause mutation dropping `next == CHECKED`):
    //    phase 3 may have nonzero work bytes in d[392..448] before the final crank zeroes them
    //    and writes CHECKED.
    let mut buf_data = vec![0u8; P_STATEMENT + proof.len()];
    buf_data[..8].copy_from_slice(&STAGE_MAGIC);
    buf_data[8..40].copy_from_slice(me.as_ref());
    buf_data[P_STATEMENT..].copy_from_slice(&proof);
    fx.rpc.put(
        buffer,
        L1Account { lamports: 2_000_000, owner: fx.decider, executable: false, data: buf_data },
    );
    fx.rpc.put(state, make_state(3, Some(392)));

    let checked_clean = make_state(CHECKED, None);
    let decider_id = fx.decider;
    fx.rpc.set_on_submit(move |accounts, tx| {
        let keys = tx.message.static_account_keys();
        for ix in tx.message.instructions() {
            if keys[usize::from(ix.program_id_index)].to_bytes() == decider_id
                && ix.data.as_slice() == [3]
            {
                accounts.insert(state, checked_clean.clone());
            }
        }
    });
    assert_eq!(
        fx.client.verify_external(&proof, state_size, false).unwrap(),
        state.to_bytes(),
        "in-progress phase with nonzero scratch bytes must still advance to CHECKED"
    );
}
