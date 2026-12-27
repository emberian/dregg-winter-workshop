// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clean-slate 7-instruction `vault_node.so` (`SolanaLift.Vault.Clean`) and 4-instruction `stake.so`
//! (`SolanaLift.Vault.Stake`) end-to-end LiteSVM SBF tests across both direct-mapping and copied-buffer
//! Solana runtime memory layouts:
//! - Exact opcode manifests (`[1, 2, 3, 4, 5, 6, 7]` and `[1, 2, 3, 4]`) and retired-opcode refusal.
//! - Native SOL lifecycle: `OP_INIT_VAULT (1)`, `OP_ENQUEUE (2)`, `OP_SETTLE (3)` (external `>= 448` B
//!   `VerifiedReceipt`, `post_root != pre_root` anti-replay, non-suicidal `l1_ref_slot` proving delay,
//!   Stage-2 `force_window` permissionless self-propose, `SSQROT01` epoch/committee rotation,
//!   closed-inbox non-blocking zero-advance settle), `OP_CLAIM_EXIT (4)` (11-level `SSQEXIT3`/`SSQENOD3`
//!   Merkle proofs, `SETTLER_SENTINEL` `[0xFF; 32]` fee claim, bitmap-first single-claim enforcement,
//!   `BatchOutbox` rent close on last claim), and `OP_CLOSE_CONSUMED_INBOX (5)`.
//! - SPL Token & Token-2022 custody: automatic `[b"SSQRESRV", vault, mint]` reserve creation &
//!   `InitializeAccount3 (18)`, `TransferChecked (12)` deposits/payouts, and real Token-2022
//!   `TransferFeeConfig` (1% fee-on-transfer) net reserve and withheld balance checks.
//! - Frozen wind-out: `OP_RECLAIM_UNCONSUMED_INBOX (6)` and `OP_ESCAPE_FROZEN (7)` for both native SOL
//!   and SPL Token / Token-2022 (`SSQEVK01` receipt, `[b"SSQESCAP", vault, escape_item_id]` nullifier-first).
//! - Forced entries: the fee that each pays into its record, for whoever closes that once a settlement took the entry; the window and epoch that a sealed
//!   entry names; and a payload of 3,584 bytes in one transaction.
//! - Standalone `stake.so`: `OP_BOND (1)`, `OP_UNBOND (2)`, `OP_WITHDRAW_STAKE (3)`, and
//!   `OP_SLASH_EQUIVOCATION (4)` over real Solana Ed25519 precompile `DoubleSeal` (`SSQRTFY1`) signatures
//!   (90% SPL `Burn` + 10% finder bounty via `TransferChecked`).

use super::*;
use dsig_solana_wire::claim_run::{TOKEN, TOKEN_2022};
use dsig_solana_wire::crossing::{MINT_LEN, TOKEN_LEN};
use dsig_solana_wire::wire::OP_INIT_VK;

pub const STAKE_PROGRAM: Address = Address::new_from_array([96; 32]);
pub const DECIDER_PROGRAM: Address = Address::new_from_array([95; 32]);
pub const TRAMPOLINE_PROGRAM: Address = Address::new_from_array([98; 32]);
/// The program whose receipts let value out of a frozen vault. It is another than the settlement's:
/// a last-proof program is of one circuit, and `escape_vk_hash` names this one.
pub const ESCAPE_PROGRAM: Address = Address::new_from_array([94; 32]);
const CIRCUIT_KEY_ID: [u8; 32] = [0xC1; 32];
const ESCAPE_CIRCUIT_KEY_ID: [u8; 32] = [0xE1; 32];

/// Load clean 7-opcode `vault_node.so` at `PROGRAM` and 4-opcode `stake.so` at `STAKE_PROGRAM`
/// on both direct-mapping (`b.lean`) and copied-buffer (`b.older[1]`) LiteSVM instances.
pub fn both() -> Both {
    let mut b = Both::new();
    let vault_so = std::env::var("LEAN_NODE_VAULT_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/vault_node.so", env!("CARGO_MANIFEST_DIR")));
    b.lean_is(&std::fs::read(vault_so).unwrap());
    let stake_so = std::env::var("LEAN_STAKE_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/stake.so", env!("CARGO_MANIFEST_DIR")));
    let stake_bytes = std::fs::read(stake_so).unwrap();
    for svm in [&mut b.lean, &mut b.older[1]] {
        svm.add_program(STAKE_PROGRAM, &stake_bytes).unwrap();
    }
    b
}

/// The legacy shell and key-exit fixtures exercise the Rust program
/// against the corresponding Lean handlers on both memory layouts.
pub fn legacy() -> Both {
    let mut b = Both::new();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/vault_parity.so");
    b.lean_is(&std::fs::read(path).expect("emit solift/vault-handlers"));
    b
}

/// Convert `V3AccountMeta` slice into `solana_instruction::AccountMeta` vector.
pub fn metas(ms: &[v::V3AccountMeta]) -> Vec<AccountMeta> {
    ms.iter()
        .map(|m| AccountMeta {
            pubkey: Address::new_from_array(m.pubkey),
            is_signer: m.is_signer,
            is_writable: m.is_writable,
        })
        .collect()
}

/// Execute an instruction against `program` on both Lean LiteSVM memory layouts and assert exact agreement.
pub fn send_lean(
    b: &mut Both,
    program: Address,
    before: &[Instruction],
    accounts: Vec<AccountMeta>,
    data: Vec<u8>,
    extra: &[&Keypair],
) -> Result<u64, Option<u64>> {
    send_lean_traced(b, program, before, accounts, data, extra, |_| {})
}

/// Observe the runtime log on each layout, including aborted transactions.
pub fn send_lean_traced(
    b: &mut Both,
    program: Address,
    before: &[Instruction],
    accounts: Vec<AccountMeta>,
    data: Vec<u8>,
    extra: &[&Keypair],
    observe: impl Fn(&[String]),
) -> Result<u64, Option<u64>> {
    let limit = Instruction {
        program_id: COMPUTE_BUDGET,
        accounts: vec![],
        data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
    };
    let mut ixs = Vec::with_capacity(before.len() + 2);
    ixs.push(limit);
    ixs.extend_from_slice(before);
    let main_idx = ixs.len();
    ixs.push(Instruction { program_id: program, accounts: accounts.clone(), data });
    let payer = b.payer.insecure_clone();
    let mut signers: Vec<&Keypair> = vec![&payer];
    signers.extend_from_slice(extra);
    let run = |svm: &mut LiteSVM| {
        svm.expire_blockhash();
        if program == TRAMPOLINE_PROGRAM && ixs[main_idx].data.get(v::CLAIM_EXIT_V3_IX_LEN + 64) == Some(&2) {
            // Like the node, use a V1 transaction for calls beyond the legacy packet size.
            use solana_message::{v1, VersionedMessage};
            use solana_transaction::versioned::VersionedTransaction;
            let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
            let msg = v1::Message::try_compile_with_config(&payer.pubkey(), &ixs[1..], svm.latest_blockhash(), config).unwrap();
            return svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(msg), &signers).unwrap());
        }
        svm.send_transaction(Transaction::new_signed_with_payer(
            &ixs,
            Some(&payer.pubkey()),
            &signers,
            svm.latest_blockhash(),
        ))
    };
    let (now, older) = (run(&mut b.lean), run(&mut b.older[1]));
    both_layouts("lean", &ixs[main_idx].data, &now, &older);
    for result in [&now, &older] {
        observe(match result { Ok(m) => &m.logs, Err(e) => &e.meta.logs });
    }
    for k in accounts.iter().map(|a| a.pubkey).chain([payer.pubkey(), b.vault]) {
        let [x, y] = [&b.lean, &b.older[1]].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
        assert!(x == y, "{k}: now {x:?}\nin the older layout {y:?}");
    }
    match now {
        Ok(m) => Ok(m.compute_units_consumed),
        Err(e) => {
            let log = e.meta.logs.join("\n");
            let prefix = format!("Program {program} failed: custom program error: 0x");
            let check = log
                .lines()
                .find(|l| l.contains(&prefix))
                .and_then(|l| u64::from_str_radix(l.strip_prefix(&prefix)?, 16).ok()?.checked_sub(1));
            assert!(b.quiet || check.is_some() || !log.contains("ccess violation"), "a fault that is no check's: {log}");
            if program == TRAMPOLINE_PROGRAM && ixs[main_idx].data.get(v::CLAIM_EXIT_V3_IX_LEN + 64) == Some(&2) && check.is_none() {
                eprintln!("sweep failed with {:?}\n{log}", e.err);
            }
            Err(check)
        }
    }
}

/// Initialize a clean v3 `Vault` PDA whose forced entries pay nothing and whose sealed ones name no window, and return
/// `(vault_addr, vk_hash, escape_vk_hash)`.
pub fn init_clean_vault(
    b: &mut Both,
    ns: [u8; 32],
    committee_root: [u8; 32],
    genesis_root: [u8; 32],
    lag_slots: u64,
    force_window: u64,
    wind_slots: u64,
) -> (Address, [u8; 32], [u8; 32]) {
    try_init(b, ns, committee_root, genesis_root, [lag_slots, force_window, wind_slots], 0, 0).unwrap()
}

#[allow(clippy::type_complexity)]
fn try_init(
    b: &mut Both,
    ns: [u8; 32],
    committee_root: [u8; 32],
    genesis_root: [u8; 32],
    [lag_slots, force_window, wind_slots]: [u64; 3],
    forced_fee: u64,
    seal_window_log2: u8,
) -> Result<(Address, [u8; 32], [u8; 32]), Option<u64>> {
    let authority = b.payer.pubkey();
    let vault = at(&[v::VAULT_SEED, authority.as_ref(), &ns]);
    let vk_hash = v::settle_vk_hash_v3(&H, DECIDER_PROGRAM.as_array(), &CIRCUIT_KEY_ID, vault.as_array());
    let esc_vk_hash = v::escape_vk_hash_v3(&H, ESCAPE_PROGRAM.as_array(), &ESCAPE_CIRCUIT_KEY_ID, vault.as_array());
    let ix = v::encode_init_vault_v3(
        &ns,
        DECIDER_PROGRAM.as_array(),
        TRAMPOLINE_PROGRAM.as_array(),
        &vk_hash,
        &esc_vk_hash,
        &committee_root,
        &[0xEE; 32],
        &genesis_root,
        lag_slots,
        force_window,
        wind_slots,
        forced_fee,
        seal_window_log2,
    );
    let accts = metas(&v::init_vault_v3_accounts(*authority.as_array(), *vault.as_array(), *SYSTEM.as_array()));
    send_lean(b, PROGRAM, &[], accts, ix.to_vec(), &[])?;
    b.vault = vault;
    Ok((vault, vk_hash, esc_vk_hash))
}

pub(super) fn make_mint_bytes(authority: &[u8; 32], supply: u64, decimals: u8) -> Vec<u8> {
    let mut m = vec![0u8; MINT_LEN];
    m[0] = 1;
    m[4..36].copy_from_slice(authority);
    m[36..44].copy_from_slice(&supply.to_le_bytes());
    m[44] = decimals;
    m[45] = 1;
    m
}

pub(super) fn make_token_bytes(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; TOKEN_LEN];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

/// Build a 2-signature Ed25519 precompile instruction over two distinct messages `(m0, m1)` signed by `signer`.
fn ed25519_two_msgs(signer: &Keypair, m0: &[u8], m1: &[u8]) -> Instruction {
    let first = 2 + 14 * 2;
    let mut head = vec![2u8, 0u8];
    let mut body = Vec::new();
    for m in [m0, m1] {
        let at = first + body.len();
        for x in [at, 0xffff, at + 64, 0xffff, at + 96, m.len(), 0xffff] {
            head.extend_from_slice(&(x as u16).to_le_bytes());
        }
        body.extend_from_slice(signer.sign_message(m).as_ref());
        body.extend_from_slice(signer.pubkey().as_ref());
        body.extend_from_slice(m);
    }
    head.extend_from_slice(&body);
    Instruction {
        program_id: sealed::ED25519,
        accounts: vec![],
        data: head,
    }
}

#[test]
fn clean_opcodes_manifests_and_retired_opcode_refusal() {
    let vault_ops_path = format!("{}/artifacts/vault_node.opcodes", env!("CARGO_MANIFEST_DIR"));
    let vault_emitted: Vec<u8> = std::fs::read_to_string(&vault_ops_path)
        .unwrap_or_else(|e| panic!("missing {vault_ops_path}: {e}"))
        .lines()
        .map(|l| l.parse().expect("an opcode a line"))
        .collect();
    assert_eq!(vault_emitted.as_slice(), &v::VAULT_NODE_OPCODES);

    let stake_ops_path = format!("{}/artifacts/stake.opcodes", env!("CARGO_MANIFEST_DIR"));
    let stake_emitted: Vec<u8> = std::fs::read_to_string(&stake_ops_path)
        .unwrap_or_else(|e| panic!("missing {stake_ops_path}: {e}"))
        .lines()
        .map(|l| l.parse().expect("an opcode a line"))
        .collect();
    assert_eq!(stake_emitted.as_slice(), &v::STAKE_OPCODES);

    let mut b = both();
    let me = b.payer.pubkey();
    for retired in [
        0u8,
        8,
        OP_INIT_VK,
        v::OPEN,
        v::DEPOSIT,
        v::SETTLE,
        v::CLAIM,
        v::HANDOFF,
        v::STAKER_BOND,
        v::ANCHOR,
        v::RUN_OPEN,
        v::CHECK_OPEN,
        v::CHECK_SETTLE,
        v::CLAIMS_OPEN,
        v::WIND_OUT,
        v::RECLAIM,
        v::ESCAPE,
        v::DEPOSIT_CLOSE,
        v::TOKEN_SEND,
        v::POST,
        v::TRAMPOLINE_OP,
        v::SEAL,
        v::TAKE_DECIDER,
    ] {
        assert_eq!(
            send_lean(&mut b, PROGRAM, &[], vec![by(me)], vec![retired], &[]),
            Err(Some(8)),
            "retired opcode {retired} must be rejected at dispatch"
        );
    }
    for bad_stake in [0u8, 5, 37, 81] {
        assert_eq!(
            send_lean(&mut b, STAKE_PROGRAM, &[], vec![by(me)], vec![bad_stake], &[]),
            Err(Some(8)),
            "invalid stake opcode {bad_stake} must be rejected at dispatch"
        );
    }
}

#[test]
fn vault_v3_sol_lifecycle_settle_lag_force_window_and_outbox_close() {
    let mut b = both();
    b.clock(100, 1_000);
    let me = b.payer.pubkey();

    // `OP_INIT_VAULT (1)` parameter validation teeth.
    let ns_bad = [0x90u8; 32];
    let bad_vault = at(&[v::VAULT_SEED, me.as_ref(), &ns_bad]);
    let bad_accts = metas(&v::init_vault_v3_accounts(*me.as_array(), *bad_vault.as_array(), *SYSTEM.as_array()));
    // Zero decider_program refused (check 105); self decider_program refused (check 106); zero lag_slots refused (check 110); force_window > wind_slots refused (check 111).
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts.clone(),
            v::encode_init_vault_v3(&ns_bad, &[0; 32], TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 50, 100, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(105))
    );
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts.clone(),
            v::encode_init_vault_v3(&ns_bad, PROGRAM.as_array(), TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 50, 100, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(106))
    );
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts.clone(),
            v::encode_init_vault_v3(&ns_bad, DECIDER_PROGRAM.as_array(), TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 0, 100, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(110))
    );
    // Opt-in flag with zero lag_slots or with reserved bits (27..62) set is refused (check 110).
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts.clone(),
            v::encode_init_vault_v3_with_flags(&ns_bad, DECIDER_PROGRAM.as_array(), TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 0, true, 100, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(110))
    );
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts.clone(),
            v::encode_init_vault_v3(&ns_bad, DECIDER_PROGRAM.as_array(), TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 50 | (1u64 << 62), 100, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(110))
    );
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            bad_accts,
            v::encode_init_vault_v3(&ns_bad, DECIDER_PROGRAM.as_array(), TRAMPOLINE_PROGRAM.as_array(), &[1; 32], &[2; 32], &[3; 32], &[4; 32], &[5; 32], 50, 300, 200, 0, 0).to_vec(),
            &[],
        ),
        Err(Some(111))
    );

    let comm_0 = [0x77u8; 32];
    let root_0 = [0x10u8; 32];
    let (vault, _vk_hash, _esc_vk) = init_clean_vault(&mut b, [0x91; 32], comm_0, root_0, 50, 100, 300);
    let parsed_v0 = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((parsed_v0.batch_seq, parsed_v0.inbox_seq, parsed_v0.last_l1_ref_slot, parsed_v0.sol_reserve), (0, 0, 100, 0));
    assert!(!parsed_v0.allow_forced_public_tx);
    assert_eq!(parsed_v0.lag_slots, 50);

    assert_eq!(parsed_v0.last_inbox_progress_slot, 100);

    // Enqueue 2 SOL deposits at slots 110 and 120.
    b.clock(110, 1_010);
    let inbox_0 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    let refund_0 = Keypair::new_from_array([0x41; 32]).pubkey();
    b.put(refund_0, SYSTEM, 1_000_000, vec![]);
    let enq_0 = v::encode_enqueue_v3(&[0; 32], 5_000_000, refund_0.as_array(), &[0xAA; 32], v::INBOX_KIND_DEPOSIT, 0, b"first-forced");
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_0.as_array(), *SYSTEM.as_array())),
        enq_0,
        &[],
    )
    .unwrap();

    b.clock(120, 1_020);
    let inbox_1 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &1u64.to_le_bytes()]);
    let enq_1_accts = metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_1.as_array(), *SYSTEM.as_array()));
    let mut public_msg = vec![1, 0, 0, 1];
    public_msg.extend(me.as_array());
    public_msg.extend([0; 33]);
    // Default-closed vault (`allow_forced_public_tx == false`) MUST refuse native (`mint == [0; 32]`)
    // forced public calls (`kind == 1`), even with a valid 1-signer legacy message, leaving
    // `inbox_seq`, `inbox_chain`, and `sol_reserve` unchanged (check 202).
    let v_before_refusal = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!(
        send_lean(&mut b, PROGRAM, &[], enq_1_accts.clone(), v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_0.as_array(), me.as_array(), v::INBOX_KIND_FORCED_PUBLIC_TX, 0, &public_msg), &[]),
        Err(Some(202)),
    );
    let v_after_refusal = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!(
        (v_after_refusal.inbox_seq, v_after_refusal.inbox_chain, v_after_refusal.sol_reserve),
        (v_before_refusal.inbox_seq, v_before_refusal.inbox_chain, v_before_refusal.sol_reserve),
    );
    // Second SOL deposit succeeds on the default-closed vault.
    let enq_1 = v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_0.as_array(), me.as_array(), v::INBOX_KIND_DEPOSIT, 0, b"second-deposit");
    send_lean(&mut b, PROGRAM, &[], enq_1_accts, enq_1, &[]).unwrap();

    // Opt-in vault (`allow_forced_public_tx == true`, bit 63 of `v3LagSlots` set at creation)
    // accepts valid 1-signer legacy native forced public calls, rejects malformed ones (check 202),
    // and masks bit 63 when enforcing `lag_slots == 50` during `OP_SETTLE` (check 326).
    {
        let mut b_opt = both();
        let me_opt = b_opt.payer.pubkey();
        b_opt.clock(100, 1_000);
        let refund_opt = Keypair::new_from_array([0x41; 32]).pubkey();
        b_opt.put(refund_opt, SYSTEM, 1_000_000, vec![]);
        let mut public_msg_opt = vec![1, 0, 0, 1];
        public_msg_opt.extend(me_opt.as_array());
        public_msg_opt.extend([0; 33]);

        let ns_opt = [0x92u8; 32];
        let vault_opt = at(&[v::VAULT_SEED, me_opt.as_ref(), &ns_opt]);
        let vk_opt = v::settle_vk_hash_v3(&H, DECIDER_PROGRAM.as_array(), &CIRCUIT_KEY_ID, vault_opt.as_array());
        let evk_opt = v::escape_vk_hash_v3(&H, ESCAPE_PROGRAM.as_array(), &ESCAPE_CIRCUIT_KEY_ID, vault_opt.as_array());
        let init_opt = v::encode_init_vault_v3_with_flags(
            &ns_opt,
            DECIDER_PROGRAM.as_array(),
            TRAMPOLINE_PROGRAM.as_array(),
            &vk_opt,
            &evk_opt,
            &comm_0,
            &[0xEE; 32],
            &root_0,
            50,
            true,
            100,
            300,
            0,
            0,
        );
        send_lean(
            &mut b_opt,
            PROGRAM,
            &[],
            metas(&v::init_vault_v3_accounts(*me_opt.as_array(), *vault_opt.as_array(), *SYSTEM.as_array())),
            init_opt.to_vec(),
            &[],
        )
        .unwrap();
        let parsed_opt = v::VaultV3::from_bytes(&b_opt.get(&vault_opt).data).unwrap();
        assert!(parsed_opt.allow_forced_public_tx);
        assert_eq!(parsed_opt.lag_slots, 50);

        b_opt.clock(120, 1_020);
        let opt_in0 = at(&[v::INBOX_V3_SEED, vault_opt.as_ref(), &0u64.to_le_bytes()]);
        let opt_in0_accts = metas(&v::enqueue_sol_v3_accounts(*me_opt.as_array(), *vault_opt.as_array(), *opt_in0.as_array(), *SYSTEM.as_array()));
        // Native forced public tx still requires one writable signer equal to payer and l2_recipient, legacy message, 1..=127 keys (check 202).
        assert_eq!(
            send_lean(&mut b_opt, PROGRAM, &[], opt_in0_accts.clone(), v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_opt.as_array(), me_opt.as_array(), v::INBOX_KIND_FORCED_PUBLIC_TX, 0, b"second-tx"), &[]),
            Err(Some(202)),
        );
        assert_eq!(
            send_lean(&mut b_opt, PROGRAM, &[], opt_in0_accts.clone(), v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_opt.as_array(), &[0xBB; 32], v::INBOX_KIND_FORCED_PUBLIC_TX, 0, &public_msg_opt), &[]),
            Err(Some(202)),
        );
        for (idx, val) in [(0usize, 0x80u8), (0, 2), (1, 1), (3, 0), (3, 128), (4, public_msg_opt[4] ^ 1)] {
            let mut bad = public_msg_opt.clone();
            bad[idx] = val;
            assert_eq!(
                send_lean(&mut b_opt, PROGRAM, &[], opt_in0_accts.clone(), v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_opt.as_array(), me_opt.as_array(), v::INBOX_KIND_FORCED_PUBLIC_TX, 0, &bad), &[]),
                Err(Some(202)),
            );
        }
        send_lean(
            &mut b_opt,
            PROGRAM,
            &[],
            opt_in0_accts,
            v::encode_enqueue_v3(&[0; 32], 3_000_000, refund_opt.as_array(), me_opt.as_array(), v::INBOX_KIND_FORCED_PUBLIC_TX, 0, &public_msg_opt),
            &[],
        )
        .unwrap();
        let parsed_opt_after = v::VaultV3::from_bytes(&b_opt.get(&vault_opt).data).unwrap();
        assert_eq!((parsed_opt_after.inbox_seq, parsed_opt_after.sol_reserve), (1, 3_000_000));
        // Also verify `lag_slots == 50` (not `50 | bit63`) is enforced on `OP_SETTLE` (check 326 at `120 + 50 = 170`).
        let opt_in1 = at(&[v::INBOX_V3_SEED, vault_opt.as_ref(), &1u64.to_le_bytes()]);
        send_lean(
            &mut b_opt,
            PROGRAM,
            &[],
            metas(&v::enqueue_sol_v3_accounts(*me_opt.as_array(), *vault_opt.as_array(), *opt_in1.as_array(), *SYSTEM.as_array())),
            v::encode_enqueue_v3(&[0; 32], 1_000_000, refund_opt.as_array(), &[0xAA; 32], v::INBOX_KIND_DEPOSIT, 0, b"opt-second"),
            &[],
        )
        .unwrap();
        b_opt.clock(195, 1_095);
        let (opt_rec0, _) = v::InboxRecordV3::from_account_bytes(&b_opt.get(&opt_in0).data).unwrap();
        let opt_rcpt = Address::new_from_array([0x69; 32]);
        let opt_outbox = at(&[v::OUTBOX_V3_SEED, vault_opt.as_ref(), &0u64.to_le_bytes()]);
        let opt_opener = Keypair::new_from_array([0x59; 32]).pubkey();
        b_opt.put(opt_opener, SYSTEM, 1_000_000, vec![]);
        let opt_settle_accts = metas(&v::settle_v3_accounts(
            *me_opt.as_array(),
            *vault_opt.as_array(),
            *opt_rcpt.as_array(),
            *opt_outbox.as_array(),
            *SYSTEM.as_array(),
            *opt_in0.as_array(),
            *opt_in1.as_array(),
        ));
        let opt_lag_bad = v::SettleStatementV3 {
            instance_id: *vault_opt.as_array(),
            pre_root: root_0,
            post_root: [0x29u8; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: [0; 32],
            exits_count: 0,
            exits_sol_total: 0,
            proved_committee_root: comm_0,
            consumed_inbox_chain: opt_rec0.chain,
            consumed_to: 1,
            l1_ref_slot: 170,
        };
        b_opt.put(opt_rcpt, DECIDER_PROGRAM, 10_000_000, opt_lag_bad.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opt_opener.as_array()).to_vec());
        assert_eq!(send_lean(&mut b_opt, PROGRAM, &[], opt_settle_accts.clone(), vec![v::OP_SETTLE], &[]), Err(Some(326)));
        let opt_lag_ok = v::SettleStatementV3 { l1_ref_slot: 169, ..opt_lag_bad };
        b_opt.put(opt_rcpt, DECIDER_PROGRAM, 10_000_000, opt_lag_ok.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opt_opener.as_array()).to_vec());
        send_lean(&mut b_opt, PROGRAM, &[], opt_settle_accts, vec![v::OP_SETTLE], &[]).unwrap();
    }

    let first = b.get(&inbox_0);
    let (rec0, pl0) = v::InboxRecordV3::from_account_bytes(&first.data).unwrap();
    assert_eq!((rec0.seq, rec0.posted_slot, rec0.amount, pl0), (0, 110, 5_000_000, &b"first-forced"[..]));
    let v_after_enq = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((v_after_enq.inbox_seq, v_after_enq.sol_reserve), (2, 8_000_000));

    // Batch 0 settles consuming prefix [0..1) (`consumed_to = 1 < inbox_seq = 2`), sealed at `l1_ref_slot = 130`.
    // Notice `Clock::slot` advances to `195` during proving (`195 >= rec1.posted_slot (120) + lag_slots (50) = 170`!),
    // proving non-suicidal `l1_ref_slot` liveness (`130 < 170` holds regardless of proving delay!).
    b.clock(195, 1_095);
    let opener = Keypair::new_from_array([0x51; 32]).pubkey();
    b.put(opener, SYSTEM, 1_000_000, vec![]);
    let bob = Keypair::new_from_array([0x52; 32]).pubkey();
    b.put(bob, SYSTEM, 1_000_000, vec![]);

    let exits_b0 = [
        v::ExitV3 { mint: [0; 32], amount: 2_000_000, decimals: 0, recipient: *bob.as_array(), call_hash: [0; 32] },
        v::ExitV3 { mint: [0; 32], amount: 500_000, decimals: 0, recipient: v::SETTLER_SENTINEL_V3, call_hash: [0; 32] },
    ];
    let exits_root_b0 = v::exit_v3_root(&H, vault.as_array(), &exits_b0);
    let root_1 = [0x20u8; 32];
    let receipt_pk = Address::new_from_array([0x60; 32]);
    let outbox_0 = at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    let settle_accts = metas(&v::settle_v3_accounts(
        *me.as_array(),
        *vault.as_array(),
        *receipt_pk.as_array(),
        *outbox_0.as_array(),
        *SYSTEM.as_array(),
        *inbox_0.as_array(),
        *inbox_1.as_array(),
    ));

    // Tooth 1: `post_root == pre_root` no-op replay receipt is refused (check 311).
    let noop_stmt = v::SettleStatementV3 {
        instance_id: *vault.as_array(),
        pre_root: root_0,
        post_root: root_0,
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: [0; 32],
        exits_count: 0,
        exits_sol_total: 0,
        proved_committee_root: comm_0,
        consumed_inbox_chain: rec0.chain,
        consumed_to: 1,
        l1_ref_slot: 130,
    };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, noop_stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    assert_eq!(send_lean(&mut b, PROGRAM, &[], settle_accts.clone(), vec![v::OP_SETTLE], &[]), Err(Some(311)));

    // Tooth 2: `l1_ref_slot >= rec1.posted_slot + lag_slots` (`170 >= 170`) is refused (check 326).
    let lag_violating_stmt = v::SettleStatementV3 { post_root: root_1, l1_ref_slot: 170, ..noop_stmt };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, lag_violating_stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    assert_eq!(send_lean(&mut b, PROGRAM, &[], settle_accts.clone(), vec![v::OP_SETTLE], &[]), Err(Some(326)));

    // Valid Batch 0 with a 640-byte multi-call `SolanaLift.LastProof` receipt account (`len > 448` with work scratch after byte 448!).
    let valid_b0 = v::SettleStatementV3 {
        post_root: root_1,
        exits_merkle_root: exits_root_b0,
        exits_count: 2,
        exits_sol_total: 2_500_000,
        l1_ref_slot: 130,
        ..noop_stmt
    };
    let mut multi_call_rcpt = valid_b0.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec();
    multi_call_rcpt.extend_from_slice(&[0xABu8; 192]); // `inCalls` scratch past byte 448
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, multi_call_rcpt);
    send_lean(&mut b, PROGRAM, &[], settle_accts.clone(), vec![v::OP_SETTLE], &[]).unwrap();
    // Immediate replay of the exact same `VerifiedReceipt` is refused (check 311 `pre_root != vault.state_root`)!
    assert_eq!(send_lean(&mut b, PROGRAM, &[], settle_accts, vec![v::OP_SETTLE], &[]), Err(Some(311)));

    let v_b0 = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((v_b0.batch_seq, v_b0.consumed_seq, v_b0.sol_reserve, v_b0.state_root), (1, 1, 5_500_000, root_1));

    // `OP_CLOSE_CONSUMED_INBOX (5)`: refuses unconsumed `inbox_1` (check 505), closes consumed `inbox_0` to `refund_0`.
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::close_consumed_inbox_v3_accounts(*vault.as_array(), *inbox_1.as_array(), *refund_0.as_array(), *me.as_array())),
            vec![v::OP_CLOSE_CONSUMED_INBOX],
            &[],
        ),
        Err(Some(505))
    );
    let refund_before = b.get(&refund_0).lamports;
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::close_consumed_inbox_v3_accounts(*vault.as_array(), *inbox_0.as_array(), *refund_0.as_array(), *me.as_array())),
        vec![v::OP_CLOSE_CONSUMED_INBOX],
        &[],
    )
    .unwrap();
    assert!(b.lean.get_account(&inbox_0).is_none());
    assert!(b.get(&refund_0).lamports > refund_before);

    // Zero-advance `OP_SETTLE (3)` (`consumed_to == consumed_seq == 1`, `consumed_inbox_chain == [0; 32]`) + `SSQROT01` rotation
    // succeeds even though `inbox_0` was closed!
    assert_eq!(v_b0.last_inbox_progress_slot, 195);
    b.clock(290, 1_190);
    let comm_1 = [0x88u8; 32];
    let enc_1 = [0x99u8; 32];
    let rot_hash = v::rotation_update_hash_v3(&H, &comm_1, &enc_1);
    let root_2 = [0x30u8; 32];
    let b1_stmt = v::SettleStatementV3 {
        instance_id: *vault.as_array(),
        pre_root: root_1,
        post_root: root_2,
        next_committee_or_enc_update: rot_hash,
        exits_merkle_root: [0; 32],
        exits_count: 0,
        exits_sol_total: 0,
        proved_committee_root: comm_0,
        consumed_inbox_chain: [0; 32],
        consumed_to: 1,
        l1_ref_slot: v_b0.last_l1_ref_slot,
    };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, b1_stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    let settle_b1_accts = metas(&v::settle_v3_accounts(
        *me.as_array(),
        *vault.as_array(),
        *receipt_pk.as_array(),
        *vault.as_array(),
        *SYSTEM.as_array(),
        *vault.as_array(),
        *inbox_1.as_array(),
    ));
    send_lean(&mut b, PROGRAM, &[], settle_b1_accts, v::encode_settle_rotation_v3(&comm_1, &enc_1).to_vec(), &[]).unwrap();
    let v_b1 = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((v_b1.epoch, v_b1.committee_root, v_b1.epoch_enc_key_hash, v_b1.batch_seq), (1, comm_1, enc_1, 2));

    // The committee rotated five slots before the deadline without advancing the inbox.
    // A self-proposal must still be possible at 296, but only with progress.
    assert_eq!((v_b1.last_inbox_progress_slot, v_b1.last_settle_slot), (195, 290));
    assert_eq!(v_b1.bump, parsed_v0.bump);
    let (rec1, _) = v::InboxRecordV3::from_account_bytes(&b.get(&inbox_1).data).unwrap();
    let root_3 = [0x40u8; 32];
    let outbox_2 = at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &2u64.to_le_bytes()]);
    let settle_b2_accts = metas(&v::settle_v3_accounts(
        *me.as_array(),
        *vault.as_array(),
        *receipt_pk.as_array(),
        *outbox_2.as_array(),
        *SYSTEM.as_array(),
        *vault.as_array(),
        *vault.as_array(),
    ));
    let self_prop_stmt = v::SettleStatementV3 {
        instance_id: *vault.as_array(),
        pre_root: root_2,
        post_root: root_3,
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: [0; 32],
        exits_count: 0,
        exits_sol_total: 0,
        proved_committee_root: [0; 32],
        consumed_inbox_chain: rec1.chain,
        consumed_to: 2,
        l1_ref_slot: 195,
    };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, self_prop_stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    b.clock(295, 1_195);
    assert_eq!(send_lean(&mut b, PROGRAM, &[], settle_b2_accts.clone(), vec![v::OP_SETTLE], &[]), Err(Some(317)));
    b.clock(296, 1_196);
    let no_progress_self_prop = v::SettleStatementV3 { consumed_to: 1, consumed_inbox_chain: [0; 32], ..self_prop_stmt };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, no_progress_self_prop.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::settle_v3_accounts(*me.as_array(), *vault.as_array(), *receipt_pk.as_array(), *outbox_2.as_array(), *SYSTEM.as_array(), *vault.as_array(), *inbox_1.as_array())),
            vec![v::OP_SETTLE],
            &[],
        ),
        Err(Some(318))
    );
    // A self-proposal names no committee, so it hands the vault over to nobody (check 338): its receipt
    // would open a successor of the settler's own choosing.
    let (their_committee, their_key) = ([0x66u8; 32], [0x67u8; 32]);
    let hijack = v::SettleStatementV3 { next_committee_or_enc_update: v::rotation_update_hash_v3(&H, &their_committee, &their_key), ..self_prop_stmt };
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, hijack.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    assert_eq!(
        send_lean(&mut b, PROGRAM, &[], settle_b2_accts.clone(), v::encode_settle_rotation_v3(&their_committee, &their_key).to_vec(), &[]),
        Err(Some(338))
    );
    let kept = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((kept.committee_root, kept.epoch_enc_key_hash, kept.epoch), (v_b1.committee_root, v_b1.epoch_enc_key_hash, v_b1.epoch));
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, self_prop_stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    send_lean(&mut b, PROGRAM, &[], settle_b2_accts, vec![v::OP_SETTLE], &[]).unwrap();
    let advanced = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((advanced.state_root, advanced.last_inbox_progress_slot), (root_3, 296));

    // With an empty inbox even an off-chain settlement refreshes both clocks.
    let idle = v::SettleStatementV3 {
        pre_root: root_3, post_root: [0x41; 32], proved_committee_root: comm_1,
        consumed_inbox_chain: [0; 32], ..self_prop_stmt
    };
    b.clock(300, 1_200);
    b.put(receipt_pk, DECIDER_PROGRAM, 10_000_000, idle.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    let accounts = metas(&v::settle_v3_accounts(*me.as_array(), *vault.as_array(), *receipt_pk.as_array(),
        *vault.as_array(), *SYSTEM.as_array(), *vault.as_array(), *vault.as_array()));
    send_lean(&mut b, PROGRAM, &[], accounts, vec![v::OP_SETTLE], &[]).unwrap();
    let empty = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((empty.last_inbox_progress_slot, empty.last_settle_slot), (300, 300));

    // `OP_CLAIM_EXIT (4)` on Batch 0 (`outbox_0`): claim exit 0 (Bob) and exit 1 (`SETTLER_SENTINEL` -> `opener`), closing `outbox_0`!
    let (_, sibs_0) = v::exit_v3_proof(&H, vault.as_array(), &exits_b0, 0);
    let claim_0_ix = v::encode_claim_exit_v3(0, 0, &exits_b0[0], &sibs_0);
    let claim_0_accts = metas(&v::claim_exit_sol_v3_accounts(*vault.as_array(), *outbox_0.as_array(), *bob.as_array(), *opener.as_array()));
    let bob_pre = b.get(&bob).lamports;
    send_lean(&mut b, PROGRAM, &[], claim_0_accts.clone(), claim_0_ix.to_vec(), &[]).unwrap();
    assert_eq!(b.get(&bob).lamports - bob_pre, 2_000_000);
    // Double-claim is refused at bitmap check 412!
    assert_eq!(send_lean(&mut b, PROGRAM, &[], claim_0_accts, claim_0_ix.to_vec(), &[]), Err(Some(412)));

    let (_, sibs_1) = v::exit_v3_proof(&H, vault.as_array(), &exits_b0, 1);
    let claim_1_ix = v::encode_claim_exit_v3(0, 1, &exits_b0[1], &sibs_1);
    let claim_1_accts = metas(&v::claim_exit_sol_v3_accounts(*vault.as_array(), *outbox_0.as_array(), *opener.as_array(), *opener.as_array()));
    let opener_pre = b.get(&opener).lamports;
    let outbox_rent = b.get(&outbox_0).lamports;
    send_lean(&mut b, PROGRAM, &[], claim_1_accts, claim_1_ix.to_vec(), &[]).unwrap();
    assert_eq!(b.get(&opener).lamports - opener_pre, 500_000 + outbox_rent);
    assert!(b.lean.get_account(&outbox_0).is_none(), "BatchOutbox must close once claimed_count == exits_count");
}

/// A leaf names its vault and its place in the tree, and no batch: a settlement's statement has no word for the
/// number L1 gives it, so a proof could not be held to one. One list of exits settles twice in a row under one
/// root and each outbox pays by the same path. A tree whose leaves hash a batch number settles as well, and then
/// pays nobody: that is what a prover could have done to every exit of a batch.
#[test]
fn an_exit_tree_is_of_no_batch_number() {
    use dsig_solana_wire::keccak::Keccak256Oracle as _;
    let mut b = both();
    b.clock(100, 1_000);
    let me = b.payer.pubkey();
    let (genesis, comm) = ([0x10u8; 32], [0x11u8; 32]);
    let (vault, _, _) = init_clean_vault(&mut b, [0x77; 32], comm, genesis, 50, 100, 200);
    let bob = Keypair::new_from_array([0x71; 32]).pubkey();
    let opener = Keypair::new_from_array([0x72; 32]).pubkey();
    b.put(bob, SYSTEM, 1_000_000, vec![]);
    b.put(opener, SYSTEM, 1_000_000, vec![]);
    let inbox_0 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_0.as_array(), *SYSTEM.as_array())),
        v::encode_enqueue_v3(&[0; 32], 3_000_000, me.as_array(), bob.as_array(), v::INBOX_KIND_DEPOSIT, 0, b""),
        &[],
    )
    .unwrap();
    let tip = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().inbox_chain;
    // An amount that the ledger's deposit could not take would wait in the queue for ever, and everything behind it.
    let inbox_1 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &1u64.to_le_bytes()]);
    let too_much = |b: &mut Both, amount: u64| {
        send_lean(
            b,
            PROGRAM,
            &[],
            metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_1.as_array(), *SYSTEM.as_array())),
            v::encode_enqueue_v3(&[0; 32], amount, me.as_array(), bob.as_array(), v::INBOX_KIND_DEPOSIT, 0, b""),
            &[],
        )
    };
    assert_eq!(too_much(&mut b, 1 << 62), Err(Some(209)));
    assert_eq!(too_much(&mut b, u64::MAX), Err(Some(209)));

    let exit = v::ExitV3 { mint: [0; 32], amount: 1_000_000, decimals: 0, recipient: *bob.as_array(), call_hash: [0; 32] };
    let (root, path) = v::exit_v3_proof(&H, vault.as_array(), &[exit], 0);
    let outbox = |seq: u64| at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &seq.to_le_bytes()]);
    let settle = |b: &mut Both, seq: u64, exits_merkle_root: [u8; 32]| {
        let stmt = v::SettleStatementV3 {
            instance_id: *vault.as_array(),
            pre_root: if seq == 0 { genesis } else { [0x20 + seq as u8 - 1; 32] },
            post_root: [0x20 + seq as u8; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root,
            exits_count: 1,
            exits_sol_total: 1_000_000,
            proved_committee_root: comm,
            consumed_inbox_chain: if seq == 0 { tip } else { [0; 32] },
            consumed_to: 1,
            l1_ref_slot: 100,
        };
        let rcpt = Address::new_from_array([0xA0 + seq as u8; 32]);
        b.put(rcpt, DECIDER_PROGRAM, 10_000_000, stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
        let accounts = metas(&v::settle_v3_accounts(
            *me.as_array(),
            *vault.as_array(),
            *rcpt.as_array(),
            *outbox(seq).as_array(),
            *SYSTEM.as_array(),
            *vault.as_array(),
            *vault.as_array(),
        ));
        send_lean(b, PROGRAM, &[], accounts, vec![v::OP_SETTLE], &[]).unwrap();
        assert_eq!(v::BatchOutboxV3::from_bytes(&b.get(&outbox(seq)).data).unwrap().exits_merkle_root, exits_merkle_root);
    };
    let claim = |b: &mut Both, seq: u64| {
        let accounts = metas(&v::claim_exit_sol_v3_accounts(*vault.as_array(), *outbox(seq).as_array(), *bob.as_array(), *opener.as_array()));
        send_lean(b, PROGRAM, &[], accounts, v::encode_claim_exit_v3(seq, 0, &exit, &path).to_vec(), &[])
    };

    // The same root in batches 0 and 1, and the same path pays in both.
    settle(&mut b, 0, root);
    settle(&mut b, 1, root);
    let had = b.get(&bob).lamports;
    claim(&mut b, 1).unwrap();
    claim(&mut b, 0).unwrap();
    assert_eq!(b.get(&bob).lamports - had, 2_000_000);
    assert!(b.lean.get_account(&outbox(0)).is_none() && b.lean.get_account(&outbox(1)).is_none());

    // Leaves that hash the batch number give another root. It settles, since no check can tell, and its exit is lost.
    let numbered = H.keccak256_slices(&[
        v::EXIT_LEAF_TAG_V3,
        vault.as_array(),
        &2u64.to_le_bytes(),
        &0u64.to_le_bytes(),
        &exit.mint,
        &exit.amount.to_le_bytes(),
        &exit.decimals.to_le_bytes(),
        &exit.recipient,
        &exit.call_hash,
    ]);
    let other = v::exit_v3_root_of_path(&H, numbered, 0, &path);
    assert_ne!(other, root);
    settle(&mut b, 2, other);
    assert_eq!(claim(&mut b, 2), Err(Some(411)));
    assert_eq!(v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().sol_reserve, 0);
}

#[test]
fn vault_v3_spl_and_token2022_auto_reserve_and_fee_on_transfer_tooth() {
    for tok_prog_bytes in [TOKEN, TOKEN_2022] {
        let mut b = both();
        b.clock(100, 1_000);
        let me = b.payer.pubkey();
        let tok_prog = Address::new_from_array(tok_prog_bytes);
        let comm = [0x33u8; 32];
        let root_0 = [0x11u8; 32];
        let (vault, _, _) = init_clean_vault(&mut b, [tok_prog_bytes[0]; 32], comm, root_0, 50, 100, 300);

        let mint = Address::new_from_array([0x31; 32]);
        let user_ata = Address::new_from_array([0x32; 32]);
        let dest_ata = Address::new_from_array([0x33; 32]);
        let bob = Keypair::new_from_array([0x34; 32]).pubkey();
        let reserve = at(&[v::RESERVE_V3_SEED, vault.as_ref(), mint.as_ref()]);
        b.put(mint, tok_prog, 10_000_000, make_mint_bytes(&[0x99; 32], 1_000_000, 6));
        b.put(user_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &me, 50_000));
        b.put(dest_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &bob, 0));

        // First `OP_ENQUEUE (2)` auto-creates & initializes `[b"SSQRESRV", vault, mint]`!
        let inbox_0 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
        let enq_accts_0 = metas(&v::enqueue_spl_v3_accounts(
            *me.as_array(),
            *vault.as_array(),
            *inbox_0.as_array(),
            *SYSTEM.as_array(),
            *user_ata.as_array(),
            *mint.as_array(),
            *reserve.as_array(),
            tok_prog_bytes,
        ));
        // Wrong decimals (9 instead of 6) refused at check 223!
        assert_eq!(
            send_lean(
                &mut b,
                PROGRAM,
                &[],
                enq_accts_0.clone(),
                v::encode_enqueue_v3(mint.as_array(), 12_000, me.as_array(), bob.as_array(), v::INBOX_KIND_DEPOSIT, 9, b""),
                &[],
            ),
            Err(Some(223))
        );
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            enq_accts_0,
            v::encode_enqueue_v3(mint.as_array(), 12_000, me.as_array(), bob.as_array(), v::INBOX_KIND_DEPOSIT, 6, b""),
            &[],
        )
        .unwrap();
        assert_eq!(word(&b.get(&reserve).data, 64), 12_000);

        // Second `OP_ENQUEUE (2)` reuses the existing reserve ATA seamlessly.
        let inbox_1 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &1u64.to_le_bytes()]);
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::enqueue_spl_v3_accounts(
                *me.as_array(),
                *vault.as_array(),
                *inbox_1.as_array(),
                *SYSTEM.as_array(),
                *user_ata.as_array(),
                *mint.as_array(),
                *reserve.as_array(),
                tok_prog_bytes,
            )),
            v::encode_enqueue_v3(mint.as_array(), 8_000, me.as_array(), bob.as_array(), v::INBOX_KIND_DEPOSIT, 6, b""),
            &[],
        )
        .unwrap();
        assert_eq!(word(&b.get(&reserve).data, 64), 20_000);

        // Settle & claim SPL Token exit (`TransferChecked` tag 12 signed by `vault` PDA!).
        let exits = [v::ExitV3 {
            mint: *mint.as_array(),
            amount: 15_000,
            decimals: 6,
            recipient: *bob.as_array(),
            call_hash: [0; 32],
        }];
        let (exits_root, sibs) = v::exit_v3_proof(&H, vault.as_array(), &exits, 0);
        let v_now = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
        let stmt = v::SettleStatementV3 {
            instance_id: *vault.as_array(),
            pre_root: root_0,
            post_root: [0x22; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: exits_root,
            exits_count: 1,
            exits_sol_total: 0,
            proved_committee_root: comm,
            consumed_inbox_chain: v_now.inbox_chain,
            consumed_to: 2,
            l1_ref_slot: 100,
        };
        let rcpt = Address::new_from_array([0x81; 32]);
        let outbox = at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
        b.put(rcpt, DECIDER_PROGRAM, 10_000_000, stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], me.as_array()).to_vec());
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::settle_v3_accounts(*me.as_array(), *vault.as_array(), *rcpt.as_array(), *outbox.as_array(), *SYSTEM.as_array(), *vault.as_array(), *vault.as_array())),
            vec![v::OP_SETTLE],
            &[],
        )
        .unwrap();

        // Wrong recipient ATA (`user_ata` owned by `me` instead of `bob`) refused at check 445!
        let claim_ix = v::encode_claim_exit_v3(0, 0, &exits[0], &sibs);
        assert_eq!(
            send_lean(
                &mut b,
                PROGRAM,
                &[],
                metas(&v::claim_exit_spl_v3_accounts(*vault.as_array(), *outbox.as_array(), *user_ata.as_array(), *me.as_array(), *reserve.as_array(), *mint.as_array(), tok_prog_bytes)),
                claim_ix.to_vec(),
                &[],
            ),
            Err(Some(445))
        );
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::claim_exit_spl_v3_accounts(*vault.as_array(), *outbox.as_array(), *dest_ata.as_array(), *me.as_array(), *reserve.as_array(), *mint.as_array(), tok_prog_bytes)),
            claim_ix.to_vec(),
            &[],
        )
        .unwrap();
        assert_eq!((word(&b.get(&dest_ata).data, 64), word(&b.get(&reserve).data, 64)), (15_000, 5_000));
        assert!(b.lean.get_account(&outbox).is_none());
    }

    // Fee-on-transfer Token-2022 mint tooth (`TransferFeeConfig = 1`, 100 bps = 1% fee):
    // `GetAccountDataSize (21)` auto-sizes the 178-byte reserve ATA, and `OP_ENQUEUE (2)` with `amount = 1_000`
    // credits the 990 spendable units. Ten more are withheld, unavailable to later claims.
    let mut b = both();
    b.clock(100, 1_000);
    let me = b.payer.pubkey();
    let tok22 = Address::new_from_array(TOKEN_2022);
    let (vault, _, _) = init_clean_vault(&mut b, [0xFE; 32], [0x33; 32], [0x11; 32], 50, 100, 300);

    let fee_mint = Address::new_from_array([0x71; 32]);
    let mut fee_mint_data = vec![0u8; 278];
    fee_mint_data[..82].copy_from_slice(&make_mint_bytes(&[0x99; 32], 1_000_000, 6));
    fee_mint_data[165] = 1; // AccountType::Mint
    fee_mint_data[166..168].copy_from_slice(&1u16.to_le_bytes()); // ExtensionType::TransferFeeConfig
    fee_mint_data[168..170].copy_from_slice(&108u16.to_le_bytes());
    // The older schedule rounds 101 tokens up to two withheld. At
    // epoch one the newer schedule caps the charge at seven tokens.
    fee_mint_data[250..258].copy_from_slice(&u64::MAX.to_le_bytes());
    fee_mint_data[258..260].copy_from_slice(&100u16.to_le_bytes());
    fee_mint_data[260..268].copy_from_slice(&1u64.to_le_bytes());
    fee_mint_data[268..276].copy_from_slice(&7u64.to_le_bytes());
    fee_mint_data[276..278].copy_from_slice(&101u16.to_le_bytes());
    b.put(fee_mint, tok22, 10_000_000, fee_mint_data);

    let fee_user_ata = Address::new_from_array([0x72; 32]);
    let mut fee_ata_data = vec![0u8; 178];
    fee_ata_data[..165].copy_from_slice(&make_token_bytes(&fee_mint, &me, 50_000));
    fee_ata_data[165] = 2; // AccountType::Account
    fee_ata_data[166..168].copy_from_slice(&2u16.to_le_bytes()); // ExtensionType::TransferFeeAmount
    fee_ata_data[168..170].copy_from_slice(&8u16.to_le_bytes());
    b.put(fee_user_ata, tok22, 10_000_000, fee_ata_data);

    let fee_reserve = at(&[v::RESERVE_V3_SEED, vault.as_ref(), fee_mint.as_ref()]);
    let (mut source, mut spendable, mut withheld) = (50_000, 0, 0);
    let mut prev = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().inbox_chain;
    for (seq, (epoch, gross, fee)) in [(0, 1_000, 10), (0, 101, 2), (1, 1_000, 7)].into_iter().enumerate() {
        let seq = seq as u64;
        let slot = 100 + seq;
        for svm in b.each() {
            svm.set_sysvar(&Clock { slot, epoch, unix_timestamp: 1_000, ..Default::default() });
        }
        let fee_inbox = at(&[v::INBOX_V3_SEED, vault.as_ref(), &seq.to_le_bytes()]);
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::enqueue_spl_v3_accounts(
                *me.as_array(), *vault.as_array(), *fee_inbox.as_array(), *SYSTEM.as_array(),
                *fee_user_ata.as_array(), *fee_mint.as_array(), *fee_reserve.as_array(), TOKEN_2022,
            )),
            v::encode_enqueue_v3(fee_mint.as_array(), gross, me.as_array(), &[0xAA; 32], v::INBOX_KIND_DEPOSIT, 6, b""),
            &[],
        ).unwrap();
        source -= gross;
        spendable += gross - fee;
        withheld += fee;
        assert_eq!(word(&b.get(&fee_user_ata).data, 64), source);
        assert_eq!(word(&b.get(&fee_reserve).data, 64), spendable);
        assert_eq!(word(&b.get(&fee_reserve).data, 170), withheld);
        assert_eq!(source + spendable + withheld, 50_000);
        let (record, _) = v::InboxRecordV3::from_account_bytes(&b.get(&fee_inbox).data).unwrap();
        assert_eq!(record.amount, gross - fee);
        prev = v::inbox_chain_link_v3(&H, &prev, seq, slot, fee_mint.as_array(), gross - fee,
            me.as_array(), &[0xAA; 32], v::INBOX_KIND_DEPOSIT, 6, &record.payload_hash);
        assert_eq!(record.chain, prev);
        assert_eq!(v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().inbox_chain, prev);
    }

    // The mint withholds seven tokens and a separate forced fee goes into the record in lamports.
    let (paid, _, _) = try_init(&mut b, [0xFC; 32], [0x33; 32], [0x11; 32], [50, 100, 300], 700_000, 0).unwrap();
    let before = v::VaultV3::from_bytes(&b.get(&paid).data).unwrap();
    let reserve = at(&[v::RESERVE_V3_SEED, paid.as_ref(), fee_mint.as_ref()]);
    let inbox = at(&[v::INBOX_V3_SEED, paid.as_ref(), &0u64.to_le_bytes()]);
    let kind = v::INBOX_KIND_FORCED_PUBLIC_TX;
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_spl_v3_accounts(
            *me.as_array(), *paid.as_array(), *inbox.as_array(), *SYSTEM.as_array(),
            *fee_user_ata.as_array(), *fee_mint.as_array(), *reserve.as_array(), TOKEN_2022,
        )),
        v::encode_enqueue_v3(fee_mint.as_array(), 1_000, me.as_array(), &[0xAA; 32], kind, 6, b"forced"),
        &[],
    ).unwrap();
    let account = b.get(&inbox);
    let (record, _) = v::InboxRecordV3::from_account_bytes(&account.data).unwrap();
    assert_eq!(record.amount, 993);
    assert_eq!(word(&b.get(&reserve).data, 64), 993);
    assert_eq!(word(&b.get(&reserve).data, 170), 7);
    assert_eq!(account.lamports, b.lean.minimum_balance_for_rent_exemption(account.data.len()) + 700_000);
    let chain = v::inbox_chain_link_v3(&H, &before.inbox_chain, 0, record.posted_slot, fee_mint.as_array(), 993,
        me.as_array(), &[0xAA; 32], kind, 6, &record.payload_hash);
    assert_eq!(record.chain, chain);
    assert_eq!(v::VaultV3::from_bytes(&b.get(&paid).data).unwrap().inbox_chain, chain);
}

#[test]
fn vault_v3_wind_out_reclaim_unconsumed_and_escape_frozen_sol_and_spl() {
    let mut b = both();
    b.clock(100, 1_000);
    let me = b.payer.pubkey();
    let tok_prog = Address::new_from_array(TOKEN);
    let comm = [0x44u8; 32];
    let root_0 = [0x15u8; 32];
    let (vault, _, _) = init_clean_vault(&mut b, [0x92; 32], comm, root_0, 50, 100, 200);

    let mint = Address::new_from_array([0x81; 32]);
    let user_ata = Address::new_from_array([0x82; 32]);
    let alice = Keypair::new_from_array([0x83; 32]).pubkey();
    b.put(alice, SYSTEM, 1_000_000, vec![]);
    let alice_ata = Address::new_from_array([0x84; 32]);
    let reserve = at(&[v::RESERVE_V3_SEED, vault.as_ref(), mint.as_ref()]);
    b.put(mint, tok_prog, 10_000_000, make_mint_bytes(&[0x99; 32], 1_000_000, 6));
    b.put(user_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &me, 100_000));
    b.put(alice_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &alice, 0));

    // Deposit 0 (SOL, consumed) + Deposit 1 (SPL, consumed) -> settle into `root_1`, then Deposit 2 (SOL, unconsumed) + Deposit 3 (SPL, unconsumed).
    let inbox_0 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_0.as_array(), *SYSTEM.as_array())),
        v::encode_enqueue_v3(&[0; 32], 8_000_000, alice.as_array(), alice.as_array(), v::INBOX_KIND_DEPOSIT, 0, b""),
        &[],
    )
    .unwrap();
    let inbox_1 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &1u64.to_le_bytes()]);
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_spl_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_1.as_array(), *SYSTEM.as_array(), *user_ata.as_array(), *mint.as_array(), *reserve.as_array(), TOKEN)),
        v::encode_enqueue_v3(mint.as_array(), 40_000, alice.as_array(), alice.as_array(), v::INBOX_KIND_DEPOSIT, 6, b""),
        &[],
    )
    .unwrap();

    let v_mid = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    let root_1 = [0x25u8; 32];
    let rcpt = Address::new_from_array([0x85; 32]);
    // Two SOL calls, one to the committed recipient and one to the outbox opener.
    let outbox = at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    let opener = Keypair::new_from_array([0x86; 32]).pubkey();
    b.put(opener, SYSTEM, 1_000_000, vec![]);
    let call = v::ExitV3 { mint: [0; 32], amount: 1_000_000, decimals: 0, recipient: *alice.as_array(), call_hash: [7; 32] };
    let exits = [call, v::ExitV3 { recipient: v::SETTLER_SENTINEL_V3, ..call }];
    let (root, _) = v::exit_v3_proof(&H, vault.as_array(), &exits, 0);
    let claim = |i: usize| {
        let (_, path) = v::exit_v3_proof(&H, vault.as_array(), &exits, i);
        v::encode_claim_exit_v3(0, i as u64, &exits[i], &path).to_vec()
    };
    let to = |dest: Address| metas(&v::claim_exit_sol_v3_accounts(*vault.as_array(), *outbox.as_array(), *dest.as_array(), *opener.as_array()));
    let stmt = v::SettleStatementV3 {
        instance_id: *vault.as_array(),
        pre_root: root_0,
        post_root: root_1,
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: root,
        exits_count: 2,
        exits_sol_total: 2_000_000,
        proved_committee_root: comm,
        consumed_inbox_chain: v_mid.inbox_chain,
        consumed_to: 2,
        l1_ref_slot: 100,
    };
    b.put(rcpt, DECIDER_PROGRAM, 10_000_000, stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], opener.as_array()).to_vec());
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::settle_v3_accounts(*me.as_array(), *vault.as_array(), *rcpt.as_array(), *outbox.as_array(), *SYSTEM.as_array(), *vault.as_array(), *vault.as_array())),
        vec![v::OP_SETTLE],
        &[],
    )
    .unwrap();

    let inbox_2 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &2u64.to_le_bytes()]);
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_2.as_array(), *SYSTEM.as_array())),
        v::encode_enqueue_v3(&[0; 32], 2_500_000, alice.as_array(), alice.as_array(), v::INBOX_KIND_DEPOSIT, 0, b""),
        &[],
    )
    .unwrap();
    let inbox_3 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &3u64.to_le_bytes()]);
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::enqueue_spl_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_3.as_array(), *SYSTEM.as_array(), *user_ata.as_array(), *mint.as_array(), *reserve.as_array(), TOKEN)),
        v::encode_enqueue_v3(mint.as_array(), 15_000, alice.as_array(), alice.as_array(), v::INBOX_KIND_DEPOSIT, 6, b""),
        &[],
    )
    .unwrap();

    // Before `last_settle_slot (100) + wind_slots (200) = 300`, reclaim is refused (check 16),
    // and no call is recovered from a vault that is not frozen (check 428).
    b.clock(300, 1_300);
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(alice), claim(0), &[]), Err(Some(428)));
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(opener), claim(1), &[]), Err(Some(428)));
    let reclaim_sol_accts = metas(&v::reclaim_unconsumed_sol_v3_accounts(*vault.as_array(), *inbox_2.as_array(), *alice.as_array()));
    assert_eq!(send_lean(&mut b, PROGRAM, &[], reclaim_sol_accts.clone(), vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]), Err(Some(16)));

    // At slot `301 > 300` the deadline has passed and the vault still lives: it may settle again, so its calls
    // stay with the trampoline, to the committed recipient too.
    b.clock(301, 1_301);
    let before = b.get(&alice).lamports;
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(alice), claim(0), &[]), Err(Some(428)));
    assert_eq!(b.get(&alice).lamports, before);
    assert!(!v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().frozen);
    // `OP_RECLAIM_UNCONSUMED_INBOX (6)` latches `frozen = 1`, refunds 2.5M SOL + rent, and closes `inbox_2`!
    let alice_pre = b.get(&alice).lamports;
    let inbox2_rent = b.get(&inbox_2).lamports;
    send_lean(&mut b, PROGRAM, &[], reclaim_sol_accts.clone(), vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]).unwrap();
    assert!(v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().frozen);
    assert_eq!(b.get(&alice).lamports - alice_pre, 2_500_000 + inbox2_rent);
    assert!(b.lean.get_account(&inbox_2).is_none());
    // Out of the frozen vault a call's lamports go to its committed recipient alone, once.
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(opener), claim(0), &[]), Err(Some(426)));
    let before = b.get(&alice).lamports;
    send_lean(&mut b, PROGRAM, &[], to(alice), claim(0), &[]).unwrap();
    assert_eq!(b.get(&alice).lamports - before, call.amount);
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(alice), claim(0), &[]), Err(Some(412)));
    let rent = b.get(&outbox).lamports;
    let before = b.get(&opener).lamports;
    assert_eq!(send_lean(&mut b, PROGRAM, &[], to(alice), claim(1), &[]), Err(Some(426)));
    send_lean(&mut b, PROGRAM, &[], to(opener), claim(1), &[]).unwrap();
    assert_eq!(b.get(&opener).lamports - before, call.amount + rent);
    assert!(b.lean.get_account(&outbox).is_none());
    assert_eq!(v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().last_inbox_progress_slot, 100);
    // Reclaiming already-closed `inbox_2` or consumed `inbox_0` is refused!
    assert!(send_lean(&mut b, PROGRAM, &[], reclaim_sol_accts, vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]).is_err());
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::reclaim_unconsumed_sol_v3_accounts(*vault.as_array(), *inbox_0.as_array(), *alice.as_array())),
            vec![v::OP_RECLAIM_UNCONSUMED_INBOX],
            &[],
        ),
        Err(Some(605))
    );

    // Reclaim unconsumed SPL `inbox_3` (`15_000` tokens refunded to `alice_ata`).
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::reclaim_unconsumed_spl_v3_accounts(
            *vault.as_array(),
            *inbox_3.as_array(),
            *alice.as_array(),
            *reserve.as_array(),
            *mint.as_array(),
            *alice_ata.as_array(),
            TOKEN,
        )),
        vec![v::OP_RECLAIM_UNCONSUMED_INBOX],
        &[],
    )
    .unwrap();
    assert_eq!(word(&b.get(&alice_ata).data, 64), 15_000);
    assert!(b.lean.get_account(&inbox_3).is_none());

    // Once frozen, `OP_ENQUEUE (2)` is refused (check 13).
    let inbox_4 = at(&[v::INBOX_V3_SEED, vault.as_ref(), &4u64.to_le_bytes()]);
    assert_eq!(
        send_lean(
            &mut b,
            PROGRAM,
            &[],
            metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox_4.as_array(), *SYSTEM.as_array())),
            v::encode_enqueue_v3(&[0; 32], 1_000, alice.as_array(), alice.as_array(), v::INBOX_KIND_DEPOSIT, 0, b""),
            &[],
        ),
        Err(Some(13))
    );

    // `OP_ESCAPE_FROZEN (7)` for SOL (`6_000_000` lamports) and SPL (`40_000` tokens), creating `[b"SSQESCAP", vault, item_id]` FIRST!
    let esc_rcpt_sol = Address::new_from_array([0x86; 32]);
    let item_sol = [0xA1u8; 32];
    let null_sol = at(&[v::ESCAPE_SEED, vault.as_ref(), &item_sol]);
    let esc_sol_stmt = v::EscapeStatementV3 {
        instance_id: *vault.as_array(),
        frozen_state_root: root_1,
        escape_item_id: item_sol,
        mint: [0; 32],
        recipient: *alice.as_array(),
        decimals: 0,
        amount: 6_000_000,
    };
    let esc_sol_receipt = esc_sol_stmt.to_verified_receipt(&ESCAPE_CIRCUIT_KEY_ID, &[1; 32], &[2; 32], me.as_array()).to_vec();
    let esc_sol_accts = metas(&v::escape_frozen_sol_v3_accounts(*me.as_array(), *vault.as_array(), *esc_rcpt_sol.as_array(), *null_sol.as_array(), *alice.as_array(), *SYSTEM.as_array()));
    // The receipt is the escape program's. The same bytes under the vault program's own name (check 706),
    // or under the settlement's program, which `escape_vk_hash` does not name (check 711), open nothing.
    b.put(esc_rcpt_sol, PROGRAM, 10_000_000, esc_sol_receipt.clone());
    assert_eq!(send_lean(&mut b, PROGRAM, &[], esc_sol_accts.clone(), vec![v::OP_ESCAPE_FROZEN], &[]), Err(Some(706)));
    b.put(esc_rcpt_sol, DECIDER_PROGRAM, 10_000_000, esc_sol_receipt.clone());
    assert_eq!(send_lean(&mut b, PROGRAM, &[], esc_sol_accts.clone(), vec![v::OP_ESCAPE_FROZEN], &[]), Err(Some(711)));
    b.put(esc_rcpt_sol, ESCAPE_PROGRAM, 10_000_000, esc_sol_receipt);
    let alice_pre_esc = b.get(&alice).lamports;
    send_lean(&mut b, PROGRAM, &[], esc_sol_accts.clone(), vec![v::OP_ESCAPE_FROZEN], &[]).unwrap();
    assert_eq!(b.get(&alice).lamports - alice_pre_esc, 6_000_000);
    assert_eq!(&b.get(&null_sol).data[..8], v::ESCAPE_SEED);
    // Double-escape with the same `escape_item_id` is refused (`createF` check 22: nullifier already owned)!
    assert!(send_lean(&mut b, PROGRAM, &[], esc_sol_accts, vec![v::OP_ESCAPE_FROZEN], &[]).is_err());

    let esc_rcpt_spl = Address::new_from_array([0x87; 32]);
    let item_spl = [0xA2u8; 32];
    let null_spl = at(&[v::ESCAPE_SEED, vault.as_ref(), &item_spl]);
    let esc_spl_stmt = v::EscapeStatementV3 {
        instance_id: *vault.as_array(),
        frozen_state_root: root_1,
        escape_item_id: item_spl,
        mint: *mint.as_array(),
        recipient: *alice.as_array(),
        decimals: 6,
        amount: 40_000,
    };
    b.put(esc_rcpt_spl, ESCAPE_PROGRAM, 10_000_000, esc_spl_stmt.to_verified_receipt(&ESCAPE_CIRCUIT_KEY_ID, &[1; 32], &[2; 32], me.as_array()).to_vec());
    send_lean(
        &mut b,
        PROGRAM,
        &[],
        metas(&v::escape_frozen_spl_v3_accounts(
            *me.as_array(),
            *vault.as_array(),
            *esc_rcpt_spl.as_array(),
            *null_spl.as_array(),
            *alice_ata.as_array(),
            *SYSTEM.as_array(),
            *reserve.as_array(),
            *mint.as_array(),
            TOKEN,
        )),
        vec![v::OP_ESCAPE_FROZEN],
        &[],
    )
    .unwrap();
    assert_eq!((word(&b.get(&alice_ata).data, 64), word(&b.get(&reserve).data, 64)), (55_000, 0));
    assert_eq!(v::VaultV3::from_bytes(&b.get(&vault).data).unwrap().sol_reserve, 0);
}

const COMMITTEE: [u8; 32] = [0x44; 32];

/// A vault with a fee for forced entries, and who uses it. Nobody here pays for a transaction, so that what an account has more or less
/// afterwards is what the program moved.
struct Queue {
    b: Both,
    vault: Address,
    fee: u64,
    /// Enqueues, and pays for records.
    alice: Keypair,
    /// Settles.
    crank: Keypair,
    /// Has back what an entry's accounts cost.
    refund: Address,
}

impl Queue {
    /// Opened at slot `slot`: a lag of 50 slots, a force window of 100, and wound out after 200,
    /// opting into native forced public calls (`allow_forced_public_tx = true`) so fee and window tests cover every kind.
    fn new(slot: u64, fee: u64, seal_window_log2: u8) -> Self {
        let mut b = both();
        b.clock(slot, 1_000);
        let (vault, _, _) = try_init(&mut b, [0x5F; 32], COMMITTEE, [1; 32], [50 | v::VAULT_FLAG_ALLOW_FORCED_PUBLIC_TX, 100, 200], fee, seal_window_log2).unwrap();
        let [alice, crank] = [[0xA1; 32], [0xA2; 32]].map(Keypair::new_from_array);
        let refund = Keypair::new_from_array([0xA3; 32]).pubkey();
        for k in [alice.pubkey(), crank.pubkey(), refund] {
            b.put(k, SYSTEM, 5_000_000_000, vec![]);
        }
        let q = Queue { b, vault, fee, alice, crank, refund };
        q.whole();
        q
    }

    fn v(&self) -> v::VaultV3 {
        v::VaultV3::from_bytes(&self.b.get(&self.vault).data).unwrap()
    }
    fn lamports(&self, k: &Address) -> u64 {
        self.b.get(k).lamports
    }
    fn rent(&self, len: usize) -> u64 {
        self.b.lean.minimum_balance_for_rent_exemption(len)
    }
    fn entry(&self, seq: u64) -> Address {
        at(&[v::INBOX_V3_SEED, self.vault.as_ref(), &seq.to_le_bytes()])
    }
    fn record(&self, seq: u64) -> (v::InboxRecordV3, Vec<u8>) {
        let a = self.b.get(&self.entry(seq));
        let (r, payload) = v::InboxRecordV3::from_account_bytes(&a.data).unwrap();
        (r, payload.to_vec())
    }

    /// The vault has its rent and its reserve, and no fee.
    fn whole(&self) {
        let v = self.v();
        assert_eq!(v.forced_fee, self.fee);
        assert_eq!(self.lamports(&self.vault), self.rent(v::VAULT_V3_LEN) + v.sol_reserve);
    }

    /// `alice` enqueues `amount` lamports.
    fn enqueue(&mut self, kind: u32, amount: u64, payload: &[u8]) -> Result<u64, Option<u64>> {
        let alice = self.alice.insecure_clone();
        let entry = self.entry(self.v().inbox_seq);
        let accounts = v::enqueue_sol_v3_accounts(*alice.pubkey().as_array(), *self.vault.as_array(), *entry.as_array(), *SYSTEM.as_array());
        let recipient = if kind == v::INBOX_KIND_FORCED_PUBLIC_TX { *alice.pubkey().as_array() } else { [0xBB; 32] };
        let data = v::encode_enqueue_v3(&[0; 32], amount, self.refund.as_array(), &recipient, kind, 0, payload);
        send_lean(&mut self.b, PROGRAM, &[], metas(&accounts), data, &[&alice])
    }

    /// `crank` settles a batch that takes the entries before `to`, behind the instructions `before`.
    fn settle(&mut self, to: u64, before: &[Instruction]) -> Result<u64, Option<u64>> {
        let ix = self.settle_ix(to);
        let crank = self.crank.insecure_clone();
        send_lean(&mut self.b, PROGRAM, before, ix.accounts, ix.data, &[&crank])
    }
    fn settle_ix(&mut self, to: u64) -> Instruction {
        let s = self.v();
        let mut post_root = s.state_root;
        post_root[0] += 1;
        let waiting = |seq: u64| if seq < s.inbox_seq { self.entry(seq) } else { self.vault };
        let stmt = v::SettleStatementV3 {
            instance_id: *self.vault.as_array(),
            pre_root: s.state_root,
            post_root,
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: [0; 32],
            exits_count: 0,
            exits_sol_total: 0,
            proved_committee_root: s.committee_root,
            consumed_inbox_chain: if to == s.consumed_seq { [0; 32] } else if to == s.inbox_seq { s.inbox_chain } else { self.record(to - 1).0.chain },
            consumed_to: to,
            l1_ref_slot: s.last_l1_ref_slot,
        };
        let receipt = Address::new_from_array([0x69; 32]);
        let boundary = if to > s.consumed_seq { waiting(to - 1) } else { self.vault };
        let outbox = at(&[v::OUTBOX_V3_SEED, self.vault.as_ref(), &s.batch_seq.to_le_bytes()]);
        let accounts = metas(&v::settle_v3_accounts(
            *self.crank.pubkey().as_array(),
            *self.vault.as_array(),
            *receipt.as_array(),
            *outbox.as_array(),
            *SYSTEM.as_array(),
            *boundary.as_array(),
            *waiting(to).as_array(),
        ));
        self.b.put(receipt, DECIDER_PROGRAM, 10_000_000, stmt.to_verified_receipt(&CIRCUIT_KEY_ID, &[1; 32], &[2; 32], &[0x6A; 32]).to_vec());
        Instruction { program_id: PROGRAM, accounts, data: vec![v::OP_SETTLE] }
    }

    /// Close the record of entry `seq`, which a settlement took. `taker` has its fee.
    fn close_ix(&self, seq: u64, taker: Address) -> Instruction {
        let accounts = v::close_consumed_inbox_v3_accounts(*self.vault.as_array(), *self.entry(seq).as_array(), *self.refund.as_array(), *taker.as_array());
        Instruction { program_id: PROGRAM, accounts: metas(&accounts), data: vec![v::OP_CLOSE_CONSUMED_INBOX] }
    }
    fn close(&mut self, seq: u64, taker: Address) -> Result<u64, Option<u64>> {
        let ix = self.close_ix(seq, taker);
        send_lean(&mut self.b, PROGRAM, &[], ix.accounts, ix.data, &[])
    }
    /// Give the lamports of entry `seq` back, which no settlement took.
    fn reclaim(&mut self, seq: u64) -> Result<u64, Option<u64>> {
        let accounts = v::reclaim_unconsumed_sol_v3_accounts(*self.vault.as_array(), *self.entry(seq).as_array(), *self.refund.as_array());
        send_lean(&mut self.b, PROGRAM, &[], metas(&accounts), vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[])
    }
}

fn legacy_public_msg(payer: &Address, tail: &[u8]) -> Vec<u8> {
    let mut msg = vec![1u8, 0, 0, 1];
    msg.extend_from_slice(payer.as_array());
    msg.extend_from_slice(tail);
    msg
}

#[test]
fn a_forced_entry_pays_a_fee_into_its_record_and_who_closes_that_has_it() {
    const F: u64 = 700_000;
    let mut b = both();
    let windows = [50, 100, 200];
    assert_eq!(try_init(&mut b, [0x5E; 32], COMMITTEE, [1; 32], windows, v::MAX_FORCED_FEE_V3 + 1, 0), Err(Some(114)));
    assert_eq!(try_init(&mut b, [0x5E; 32], COMMITTEE, [1; 32], windows, 0, v::MAX_SEAL_WINDOW_LOG2_V3 + 1), Err(Some(115)));
    let (limit, _, _) = try_init(&mut b, [0x5E; 32], COMMITTEE, [1; 32], windows, 1 << 32, 8).unwrap();
    let initialized = v::VaultV3::from_bytes(&b.get(&limit).data).unwrap();
    assert_eq!((initialized.forced_fee, initialized.seal_window_log2), (1 << 32, 8));

    let mut q = Queue::new(100, F, 0);
    let (alice, crank, refund) = (q.alice.pubkey(), q.crank.pubkey(), q.refund);
    let entries = [
        (v::INBOX_KIND_DEPOSIT, 5_000_000),
        (v::INBOX_KIND_FORCED_PUBLIC_TX, 1_000_000),
        (v::INBOX_KIND_FORCED_FLOW_ORDER, 0),
        (v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 2_000_000),
        (v::INBOX_KIND_DEPOSIT, 3_000_000),
        (v::INBOX_KIND_FORCED_PUBLIC_TX, 4_000_000),
    ];
    let body = legacy_public_msg(&alice, b"what it says");
    let rent = q.rent(v::INBOX_V3_HEADER_LEN + body.len());
    let mut reserve = 0;
    for (seq, (kind, amount)) in (0..).zip(entries) {
        let had = q.lamports(&alice);
        q.enqueue(kind, amount, &body).unwrap();
        let fee = if kind == v::INBOX_KIND_DEPOSIT { 0 } else { F };
        assert_eq!((q.lamports(&q.entry(seq)), had - q.lamports(&alice)), (rent + fee, amount + rent + fee), "entry {seq}");
        let (r, payload) = q.record(seq);
        assert_eq!((r.kind, r.amount, &payload[..]), (kind, amount, &body[..]));
        reserve += amount;
        assert_eq!(q.v().sol_reserve, reserve);
        q.whole();
    }

    // A settlement takes the first three. It pays nobody, and until it is there their records stay.
    assert_eq!(q.close(1, crank), Err(Some(505)));
    let had = q.lamports(&crank);
    q.settle(3, &[]).unwrap();
    assert_eq!(q.lamports(&crank), had);
    q.whole();
    // Whoever closes a forced entry's record has its fee, and who paid for the record has the rent.
    for not in [q.vault, q.entry(1)] {
        assert_eq!(q.close(1, not), Err(Some(503)));
    }
    let mut unwritten = q.close_ix(1, crank);
    unwritten.accounts[3].is_writable = false;
    assert_eq!(send_lean(&mut q.b, PROGRAM, &[], unwritten.accounts.clone(), unwritten.data.clone(), &[]), Err(Some(507)));
    unwritten.accounts.pop();
    assert_eq!(send_lean(&mut q.b, PROGRAM, &[], unwritten.accounts, unwritten.data, &[]), Err(Some(500)));
    let had = [crank, refund].map(|k| q.lamports(&k));
    q.close(1, crank).unwrap();
    assert_eq!([crank, refund].map(|k| q.lamports(&k)), [had[0] + F, had[1] + rent]);
    assert!(q.b.lean.get_account(&q.entry(1)).is_none());
    // They may be one account.
    q.close(2, refund).unwrap();
    assert_eq!([crank, refund].map(|k| q.lamports(&k)), [had[0] + F, had[1] + 2 * rent + F]);
    // A deposit's record has no fee to take.
    q.close(0, crank).unwrap();
    assert_eq!([crank, refund].map(|k| q.lamports(&k)), [had[0] + F, had[1] + 3 * rent + F]);

    // The settler closes its batch's records behind the settlement in one transaction: a record is a fee.
    let had = [crank, refund].map(|k| q.lamports(&k));
    let settle = q.settle_ix(6);
    let last = q.close_ix(5, crank);
    let who = q.crank.insecure_clone();
    let before = [settle, q.close_ix(3, crank), q.close_ix(4, crank)];
    let units = send_lean(&mut q.b, PROGRAM, &before, last.accounts, last.data, &[&who]).unwrap();
    println!("a settlement and three records closed: {units} units");
    assert_eq!([crank, refund].map(|k| q.lamports(&k)), [had[0] + 2 * F, had[1] + 3 * rent]);
    assert_eq!((q.v().consumed_seq, q.v().sol_reserve), (6, reserve));
    q.whole();
}

#[test]
fn a_frozen_vault_gives_the_fee_of_a_forced_entry_back() {
    const F: u64 = 700_000;
    let mut q = Queue::new(100, F, 0);
    let alice = q.alice.insecure_clone();
    let refund = q.refund;
    let pub_msg = legacy_public_msg(&alice.pubkey(), b"a message");
    q.enqueue(v::INBOX_KIND_DEPOSIT, 5_000_000, b"").unwrap();
    q.enqueue(v::INBOX_KIND_FORCED_PUBLIC_TX, 1_000_000, &pub_msg).unwrap();
    q.enqueue(v::INBOX_KIND_FORCED_FLOW_ORDER, 0, b"").unwrap();
    // A forced entry of tokens pays its fee in lamports.
    let [mint, theirs, back] = [[0x31; 32], [0x32; 32], [0x33; 32]].map(Address::new_from_array);
    let reserve = at(&[v::RESERVE_V3_SEED, q.vault.as_ref(), mint.as_ref()]);
    let token = Address::new_from_array(TOKEN);
    q.b.put(mint, token, 10_000_000, make_mint_bytes(&[0x99; 32], 1_000_000, 6));
    q.b.put(theirs, token, 10_000_000, make_token_bytes(&mint, &alice.pubkey(), 900));
    q.b.put(back, token, 10_000_000, make_token_bytes(&mint, &refund, 0));
    let eight = v::enqueue_spl_v3_accounts(
        *alice.pubkey().as_array(), *q.vault.as_array(), *q.entry(3).as_array(), *SYSTEM.as_array(),
        *theirs.as_array(), *mint.as_array(), *reserve.as_array(), TOKEN,
    );
    let held = q.lamports(&q.vault);
    let data = v::encode_enqueue_v3(mint.as_array(), 900, refund.as_array(), &[0xBB; 32], v::INBOX_KIND_FORCED_PUBLIC_TX, 6, b"tokens");
    send_lean(&mut q.b, PROGRAM, &[], metas(&eight), data, &[&alice]).unwrap();
    assert_eq!((q.lamports(&q.vault), word(&q.b.get(&reserve).data, 64)), (held, 900));

    assert_eq!(q.reclaim(1), Err(Some(16)));
    q.b.clock(301, 1_301);
    for (seq, amount, says, fee) in [(1, 1_000_000, pub_msg.len(), F), (0, 5_000_000, 0, 0), (2, 0, 0, F)] {
        let had = q.lamports(&refund);
        q.reclaim(seq).unwrap();
        assert_eq!(q.lamports(&refund) - had, amount + q.rent(v::INBOX_V3_HEADER_LEN + says) + fee, "entry {seq}");
        assert!(q.v().frozen && q.b.lean.get_account(&q.entry(seq)).is_none());
        q.whole();
    }
    let seven = v::reclaim_unconsumed_spl_v3_accounts(
        *q.vault.as_array(), *q.entry(3).as_array(), *refund.as_array(), *reserve.as_array(), *mint.as_array(), *back.as_array(), TOKEN,
    );
    let had = q.lamports(&refund);
    send_lean(&mut q.b, PROGRAM, &[], metas(&seven), vec![v::OP_RECLAIM_UNCONSUMED_INBOX], &[]).unwrap();
    assert_eq!((q.lamports(&refund) - had, word(&q.b.get(&back).data, 64)), (q.rent(v::INBOX_V3_HEADER_LEN + 6) + F, 900));
    assert_eq!(q.v().sol_reserve, 0);
    q.whole();
}

#[test]
fn a_sealed_entry_names_the_window_of_its_slot_and_the_vaults_epoch() {
    // Slot 6,410 is of window 100 of 64 slots, which ends with slot 6,463.
    let mut q = Queue::new(6_410, 1_000, 6);
    let names = |window: u64, epoch: u64| [&window.to_le_bytes()[..], &epoch.to_le_bytes(), b"sealed"].concat();
    let sealed = v::INBOX_KIND_FORCED_EPOCH_ENVELOPE;
    q.enqueue(sealed, 0, &names(100, 0)).unwrap();
    assert_eq!(q.record(0).1, names(100, 0));
    for window in [99, 101, 6_410, 0, u64::MAX] {
        assert_eq!(q.enqueue(sealed, 0, &names(window, 0)), Err(Some(233)), "window {window}");
    }
    assert_eq!(q.enqueue(sealed, 0, &names(100, 1)), Err(Some(234)));
    assert_eq!(q.enqueue(sealed, 0, &names(100, 0)[..15]), Err(Some(232)));
    assert_eq!(q.enqueue(sealed, 0, b""), Err(Some(232)));
    q.enqueue(sealed, 0, &names(100, 0)[..16]).unwrap();
    // No other kind is asked.
    let alice = q.alice.pubkey();
    for kind in [v::INBOX_KIND_DEPOSIT, v::INBOX_KIND_FORCED_PUBLIC_TX, v::INBOX_KIND_FORCED_FLOW_ORDER] {
        if kind == v::INBOX_KIND_FORCED_PUBLIC_TX {
            q.enqueue(kind, 0, &legacy_public_msg(&alice, &names(99, 1))).unwrap();
            q.enqueue(kind, 0, &legacy_public_msg(&alice, b"short")).unwrap();
        } else {
            q.enqueue(kind, 0, &names(99, 1)).unwrap();
            q.enqueue(kind, 0, b"short").unwrap();
        }
    }
    // It is the epoch that the vault is in.
    q.b.vault_put(v::V3_EPOCH, &7u64.to_le_bytes());
    assert_eq!(q.enqueue(sealed, 0, &names(100, 0)), Err(Some(234)));
    q.b.clock(6_463, 1_000);
    q.enqueue(sealed, 0, &names(100, 7)).unwrap();
    // One slot later the same instruction is too late.
    q.b.clock(6_464, 1_000);
    assert_eq!(q.enqueue(sealed, 0, &names(100, 7)), Err(Some(233)));
    q.enqueue(sealed, 0, &names(101, 7)).unwrap();
    q.whole();

    // A vault without a window asks nothing of a sealed entry.
    let mut q = Queue::new(6_410, 1_000, 0);
    for payload in [names(99, 1), b"short".to_vec(), vec![]] {
        q.enqueue(sealed, 0, &payload).unwrap();
    }
    q.whole();
}

/// The bytes of a transaction of Solana's old form with one signature, as `tipped_tx` of the node counts them.
fn transaction_bytes(payer: &Keypair, ixs: &[Instruction]) -> usize {
    let tx = Transaction::new_signed_with_payer(ixs, Some(&payer.pubkey()), &[payer], Default::default());
    1 + 64 * tx.signatures.len() + tx.message_data().len()
}

#[test]
fn a_sealed_payload_of_3584_bytes_goes_in_one_transaction() {
    let mut q = Queue::new(6_410, 1_000, 6);
    let mut payload = vec![0x5A; v::MAX_INBOX_V3_PAYLOAD];
    payload[..16].copy_from_slice(&[100u64.to_le_bytes(), 0u64.to_le_bytes()].concat());
    let units = q.enqueue(v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0, &payload).unwrap();
    assert_eq!(q.record(0).1, payload);

    // As a user sends it: one signature, a limit on units, and the entry.
    let who = q.alice.insecure_clone();
    let accounts = v::enqueue_sol_v3_accounts(*who.pubkey().as_array(), *q.vault.as_array(), *q.entry(1).as_array(), *SYSTEM.as_array());
    let mut data = v::encode_enqueue_v3(&[0; 32], 0, q.refund.as_array(), &[0xBB; 32], v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0, &payload);
    let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat() };
    let entry = Instruction { program_id: PROGRAM, accounts: metas(&accounts), data: data.clone() };
    let bytes = transaction_bytes(&who, &[limit, entry]);
    println!("an enqueue of 3,584 bytes: {bytes} bytes, {units} units");
    assert!(bytes <= 4_096, "{bytes} bytes");

    data.push(0);
    assert_eq!(send_lean(&mut q.b, PROGRAM, &[], metas(&accounts), data, &[&who]), Err(Some(201)));
}

#[test]
fn stake_v3_bond_unbond_withdraw_and_ed25519_double_seal_slash() {
    for tok_prog_bytes in [TOKEN, TOKEN_2022] {
        let mut b = both();
        b.clock(100, 1_000);
        let me = b.payer.pubkey();
        let tok_prog = Address::new_from_array(tok_prog_bytes);
        let (vault, _, _) = init_clean_vault(&mut b, [tok_prog_bytes[1]; 32], [0; 32], [1; 32], 50, 100, 300);

        let mint = Address::new_from_array([0x41; 32]);
        let op_ata = Address::new_from_array([0x42; 32]);
        let bounty_owner = Keypair::new_from_array([0x43; 32]).pubkey();
        let bounty_ata = Address::new_from_array([0x44; 32]);
        b.put(mint, tok_prog, 10_000_000, make_mint_bytes(&[0x99; 32], 1_000_000, 9));
        b.put(op_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &me, 100_000));
        b.put(bounty_ata, tok_prog, 10_000_000, make_token_bytes(&mint, &bounty_owner, 0));

        let pool = Address::find_program_address(&[v::STAKE_POOL_V3_SEED, vault.as_ref(), mint.as_ref()], &STAKE_PROGRAM).0;
        let bond_ata = Address::find_program_address(&[v::STAKE_BOND_V3_SEED, pool.as_ref()], &STAKE_PROGRAM).0;

        // Staker 1: bond -> unbond -> withdraw -> record closed.
        let voter1 = Keypair::new_from_array([0x51; 32]);
        let staker1 = Address::find_program_address(&[v::STAKER_V3_SEED, pool.as_ref(), voter1.pubkey().as_ref()], &STAKE_PROGRAM).0;
        let qax1 = [0xA1u8; 32];
        let tee1 = *b"dregg-snp-dom-01";
        let mut bond1_accts = metas(&v::stake_bond_v3_accounts(
            *me.as_array(),
            *vault.as_array(),
            *pool.as_array(),
            *staker1.as_array(),
            *op_ata.as_array(),
            *bond_ata.as_array(),
            *mint.as_array(),
            tok_prog_bytes,
            *SYSTEM.as_array(),
        ));
        let valid = v::encode_stake_bond_v3(10_000, 50, 1_000, voter1.pubkey().as_array(), &qax1, &tee1).to_vec();
        assert_eq!(send_lean(&mut b, STAKE_PROGRAM, &[], bond1_accts.clone(), valid.clone(), &[]), Err(Some(140)));
        let mut foreign = bond1_accts.clone();
        foreign[0] = by(voter1.pubkey());
        b.put(voter1.pubkey(), SYSTEM, 10_000_000, vec![]);
        assert_eq!(send_lean(&mut b, STAKE_PROGRAM, &[], foreign, valid, &[&voter1]), Err(Some(139)));
        assert!(b.lean.get_account(&pool).is_none());
        bond1_accts.push(AccountMeta::new_readonly(voter1.pubkey(), true));
        // Below `min_bond = 1_000` is refused (check 126).
        assert_eq!(
            send_lean(&mut b, STAKE_PROGRAM, &[], bond1_accts.clone(), v::encode_stake_bond_v3(500, 50, 1_000, voter1.pubkey().as_array(), &qax1, &tee1).to_vec(), &[&voter1]),
            Err(Some(126))
        );
        send_lean(&mut b, STAKE_PROGRAM, &[], bond1_accts, v::encode_stake_bond_v3(10_000, 50, 1_000, voter1.pubkey().as_array(), &qax1, &tee1).to_vec(), &[&voter1]).unwrap();

        let p_after_b1 = v::StakePoolV3::from_bytes(&b.get(&pool).data).unwrap();
        let expected_r1 = v::stake_roster_link_v3(&H, &[0; 32], voter1.pubkey().as_array(), &qax1, 10_000);
        assert_eq!((p_after_b1.total_active_stake, p_after_b1.committee_root), (10_000, expected_r1));

        // Partial unbond leaving `< min_bond` (`10_000 - 9_500 = 500 < 1_000`) refused (check 210); full unbond (`10_000`) succeeds!
        let unbond1_accts = metas(&v::stake_unbond_v3_accounts(*me.as_array(), *pool.as_array(), *staker1.as_array()));
        assert_eq!(
            send_lean(&mut b, STAKE_PROGRAM, &[], unbond1_accts.clone(), v::encode_stake_unbond_v3(9_500).to_vec(), &[]),
            Err(Some(210))
        );
        send_lean(&mut b, STAKE_PROGRAM, &[], unbond1_accts, v::encode_stake_unbond_v3(10_000).to_vec(), &[]).unwrap();

        // Early withdraw at `release_slot == 150` refused (check 310); succeeds at `151` and closes `staker1`!
        let withdraw1_accts = metas(&v::stake_withdraw_v3_accounts(
            *me.as_array(),
            *pool.as_array(),
            *staker1.as_array(),
            *bond_ata.as_array(),
            *op_ata.as_array(),
            *mint.as_array(),
            tok_prog_bytes,
        ));
        b.clock(150, 1_150);
        assert_eq!(send_lean(&mut b, STAKE_PROGRAM, &[], withdraw1_accts.clone(), vec![v::OP_WITHDRAW_STAKE], &[]), Err(Some(310)));
        b.clock(151, 1_151);
        send_lean(&mut b, STAKE_PROGRAM, &[], withdraw1_accts, vec![v::OP_WITHDRAW_STAKE], &[]).unwrap();
        assert!(b.lean.get_account(&staker1).is_none());
        assert_eq!(word(&b.get(&op_ata).data, 64), 100_000);

        // Staker 2: bond `20_000`, partial unbond `5_000` (`15_000` active + `5_000` unbonding), then slash on real Ed25519 `DoubleSeal`!
        let voter2 = Keypair::new_from_array([0x52; 32]);
        let staker2 = Address::find_program_address(&[v::STAKER_V3_SEED, pool.as_ref(), voter2.pubkey().as_ref()], &STAKE_PROGRAM).0;
        send_lean(
            &mut b,
            STAKE_PROGRAM,
            &[],
            { let mut accounts = metas(&v::stake_bond_v3_accounts(
                *me.as_array(),
                *vault.as_array(),
                *pool.as_array(),
                *staker2.as_array(),
                *op_ata.as_array(),
                *bond_ata.as_array(),
                *mint.as_array(),
                tok_prog_bytes,
                *SYSTEM.as_array(),
            ));
              accounts.push(AccountMeta::new_readonly(voter2.pubkey(), true));
              accounts },
            v::encode_stake_bond_v3(20_000, 0, 0, voter2.pubkey().as_array(), &qax1, &tee1).to_vec(),
            &[&voter2],
        )
        .unwrap();
        send_lean(
            &mut b,
            STAKE_PROGRAM,
            &[],
            metas(&v::stake_unbond_v3_accounts(*me.as_array(), *pool.as_array(), *staker2.as_array())),
            v::encode_stake_unbond_v3(5_000).to_vec(),
            &[],
        )
        .unwrap();

        let seal_a = v::anchor_seal_message(vault.as_array(), 7, &[0x11; 32], &[0x22; 32]);
        let seal_b = v::anchor_seal_message(vault.as_array(), 7, &[0x11; 32], &[0x33; 32]);
        let slash_accts = metas(&v::stake_slash_equivocation_v3_accounts(
            *pool.as_array(),
            *staker2.as_array(),
            *bond_ata.as_array(),
            *bounty_ata.as_array(),
            *mint.as_array(),
            tok_prog_bytes,
            *sealed::INSTRUCTIONS.as_array(),
        ));
        // Note: `send_lean` prepends ComputeBudget at instruction index `0`, so the `before` Ed25519 instruction is index `1`!
        // Honest identical seals MUST never slash (check 425)!
        let same_ed = ed25519_two_msgs(&voter2, &seal_a, &seal_a);
        assert_eq!(
            send_lean(&mut b, STAKE_PROGRAM, &[same_ed], slash_accts.clone(), v::encode_stake_slash_equivocation_v3(1).to_vec(), &[]),
            Err(Some(425))
        );
        // Conflicting `DoubleSeal` slashes all `20_000` (`18_000` burned, `2_000` paid to `bounty_ata`)!
        let conflict_ed = ed25519_two_msgs(&voter2, &seal_a, &seal_b);
        let supply_before = word(&b.get(&mint).data, 36);
        send_lean(&mut b, STAKE_PROGRAM, &[conflict_ed.clone()], slash_accts.clone(), v::encode_stake_slash_equivocation_v3(1).to_vec(), &[]).unwrap();

        let sr2 = v::StakerRecordV3::from_bytes(&b.get(&staker2).data).unwrap();
        assert!(sr2.convicted);
        assert_eq!((sr2.bonded_amount, sr2.unbonding_amount), (0, 0));
        assert_eq!(v::StakePoolV3::from_bytes(&b.get(&pool).data).unwrap().total_active_stake, 0);
        assert_eq!(word(&b.get(&bounty_ata).data, 64), 2_000);
        assert_eq!(word(&b.get(&bond_ata).data, 64), 0);
        assert_eq!(supply_before - word(&b.get(&mint).data, 36), 18_000);

        // Double-slash refused (check 406 `convicted != 0`).
        assert_eq!(
            send_lean(&mut b, STAKE_PROGRAM, &[conflict_ed], slash_accts, v::encode_stake_slash_equivocation_v3(1).to_vec(), &[]),
            Err(Some(406))
        );
    }
}
