// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-seat unified-log end-to-end rehearsal and Devnet cutover verification rig for
//! Lean-emitted `vault_node.so` (23 opcodes, dual `SSQLAST1`/`SSQBDEC1` verifier) +
//! stateless `trampoline.so` (`SSQTRAMP`):
//!
//! 1. **7-seat unequal-stake smooth-weighted `< 150 ms` `ANCHOR (41)` + `QAx` + `DoubleSeal` `SLASH (40)` + zero-bearer `/peer`**:
//!    - 7 independent seats with unequal raw `u64` stakes `[310, 210, 140, 120, 90, 70, 60]`;
//!    - External seat keys signing live HTTP `POST /peer` (`outside = true`, `auth_token = None`, rejecting missing/bearer/foreign/replayed auth);
//!    - Smooth-weighted leader proportionality, `< 150 ms` WAL-before-sign `SignsOnce` `ANCHOR (41)`, `QAx` certificate verification,
//!      and real LiteSVM `vault_node.so` `BOND (37)` -> `ANCHOR (41)` (`> 2/3` raw stake) -> self-proving `DoubleSeal` `SLASH (40)` conviction.
//! 2. **Direct L1 unified-log survival + 240-deposit refundable-rent queue flood regression (`3a9d0b061`)**:
//!    - Interleaves `DEPOSIT (33)`, `POST (80)`, single-tx `2.1 kB` zero-lamport `SEAL (84)`, and `ANCHOR (41)` on real `vault_node.so`,
//!      proving `SSQDEPST` (`V_DEPOSITS`/`V_CHAIN`) stays strictly aligned with `SolanaSquaredBook` while `SSQULOG1` (`V_LOG_SEQ`/`V_INPUTS_CHAIN`)
//!      stays immune to crossing-queue deposit floods;
//!    - Floods 240 refundable-rent `1,000`-lamport deposits onto a live HTTP sequencer with proof-room cap, asserting `<= 10` draft runs and
//!      uninterrupted `< 500 ms` `GET /status` and `GET /manifest`.
//! 3. **Confidential `FlowCurveOrder` batch summation + `SingleUseTicketEnvelope` `S2` + dual-verifier `TAKE_DECIDER (100)` / `SETTLE (34)` + `trampoline.so`**:
//!    - 7-seat `FlowKeyDeal` + 5-NTT `Pool5Spend` escrow witnesses + `4,096 B` `FlowBatchShare` partial decrypts -> `AggregateExcessDemand`
//!      with `0` individual orders decrypted;
//!    - `SingleUseTicketEnvelope` `S2` leave-out secrecy (`N = 27` `2,062 B` compact header and `N = 7`) + ticketless `L1_FORCED_SLAB_ID` `SEAL (84)`;
//!    - Real LiteSVM dual-verifier settlement (`[100, 1]` `SSQBDEC1` for pure crossing AND 4-account non-racy `SSQULOG1` prefix + `[100]` `SSQLAST1`),
//!      `CLAIM (35)`, stateless `trampoline.so` (`TRAMPOLINE_OP 81`, `SSQTRAMP` -> `CLAIM 35` -> System CPI + reentrancy refusal), and
//!      `DEPOSIT_CLOSE (66)` rent refunds for both `SSQDEPST` and `SSQULOG1`.
#![cfg(feature = "litesvm-backend")]

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::DrgPool5Note;
use dsig_agg::qax::{self, Kinds, Params};
use dsig_solana_wire::bridge_vault::{
    self as v, ANCHOR, BATCH_SEED, CALLER_SEED, CHECK_FLOWS, CHECK_SETTLE, CLAIM, CLAIM_DATA,
    DEPOSIT, DEPOSIT_CLOSE, DEPOSIT_SEED, EXIT_DEPTH, Header, KIND_CALL, KIND_VALUE, MAX_WIND_SLOTS,
    OPEN, POST, RootPublicFrame, SEAL, SETTLE, STAKER_BOND, STAKER_SLASH, TRAMPOLINE_OP,
    TRAMPOLINE_SEED, ULOG_SEED, V_CHAIN, V_CONSUMED_LOG_SEQ, V_DEPOSITS, V_INBOX, V_INPUTS_CHAIN,
    V_LOG_SEQ, V_RESOLVED, V_ROSTER_OR_QAX_ROOT, V_SEQ, V_STAKED, V_TRAMPOLINE_PROGRAM,
    VAULT_SEED, VAULT_NODE_OPCODES, anchor_log_link, call_digest, deposit_link, exit_leaf,
    exit_node, exit_root_of_path, seal_log_link, told_exits_chain, told_inputs_chain,
    ulog_evidence,
};
use dsig_solana_wire::claim_run::{TOKEN, dg};
use dsig_solana_wire::crossing::{MINT_LEN, TOKEN_LEN};
use dsig_solana_wire::finality::{AnchorSeal, quorum};
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::ledger_run::{CALL, Crossing, VALUE, ZERO, bytes as word_bytes, carried};
use dsig_solana_wire::samasika::{EPOCH_SLOTS, STAKER_SEED, Tip};
use dsig_solana_wire::sealed::MAX_DIRECT_SEAL_ENVELOPE;
use dsig_solana_wire::semvm::last_proof::{
    self, CHECK_WORDS, CHECKED, S_DIGEST, S_NAME, S_OPENER, S_PROOF, S_STATEMENT, S_WORK, TAKE,
    TAKE_DECIDER_MODE, decider_key,
};
use dsig_solana_wire::semvm::machine::{STATEMENT_WORDS, bytes as statement_bytes};
use dsig_solana_wire::semvm::settle::{self as wire_settle, DEPOSIT as FLOW_DEPOSIT, EXIT as FLOW_EXIT};
use ed25519_dalek::{Signer as _, SigningKey};
use litesvm::LiteSVM;
use panzk_zkvm::solana_squared::devnet::add_ed25519;
use panzk_zkvm::solana_squared::flow_curve::{
    FLOW_BATCH_SHARE_PAYLOAD_BYTES, FLOW_TICKS, FlowError, FlowKeyDeal, FlowOrderSpec, FlowSide,
    encrypt_flow_limit_order, flow_escrow_app_tag, reconstruct_excess_demand, try_sum_flow_batch,
    verify_flow_order_ntt_relation,
};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, flow_terms};
use panzk_zkvm::solana_squared::slot_encrypt::{
    GGM_COMPACT_WRAP_BYTES, GGM_SHARED_C1_BYTES, GgmEnvelopeError, GgmTicketMaster,
    L1_FORCED_SLAB_ID, Setup, SingleUseTicketEnvelope, TicketSlabTree, open_single_use_ticket,
    seal_for_l1_forced_seq, seal_single_use_ticket, verify_all_ticket_columns,
};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};
use solana_account::Account as SvmAccount;
use solana_address::Address as Pubkey;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::anchor::{
    AnchorError, AnchorRoster, AnchorSeat, AnchorVote, DoubleSealEvidence, QAX_ANCHOR_KIND,
    QAX_DEFAULT_GRIND_BOUND, SmoothWeightedSchedule, WitnessSeal, sign_anchor_ed25519_once,
    sign_anchor_qax_once,
};
use solana_squared_node::book::draft_runs_begun;
use solana_squared_node::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::l1::{L1Adapter as _, LiteSvmRpcServer};
use solana_squared_node::net::spawn_daemon_with_shutdown;
use solana_squared_node::peers;
use solana_squared_node::wal::{ReplayState, Wal};
use solana_squared_node::wire::{PeerId, WireMsg};
use solana_transaction::Transaction;

const VAULT_PROG: Pubkey = Pubkey::new_from_array([0xA1; 32]);
const TRAMPOLINE_PROG: Pubkey = Pubkey::new_from_array([0xA2; 32]);
const DECIDER_PROG: Pubkey = Pubkey::new_from_array([0xA3; 32]);
const LAST_PROOF_PROG: Pubkey = Pubkey::new_from_array([0xA4; 32]);
const SYSTEM_PROG: Pubkey = Pubkey::new_from_array([0u8; 32]);
const TOKEN_PROG: Pubkey = Pubkey::new_from_array(TOKEN);
const COMPUTE_BUDGET: Pubkey = Pubkey::new_from_array([
    0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
    0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00,
]);
const ED25519_PROG: Pubkey = Pubkey::new_from_array([
    0x03, 0x7d, 0x46, 0xd6, 0x7c, 0x93, 0xfb, 0xbe, 0x12, 0xf9, 0x42, 0x8f, 0x83, 0x8d, 0x40, 0xff,
    0x05, 0x70, 0x74, 0x49, 0x27, 0xf4, 0x8a, 0x64, 0xfc, 0xca, 0x70, 0x44, 0x80, 0x00, 0x00, 0x00,
]);
const SYSVAR_INSTRUCTIONS: Pubkey = Pubkey::new_from_array([
    0x06, 0xa7, 0xd5, 0x17, 0x18, 0x7b, 0xd1, 0x66, 0x35, 0xda, 0xd4, 0x04, 0x55, 0xfd, 0xc2, 0xc0,
    0xc1, 0x24, 0xc6, 0x8f, 0x21, 0x56, 0x75, 0xa5, 0xdb, 0xba, 0xcb, 0x5f, 0x08, 0x00, 0x00, 0x00,
]);
const MINT_PK: Pubkey = Pubkey::new_from_array([0x31; 32]);
const BONDS_PK: Pubkey = Pubkey::new_from_array([0x35; 32]);
const BOUNTY_PK: Pubkey = Pubkey::new_from_array([0x36; 32]);

const SEAT_STAKES: [u64; 7] = [310, 210, 140, 120, 90, 70, 60];

fn artifact_path(env_key: &str, rel: &str) -> PathBuf {
    std::env::var_os(env_key)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join(rel))
}

fn load_vault_node_so() -> Vec<u8> {
    let p = artifact_path(
        "LEAN_NODE_VAULT_SO",
        "../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so",
    );
    std::fs::read(&p).unwrap_or_else(|e| panic!("missing {}: {e} (emit solift/vault-node)", p.display()))
}

fn load_trampoline_so() -> Vec<u8> {
    let p = artifact_path(
        "LEAN_TRAMPOLINE_SO",
        "../../../dsig-v2/crates/crossing-counter-sbf/artifacts/trampoline.so",
    );
    std::fs::read(&p).unwrap_or_else(|e| panic!("missing {}: {e} (emit solift/vault-trampoline)", p.display()))
}

fn by(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, true)
}
fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn ro_signer(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, true)
}

fn pda(prog: &Pubkey, seeds: &[&[u8]]) -> Pubkey {
    Pubkey::find_program_address(seeds, prog).0
}

fn token_account_data(owner: &Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; TOKEN_LEN];
    d[..32].copy_from_slice(MINT_PK.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1; // Initialized
    d
}

fn u64_at(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(data[at..at + 8].try_into().expect("8 bytes"))
}

fn bytes32_at(data: &[u8], at: usize) -> [u8; 32] {
    data[at..at + 32].try_into().expect("32 bytes")
}

/// Build an Ed25519 signature verification precompile instruction (all offsets inside the same ix `0xffff`).
fn ed25519_ix(entries: &[([u8; 32], [u8; 64], Vec<u8>)]) -> Instruction {
    let n = entries.len();
    assert!(n <= 255);
    let mut data = vec![n as u8, 0];
    let mut body_offset = 2 + 14 * n;
    let mut body = Vec::new();
    for (pk, sig, msg) in entries {
        let sig_off = body_offset as u16;
        let pk_off = (body_offset + 64) as u16;
        let msg_off = (body_offset + 96) as u16;
        let msg_len = msg.len() as u16;
        data.extend_from_slice(&sig_off.to_le_bytes());
        data.extend_from_slice(&0xffffu16.to_le_bytes());
        data.extend_from_slice(&pk_off.to_le_bytes());
        data.extend_from_slice(&0xffffu16.to_le_bytes());
        data.extend_from_slice(&msg_off.to_le_bytes());
        data.extend_from_slice(&msg_len.to_le_bytes());
        data.extend_from_slice(&0xffffu16.to_le_bytes());
        body.extend_from_slice(sig);
        body.extend_from_slice(pk);
        body.extend_from_slice(msg);
        body_offset += 96 + msg.len();
    }
    data.extend_from_slice(&body);
    Instruction {
        program_id: ED25519_PROG,
        accounts: vec![],
        data,
    }
}

/// Build the 370-byte `OPEN (32)` instruction data for `vault_node.so`.
#[allow(clippy::too_many_arguments)]
fn open_data(
    namespace: &[u8; 32],
    initial_state: &[u8; 50],
    trampoline: &[u8; 32],
    initial_roster_or_qax: &[u8; 32],
    lease: u64,
    unbond: u64,
    min_bond: u64,
    wind: u64,
    execution: &[u8; 32],
    window: u64,
    genesis: u64,
    slot_len: u64,
    gap: u64,
) -> Vec<u8> {
    let mut body = [0u8; 116];
    body[8..40].copy_from_slice(trampoline);
    body[40..72].copy_from_slice(initial_roster_or_qax);
    let mut d = Vec::with_capacity(370);
    d.push(OPEN);
    d.extend_from_slice(namespace);
    d.extend_from_slice(MINT_PK.as_ref());
    d.extend_from_slice(initial_state);
    d.extend_from_slice(&body);
    d.extend_from_slice(&lease.to_le_bytes());
    d.extend_from_slice(&unbond.to_le_bytes());
    d.extend_from_slice(&min_bond.to_le_bytes());
    d.extend_from_slice(&wind.to_le_bytes());
    d.extend_from_slice(execution);
    d.extend_from_slice(&window.to_le_bytes());
    d.extend_from_slice(&[0u8; 43]); // queue (keys/holders = 0)
    d.extend_from_slice(&genesis.to_le_bytes());
    d.extend_from_slice(&slot_len.to_le_bytes());
    d.extend_from_slice(&gap.to_le_bytes());
    assert_eq!(d.len(), 370);
    d
}

/// Build the 8-level exit Merkle tree and `CLAIM_DATA` payload for `exits[idx]`.
fn exit_root_and_claim(vault: &Pubkey, seq: u64, exits: &[Crossing], idx: usize) -> ([u8; 32], Vec<u8>) {
    assert!(exits.len() <= 256 && idx < exits.len());
    let mut level = vec![[0u8; 32]; 256];
    for (i, x) in exits.iter().enumerate() {
        level[i] = exit_leaf(&H, vault.as_array(), seq, i as u32, x);
    }
    let mut path = [[0u8; 32]; EXIT_DEPTH];
    let mut cur = idx;
    for slot in &mut path {
        *slot = level[cur ^ 1];
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            next.push(exit_node(&H, &pair[0], &pair[1]));
        }
        level = next;
        cur >>= 1;
    }
    let root = level[0];
    let x = &exits[idx];
    assert_eq!(
        exit_root_of_path(&H, exit_leaf(&H, vault.as_array(), seq, idx as u32, x), idx as u32, &path),
        root
    );
    let mut claim = Vec::with_capacity(CLAIM_DATA);
    claim.extend_from_slice(&seq.to_le_bytes());
    claim.extend_from_slice(&(idx as u32).to_le_bytes());
    claim.extend_from_slice(&x.n.to_le_bytes());
    claim.extend_from_slice(&x.kind.to_le_bytes());
    claim.extend_from_slice(&word_bytes(&x.data));
    for sib in &path {
        claim.extend_from_slice(sib);
    }
    assert_eq!(claim.len(), CLAIM_DATA);
    (root, claim)
}

/// Minimal LiteSVM harness running Lean-emitted `vault_node.so` + stateless `trampoline.so`.
#[allow(dead_code)]
struct LeanVaultSvm {
    svm: LiteSVM,
    payer: Keypair,
    vault: Pubkey,
    namespace: [u8; 32],
    instance_words: [u64; 4],
    decider_vk: [u8; 32],
    last_proof_vk: [u8; 32],
    v_execution: [u8; 32],
    initial_roster_root: [u8; 32],
}

impl LeanVaultSvm {
    fn new(namespace: [u8; 32], initial_roster_root: [u8; 32], initial_state_root: [u64; 4]) -> Self {
        let mut svm = LiteSVM::new();
        add_ed25519(&mut svm);
        svm.add_program(VAULT_PROG, &load_vault_node_so()).unwrap();
        svm.add_program(TRAMPOLINE_PROG, &load_trampoline_so()).unwrap();

        let payer = Keypair::new_from_array([0x11; 32]);
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        let vault = pda(&VAULT_PROG, &[VAULT_SEED, payer.pubkey().as_ref(), &namespace]);

        let mut mint = vec![0u8; MINT_LEN];
        mint[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        mint[45] = 1;
        svm.set_account(MINT_PK, SvmAccount { lamports: 10_000_000, data: mint, owner: TOKEN_PROG, executable: false, rent_epoch: 0 }).unwrap();
        svm.set_account(BONDS_PK, SvmAccount { lamports: 10_000_000, data: token_account_data(&vault, 0), owner: TOKEN_PROG, executable: false, rent_epoch: 0 }).unwrap();
        svm.set_account(BOUNTY_PK, SvmAccount { lamports: 10_000_000, data: token_account_data(&payer.pubkey(), 0), owner: TOKEN_PROG, executable: false, rent_epoch: 0 }).unwrap();

        // Set initial slot = 50, vault genesis = 100 so pre-genesis bonds become active at epoch 0 (`slot >= 100`).
        let mut clock = svm.get_sysvar::<Clock>();
        clock.slot = 50;
        svm.set_sysvar(&clock);

        let instance_words = dg(vault.as_array());
        let decider_key_id = [0xCD; 32];
        let decider_vk = decider_key(&H, DECIDER_PROG.as_array(), &decider_key_id, vault.as_array());

        let lp_circuit = [0xEF; 32];
        let mut lp_fixed_stmt = [0u64; STATEMENT_WORDS];
        lp_fixed_stmt[0..4].copy_from_slice(&[101, 102, 103, 104]);
        lp_fixed_stmt[10] = 105;
        let last_proof_vk = last_proof::key(&H, LAST_PROOF_PROG.as_array(), &lp_circuit, &lp_fixed_stmt);

        let keys_concat = [decider_vk.as_slice(), last_proof_vk.as_slice()].concat();
        let v_execution = wire_settle::name(&H, &instance_words, &keys_concat);

        let mut init_state = [0u8; 50];
        init_state[..32].copy_from_slice(&word_bytes(&initial_state_root));

        let mut env = Self {
            svm,
            payer,
            vault,
            namespace,
            instance_words,
            decider_vk,
            last_proof_vk,
            v_execution,
            initial_roster_root,
        };

        // Strict OPEN (32) teeth: `wind == 0` (check 508) and `execution == 0` (check 513) MUST be refused!
        let open_accts = vec![by(env.payer.pubkey()), rw(env.vault), ro(BONDS_PK), ro(SYSTEM_PROG)];
        let bad_wind = open_data(&namespace, &init_state, TRAMPOLINE_PROG.as_array(), &initial_roster_root, 100, 100, 50, 0, &v_execution, 100, 100, 1, 1);
        assert!(env.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: open_accts.clone(), data: bad_wind }], &[]).is_err(), "wind = 0 must be refused");
        let bad_exec = open_data(&namespace, &init_state, TRAMPOLINE_PROG.as_array(), &initial_roster_root, 100, 100, 50, 200, &[0u8; 32], 100, 100, 1, 1);
        assert!(env.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: open_accts.clone(), data: bad_exec }], &[]).is_err(), "execution = 0 must be refused");

        // Strict OPEN (32) with `wind != 0`, `execution != 0`, `trampoline` pinned, and initial `vRosterOrQax` pinned.
        let good_open = open_data(
            &namespace,
            &init_state,
            TRAMPOLINE_PROG.as_array(),
            &initial_roster_root,
            100,
            EPOCH_SLOTS / 4,
            50,
            MAX_WIND_SLOTS / 4,
            &v_execution,
            500,
            100,
            1,
            1,
        );
        env.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: open_accts, data: good_open }], &[]).unwrap();

        let vdata = env.vault_data();
        assert_eq!(bytes32_at(&vdata, V_TRAMPOLINE_PROGRAM), *TRAMPOLINE_PROG.as_array());
        assert_eq!(bytes32_at(&vdata, V_ROSTER_OR_QAX_ROOT), initial_roster_root);
        assert_eq!(u64_at(&vdata, V_LOG_SEQ), 0);
        assert_eq!(u64_at(&vdata, V_CONSUMED_LOG_SEQ), 0);
        assert_eq!(bytes32_at(&vdata, V_INPUTS_CHAIN), [0u8; 32]);
        env
    }

    fn warp_to(&mut self, slot: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot = slot;
        self.svm.set_sysvar(&clock);
    }

    fn vault_data(&self) -> Vec<u8> {
        self.svm.get_account(&self.vault).expect("vault exists").data
    }

    fn send_ixs(&mut self, ixs: &[Instruction], extra_signers: &[&Keypair]) -> Result<u64, String> {
        let budget = Instruction {
            program_id: COMPUTE_BUDGET,
            accounts: vec![],
            data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
        };
        let mut all = Vec::with_capacity(ixs.len() + 1);
        all.extend_from_slice(ixs);
        all.push(budget);
        let payer = self.payer.insecure_clone();
        let mut signers: Vec<&Keypair> = vec![&payer];
        signers.extend_from_slice(extra_signers);
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&all, Some(&payer.pubkey()), &signers, self.svm.latest_blockhash());
        self.svm
            .send_transaction(tx)
            .map(|m| m.compute_units_consumed)
            .map_err(|e| format!("{:?}\n{}", e.err, e.meta.logs.join("\n")))
    }

    fn bond_seat(&mut self, kp: &Keypair, stake: u64, vrf_key: [u8; 32]) -> Pubkey {
        let pk = kp.pubkey();
        self.svm.airdrop(&pk, 10_000_000_000).unwrap();
        let mut purse_bytes = pk.to_bytes();
        purse_bytes[31] ^= 0x77;
        let purse = Pubkey::new_from_array(purse_bytes);
        self.svm
            .set_account(
                purse,
                SvmAccount {
                    lamports: 10_000_000,
                    data: token_account_data(&pk, stake * 2),
                    owner: TOKEN_PROG,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
        let staker_pda = pda(&VAULT_PROG, &[STAKER_SEED, self.vault.as_ref(), pk.as_ref()]);
        let mut data = Vec::with_capacity(73);
        data.push(STAKER_BOND);
        data.extend_from_slice(&stake.to_le_bytes());
        data.extend_from_slice(&vrf_key);
        data.extend_from_slice(pk.as_ref());
        let accts = vec![
            by(pk),
            rw(self.vault),
            rw(staker_pda),
            rw(staker_pda),
            rw(staker_pda),
            rw(purse),
            rw(purse),
            rw(BONDS_PK),
            ro(TOKEN_PROG),
            ro(SYSTEM_PROG),
        ];
        self.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: accts, data }], &[kp]).unwrap();
        staker_pda
    }

    fn deposit(&mut self, amount: u64, to: &[u8; 32], back: &[u8; 32]) -> Pubkey {
        let idx = u64_at(&self.vault_data(), V_DEPOSITS);
        let rec = pda(&VAULT_PROG, &[DEPOSIT_SEED, self.vault.as_ref(), &idx.to_le_bytes()]);
        let mut to50 = [0u8; 50];
        to50[..32].copy_from_slice(to);
        let mut data = Vec::with_capacity(91);
        data.push(DEPOSIT);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(&to50);
        data.extend_from_slice(back);
        let accts = vec![by(self.payer.pubkey()), rw(self.vault), rw(rec), ro(SYSTEM_PROG)];
        self.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: accts, data }], &[]).unwrap();
        rec
    }

    fn post_call(&mut self, amount: u64, sender: &Keypair, payload: &[u8]) -> (Pubkey, Vec<u8>) {
        let idx = u64_at(&self.vault_data(), V_DEPOSITS);
        let rec = pda(&VAULT_PROG, &[DEPOSIT_SEED, self.vault.as_ref(), &idx.to_le_bytes()]);
        let mut msg = vec![1u8, 0, 0, 1];
        msg.extend_from_slice(sender.pubkey().as_ref());
        msg.extend_from_slice(payload);
        let mut data = Vec::with_capacity(41 + msg.len());
        data.push(POST);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(sender.pubkey().as_ref());
        data.extend_from_slice(&msg);
        let accts = vec![
            by(self.payer.pubkey()),
            rw(self.vault),
            rw(rec),
            ro(SYSTEM_PROG),
            ro_signer(sender.pubkey()),
        ];
        self.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: accts, data }], &[sender]).unwrap();
        (rec, msg)
    }

    fn seal_ulog(
        &mut self,
        amount: u64,
        sender: &Keypair,
        commitment: &[u8; 32],
        envelope: &[u8],
    ) -> Result<Pubkey, String> {
        let log_seq = u64_at(&self.vault_data(), V_LOG_SEQ);
        let rec = pda(&VAULT_PROG, &[ULOG_SEED, self.vault.as_ref(), &log_seq.to_le_bytes()]);
        let mut data = Vec::with_capacity(73 + envelope.len());
        data.push(SEAL);
        data.extend_from_slice(&amount.to_le_bytes());
        data.extend_from_slice(sender.pubkey().as_ref());
        data.extend_from_slice(commitment);
        data.extend_from_slice(envelope);
        let accts = vec![
            by(self.payer.pubkey()),
            rw(self.vault),
            rw(rec),
            ro(SYSTEM_PROG),
            ro_signer(sender.pubkey()),
        ];
        self.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: accts, data }], &[sender])?;
        Ok(rec)
    }

    fn anchor_ulog(
        &mut self,
        seal: &AnchorSeal,
        signers: &[([u8; 32], [u8; 64], Pubkey)],
    ) -> Result<Pubkey, String> {
        let mut ordered = signers.to_vec();
        ordered.sort_by_key(|(pk, _, _)| *pk);
        let msg = seal.to_bytes().to_vec();
        let sig_ix = ed25519_ix(
            &ordered
                .iter()
                .map(|(pk, sig, _)| (*pk, *sig, msg.clone()))
                .collect::<Vec<_>>(),
        );
        let rec = pda(&VAULT_PROG, &[ULOG_SEED, self.vault.as_ref(), &seal.log_seq.to_le_bytes()]);
        let mut accts = vec![
            by(self.payer.pubkey()),
            rw(self.vault),
            rw(rec),
            ro(SYSTEM_PROG),
            ro(SYSVAR_INSTRUCTIONS),
        ];
        accts.extend(ordered.iter().map(|(_, _, spda)| ro(*spda)));
        let data = [&[ANCHOR, 0][..], &seal.inputs_root, &seal.zoda_da_root].concat();
        self.send_ixs(&[sig_ix, Instruction { program_id: VAULT_PROG, accounts: accts, data }], &[])?;
        Ok(rec)
    }

    fn slash_double_seal(&mut self, guilty_pda: Pubkey, ev: &DoubleSealEvidence) -> Result<u64, String> {
        let sig_ix = ed25519_ix(&[
            (ev.voter_pk, ev.first_sig, ev.first_msg.to_vec()),
            (ev.voter_pk, ev.second_sig, ev.second_msg.to_vec()),
        ]);
        let accts = vec![
            rw(self.vault),
            rw(guilty_pda),
            rw(guilty_pda),
            rw(BONDS_PK),
            rw(MINT_PK),
            rw(BOUNTY_PK),
            ro(TOKEN_PROG),
            ro(SYSVAR_INSTRUCTIONS),
        ];
        self.send_ixs(
            &[sig_ix, Instruction { program_id: VAULT_PROG, accounts: accts, data: vec![STAKER_SLASH, 0] }],
            &[],
        )
    }

    fn deposit_close(&mut self, rec: Pubkey, refund_to: Pubkey) -> Result<u64, String> {
        let accts = vec![ro(self.vault), rw(rec), rw(refund_to)];
        self.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: accts, data: vec![DEPOSIT_CLOSE] }], &[])
    }
}

/// Helper for HTTP requests to a live in-process daemon (`ureq` 2.12).
fn http_req(
    method: &str,
    url: &str,
    headers: &[(&str, &str)],
    body: Option<&[u8]>,
) -> (u16, String) {
    let agent = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(5))
        .build();
    let res = match method {
        "GET" => {
            let mut r = agent.get(url);
            for (k, val) in headers {
                r = r.set(k, val);
            }
            r.call()
        }
        "POST" => {
            let mut r = agent.post(url);
            for (k, val) in headers {
                r = r.set(k, val);
            }
            r.send_bytes(body.unwrap_or(&[]))
        }
        other => panic!("unsupported method {other}"),
    };
    let resp = match res {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r,
        Err(e) => panic!("HTTP {method} {url} transport error: {e}"),
    };
    let status = resp.status();
    let text = resp.into_string().unwrap_or_default();
    (status, text)
}

#[test]
fn multi_seat_swrr_anchor_qax_double_seal_and_signed_peer_auth() {
    assert!(VAULT_NODE_OPCODES.is_sorted());

    // 1. Seven independent seats with unequal raw u64 stakes summing to 1,000 (`> 2/3` requires >= 667).
    let mut seat_kps: Vec<(Keypair, SigningKey, u64)> = SEAT_STAKES
        .iter()
        .enumerate()
        .map(|(i, &stake)| {
            let seed = [0x40 + i as u8; 32];
            (Keypair::new_from_array(seed), SigningKey::from_bytes(&seed), stake)
        })
        .collect();
    // Sort by pubkey so seat indices match ascending key order cleanly.
    seat_kps.sort_by_key(|(kp, _, _)| kp.pubkey().to_bytes());
    let stakes: Vec<u64> = seat_kps.iter().map(|(_, _, s)| *s).collect();
    assert_eq!(stakes.iter().sum::<u64>(), 1_000);
    assert!(!quorum(666, 1_000) && quorum(667, 1_000));

    // Smooth-weighted schedule proportionality & view-1 failover skipping stalled primary.
    let mut sched = SmoothWeightedSchedule::new(stakes.clone());
    let mut counts = vec![0u64; 7];
    for seq in 0..1_000u64 {
        let primary = sched.leader_at(seq, 0).unwrap();
        let failover = sched.leader_at(seq, 1).unwrap();
        assert_ne!(primary, failover, "view=1 failover must skip stalled primary at seq {seq}");
        counts[primary] += 1;
    }
    assert_eq!(counts, stakes, "SWRR must match exact raw u64 stake proportions over 1,000 micro-batches");

    // 2. Live HTTP `/peer` with `outside = true` and `auth_token = None` (zero shared bearer token!):
    //    every one of the 7 independent external seat keys authenticates via `peers::sign`, while
    //    missing auth, shared `Bearer` tokens, unknown keys, and replays are rejected with 401.
    let dir = tempfile::tempdir().unwrap();
    let rt = tokio::runtime::Runtime::new().unwrap();
    let cluster = generate_cluster_configs(&KeygenOptions {
        committee_size: 7,
        fault_bound: 2,
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        pool: false,
        ..KeygenOptions::new(dir.path().join("seven_seat_net"))
    })
    .unwrap();
    let manifest = cluster.manifest.clone();
    let committee_keys: Vec<SigningKey> = (0..7)
        .map(|i| load_ed25519_signing_key(cluster.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap())
        .collect();
    let vault_addr = manifest.vault_address().unwrap();
    let mut member_cfg = RoleConfig::load(&cluster.committee[0]).unwrap();
    member_cfg.bind_addr = "127.0.0.1:0".into();
    member_cfg.auth_token = None;
    member_cfg.outside = true;
    member_cfg.wal_dir = dir.path().join("member0_wal");

    let daemon = rt.block_on(spawn_daemon_with_shutdown(member_cfg, manifest.clone())).unwrap();
    let peer_url = format!("http://{}/peer", daemon.addr);
    let body = serde_json::to_vec(&json!({
        "from": PeerId::Committee(1),
        "msg": WireMsg::FetchHandoffs { from: 1 },
    }))
    .unwrap();

    assert_eq!(http_req("POST", &peer_url, &[("Content-Type", "application/json")], Some(&body)).0, 401, "missing auth refused");
    assert_eq!(
        http_req(
            "POST",
            &peer_url,
            &[("Content-Type", "application/json"), ("Authorization", "Bearer shared-secret-token")],
            Some(&body),
        )
        .0,
        401,
        "shared bearer token refused when auth_token = None"
    );
    let stranger = SigningKey::from_bytes(&[0xEE; 32]);
    let bad_sig = peers::sign(&stranger, &vault_addr, PeerId::Committee(1), PeerId::Committee(0), &body);
    assert_eq!(
        http_req("POST", &peer_url, &[("Content-Type", "application/json"), ("Authorization", &bad_sig)], Some(&body)).0,
        401,
        "foreign seat key refused"
    );

    // Every external seat key (seats 1..7) signs its own `/peer` request with zero shared bearer token.
    for seat_idx in 1..7usize {
        let from = PeerId::Committee(seat_idx as u32);
        let msg_body = serde_json::to_vec(&json!({
            "from": from,
            "msg": WireMsg::FetchHandoffs { from: 1 },
        }))
        .unwrap();
        let auth = peers::sign(&committee_keys[seat_idx], &vault_addr, from, PeerId::Committee(0), &msg_body);
        let (st, resp) = http_req(
            "POST",
            &peer_url,
            &[("Content-Type", "application/json"), ("Authorization", &auth)],
            Some(&msg_body),
        );
        assert_eq!(st, 200, "external seat {seat_idx} signed /peer must succeed: {resp}");
        // Replaying the exact signed Authorization header is rejected by `Heard`.
        let (replay_st, _) = http_req(
            "POST",
            &peer_url,
            &[("Content-Type", "application/json"), ("Authorization", &auth)],
            Some(&msg_body),
        );
        assert_eq!(replay_st, 401, "replayed /peer signature must be refused");
    }
    rt.block_on(daemon.shutdown());

    // 3. Real LiteSVM `vault_node.so`: 7-seat `BOND (37)` -> `< 150 ms` `ANCHOR (41)` (`> 2/3` raw stake) -> `DoubleSeal` `SLASH (40)`.
    let roster_ed = AnchorRoster::from_ed25519_stakes(
        seat_kps.iter().map(|(_, sk, stake)| (sk.verifying_key().to_bytes(), *stake)),
    );
    let mut env = LeanVaultSvm::new([0x01; 32], roster_ed.roster_or_qax_root(), [1, 2, 3, 4]);
    let staker_pdas: Vec<Pubkey> = seat_kps
        .iter()
        .enumerate()
        .map(|(i, (kp, _, stake))| env.bond_seat(kp, *stake, [0x90 + i as u8; 32]))
        .collect();
    assert_eq!(u64_at(&env.vault_data(), V_STAKED), 1_000);
    env.warp_to(100); // Epoch 0 live (`slot >= genesis`).

    let mut wals: Vec<(Wal, ReplayState)> = (0..7)
        .map(|i| {
            let (w, recs) = Wal::open(dir.path().join(format!("seat_{i}.wal"))).unwrap();
            (w, ReplayState::from_records(&recs))
        })
        .collect();

    let seal0 = AnchorSeal {
        vault: *env.vault.as_array(),
        log_seq: 0,
        inputs_root: [0xA1; 32],
        zoda_da_root: [0xB1; 32],
    };

    // Measure `< 150 ms` WAL-before-sign `SignsOnce` + `WitnessSeal::assemble_ed25519` + `verify`!
    let t0 = Instant::now();
    let mut votes0 = Vec::with_capacity(7);
    for i in 0..7 {
        let (wal, rep) = &mut wals[i];
        votes0.push(sign_anchor_ed25519_once(wal, rep, &seat_kps[i].1, i as u16, &seal0).unwrap());
    }
    let cert0 = WitnessSeal::assemble_ed25519(&seal0, &roster_ed, &votes0).unwrap();
    cert0.verify(&seal0, &roster_ed).unwrap();
    let anchor_ms = t0.elapsed();
    assert!(
        anchor_ms < Duration::from_millis(150),
        "7-seat WAL-before-sign ANCHOR assembly exceeded 150 ms: {anchor_ms:?}"
    );

    // Pick a sub-quorum subset summing <= 666 (`<= 2/3`) -> MUST fail BOTH off-chain AND on real `vault_node.so`!
    let mut by_stake_desc: Vec<usize> = (0..7).collect();
    by_stake_desc.sort_by(|&a, &b| stakes[b].cmp(&stakes[a]));
    let sub_idx = &by_stake_desc[..3]; // 310 + 210 + 140 = 660 <= 666
    let sub_votes: Vec<AnchorVote> = sub_idx.iter().map(|&i| votes0[i].clone()).collect();
    assert!(matches!(
        WitnessSeal::assemble_ed25519(&seal0, &roster_ed, &sub_votes),
        Err(AnchorError::InsufficientStake { signed_stake: 660, active_stake: 1000 })
    ));
    let sub_l1: Vec<([u8; 32], [u8; 64], Pubkey)> = sub_idx
        .iter()
        .map(|&i| {
            let AnchorVote::Ed25519 { voter_pk, sig, .. } = votes0[i] else { unreachable!() };
            (voter_pk, sig, staker_pdas[i])
        })
        .collect();
    assert!(env.anchor_ulog(&seal0, &sub_l1).is_err(), "660/1000 <= 2/3 must be refused on L1 ANCHOR (41)");

    // Quorum `> 2/3` (top 4 seats: 310 + 210 + 140 + 120 = 780 > 666) -> SUCCEEDS on real `vault_node.so`!
    let quorum_l1: Vec<([u8; 32], [u8; 64], Pubkey)> = by_stake_desc[..4]
        .iter()
        .map(|&i| {
            let AnchorVote::Ed25519 { voter_pk, sig, .. } = votes0[i] else { unreachable!() };
            (voter_pk, sig, staker_pdas[i])
        })
        .collect();
    env.anchor_ulog(&seal0, &quorum_l1).unwrap();
    let vdata = env.vault_data();
    assert_eq!(u64_at(&vdata, V_LOG_SEQ), 1);
    assert_eq!(
        bytes32_at(&vdata, V_INPUTS_CHAIN),
        anchor_log_link(&H, &[0u8; 32], 0, &seal0.inputs_root, &seal0.zoda_da_root)
    );
    assert_eq!(u64_at(&vdata, V_DEPOSITS), 0, "ANCHOR must never pollute crossing V_DEPOSITS");
    assert_eq!(bytes32_at(&vdata, V_CHAIN), [0u8; 32], "ANCHOR must never pollute crossing V_CHAIN");

    // 4. `SignsOnce` honesty & self-proving `DoubleSeal` `SLASH (40)` on real `vault_node.so`:
    let seal1_a = AnchorSeal { vault: *env.vault.as_array(), log_seq: 1, inputs_root: [0xA2; 32], zoda_da_root: [0xB2; 32] };
    let seal1_b = AnchorSeal { zoda_da_root: [0xFF; 32], ..seal1_a };
    let honest_seat = by_stake_desc[1]; // stake 210
    {
        let (wal, rep) = &mut wals[honest_seat];
        let v_a = sign_anchor_ed25519_once(wal, rep, &seat_kps[honest_seat].1, honest_seat as u16, &seal1_a).unwrap();
        let v_a2 = sign_anchor_ed25519_once(wal, rep, &seat_kps[honest_seat].1, honest_seat as u16, &seal1_a).unwrap();
        assert_eq!(v_a, v_a2, "identical seal replay is idempotent");
        let err = sign_anchor_ed25519_once(wal, rep, &seat_kps[honest_seat].1, honest_seat as u16, &seal1_b).unwrap_err();
        assert!(err.contains("SignsOnce"), "honest seat must refuse conflicting seal: {err}");
    }

    // Corrupt top seat (stake 310) bypasses WAL and signs both `seal1_a` and `seal1_b`!
    let corrupt = by_stake_desc[0];
    assert_eq!(stakes[corrupt], 310);
    let bad_sig_a = seat_kps[corrupt].1.sign(&seal1_a.to_bytes()).to_bytes();
    let bad_sig_b = seat_kps[corrupt].1.sign(&seal1_b.to_bytes()).to_bytes();
    let ev = DoubleSealEvidence::extract(
        seat_kps[corrupt].1.verifying_key().to_bytes(),
        (&seal1_a, &bad_sig_a),
        (&seal1_b, &bad_sig_b),
    )
    .expect("conflicting seals extract DoubleSealEvidence");

    let bounty_before = u64_at(&env.svm.get_account(&BOUNTY_PK).unwrap().data, 64);
    let supply_before = u64_at(&env.svm.get_account(&MINT_PK).unwrap().data, 36);
    env.slash_double_seal(staker_pdas[corrupt], &ev).unwrap();
    let bounty_after = u64_at(&env.svm.get_account(&BOUNTY_PK).unwrap().data, 64);
    let supply_after = u64_at(&env.svm.get_account(&MINT_PK).unwrap().data, 36);
    assert_eq!(bounty_after - bounty_before, 31, "10% finder bounty on 310 slashed stake");
    assert_eq!(supply_before - supply_after, 279, "90% burn on 310 slashed stake");
    assert_eq!(u64_at(&env.vault_data(), V_STAKED), 690);

    // Subsequent `ANCHOR (41)` at `vLogSeq = 1`: convicted seat carries 0 weight; remaining active stake is 690 (`> 2/3` requires >= 461).
    // Seats [210, 140, 120] = 470 (`2 * 690 = 1380 < 3 * 470 = 1410`) SUCCEEDS!
    let post_slash_signers: Vec<([u8; 32], [u8; 64], Pubkey)> = by_stake_desc[1..4]
        .iter()
        .map(|&i| {
            let (wal, rep) = &mut wals[i];
            let AnchorVote::Ed25519 { voter_pk, sig, .. } =
                sign_anchor_ed25519_once(wal, rep, &seat_kps[i].1, i as u16, &seal1_a).unwrap()
            else {
                unreachable!()
            };
            (voter_pk, sig, staker_pdas[i])
        })
        .collect();
    env.anchor_ulog(&seal1_a, &post_slash_signers).unwrap();
    assert_eq!(u64_at(&env.vault_data(), V_LOG_SEQ), 2);

    // 5. Succinct `QAx` certificate verification over the 7 unequal-stake seats (`0` L1 signature bytes + tamper tooth).
    let qax_params = Params { epoch_slots: 1024, height: 4, ..qax::tiny() };
    let qax_kinds = Kinds { zero_bit: 0 };
    let mut qax_kps = Vec::with_capacity(7);
    let mut qax_trees = Vec::with_capacity(7);
    let mut qax_seats = Vec::with_capacity(7);
    for i in 0..7 {
        let mut sk = vec![0u8; qax_params.n];
        let mut seed = vec![0u8; qax_params.n];
        sk[0..2].copy_from_slice(&(i as u16 + 11).to_le_bytes());
        seed[0..2].copy_from_slice(&(i as u16 + 701).to_le_bytes());
        let kp = qax::KeyPair { params: qax_params, kinds: qax_kinds, sk, seed };
        let (pub_key, tree) = kp.key_and_tree();
        qax_seats.push(AnchorSeat {
            seat: i as u16,
            stake: stakes[i],
            voter_ed25519: seat_kps[i].1.verifying_key().to_bytes(),
            qax_key: Some(pub_key),
        });
        qax_kps.push(kp);
        qax_trees.push(tree);
    }
    let qax_roster = AnchorRoster { seats: qax_seats, others: 0 };
    let qax_seal = AnchorSeal { vault: *env.vault.as_array(), log_seq: 2, inputs_root: [0xC1; 32], zoda_da_root: [0xD1; 32] };
    let leaf = qax_params.leaf_of(qax_seal.log_seq, u64::from(QAX_ANCHOR_KIND));
    let mut qax_votes = Vec::new();
    for &i in &by_stake_desc[..4] {
        let (mut wal, recs) = Wal::open(dir.path().join(format!("qax_seat_{i}.wal"))).unwrap();
        let mut rep = ReplayState::from_records(&recs);
        let qk = qax_roster.seats[i].qax_key.as_ref().unwrap();
        let root = &qk[qax_params.n..];
        let path = qax::KeyPair::path_of(&qax_trees[i], leaf);
        let vote = sign_anchor_qax_once(&mut wal, &mut rep, &qax_kps[i], root, &path, i as u16, &qax_seal, QAX_DEFAULT_GRIND_BOUND)
            .unwrap()
            .expect("QAx grind finds vote");
        qax_votes.push(vote);
    }
    let qax_cert = WitnessSeal::assemble_qax(&qax_seal, &qax_roster, qax_params, qax_kinds, &qax_votes).unwrap();
    qax_cert.verify(&qax_seal, &qax_roster).unwrap();
    let bad_seal = AnchorSeal { inputs_root: [0xFE; 32], ..qax_seal };
    assert!(matches!(qax_cert.verify(&bad_seal, &qax_roster), Err(AnchorError::QAxStatementMismatch)));
}

#[test]
fn direct_l1_unified_log_and_240_deposit_anti_dos_flood() {
    // 1. Direct L1 unified-log survival on real LiteSVM `vault_node.so` (`DEPOSIT 33`, `POST 80`, single-tx `2.1 kB SEAL 84`, `ANCHOR 41`):
    //    proves crossing queue (`SSQDEPST`) and input log (`SSQULOG1`) stay strictly disjoint AND in-flight `ANCHOR` survives deposit floods.
    let mut seat_kps: Vec<(Keypair, SigningKey, u64)> = SEAT_STAKES
        .iter()
        .enumerate()
        .map(|(i, &stake)| {
            let seed = [0x60 + i as u8; 32];
            (Keypair::new_from_array(seed), SigningKey::from_bytes(&seed), stake)
        })
        .collect();
    seat_kps.sort_by_key(|(kp, _, _)| kp.pubkey().to_bytes());
    let mut env = LeanVaultSvm::new([0x02; 32], [0x55; 32], [10, 20, 30, 40]);
    let staker_pdas: Vec<Pubkey> = seat_kps
        .iter()
        .enumerate()
        .map(|(i, (kp, _, stake))| env.bond_seat(kp, *stake, [0xA0 + i as u8; 32]))
        .collect();
    env.warp_to(100);

    let sender = Keypair::new_from_array([0x77; 32]);
    env.svm.airdrop(&sender.pubkey(), 10_000_000_000).unwrap();

    // Crossing #0: `DEPOSIT (33)`
    let dep0_to = [0x21; 32];
    let dep0_back = [0x22; 32];
    env.deposit(5_000, &dep0_to, &dep0_back);
    let mut dep0_to50 = [0u8; 50];
    dep0_to50[..32].copy_from_slice(&dep0_to);
    let dep0_data = word_bytes(&carried(&dg(&dep0_back), &ZERO));
    let c_after_0 = deposit_link(&H, &[0u8; 32], 0, 5_000, &dep0_to50, KIND_VALUE, &dep0_data);

    // Crossing #1: `POST (80)`
    let (_post_rec, post_msg) = env.post_call(7_000, &sender, b"direct-l1-call-survives");
    let mut post_to50 = [0u8; 50];
    post_to50[..32].copy_from_slice(sender.pubkey().as_ref());
    let post_salt = v::message_salt(&post_msg);
    let post_data = word_bytes(&carried(&dg(sender.pubkey().as_array()), &post_salt));
    let c_after_1 = deposit_link(&H, &c_after_0, 1, 7_000, &post_to50, KIND_CALL, &post_data);

    // Input-log #0: single-tx `2,062 B` zero-lamport `SEAL (84)` -> lands in `SSQULOG1[0]`!
    let seal_commit = [0x44; 32];
    let envelope_2062 = vec![0x5Au8; 2_062];
    // Non-zero lamports (`check 104`) and oversized `> 2,496 B` (`check 100`) MUST be refused!
    assert!(env.seal_ulog(1_000, &sender, &seal_commit, &envelope_2062).is_err(), "non-zero SEAL amount must be refused");
    assert!(
        env.seal_ulog(0, &sender, &seal_commit, &vec![0x5Au8; MAX_DIRECT_SEAL_ENVELOPE + 1]).is_err(),
        "oversized SEAL envelope must be refused"
    );
    env.seal_ulog(0, &sender, &seal_commit, &envelope_2062).unwrap();
    let u_after_0 = seal_log_link(&H, &[0u8; 32], 0, 0, sender.pubkey().as_array(), sender.pubkey().as_array(), &seal_commit);

    // Sign an in-flight `ANCHOR (41)` for `vLogSeq = 1` BEFORE flooding 10 concurrent `DEPOSIT (33)`s!
    let in_flight_seal = AnchorSeal {
        vault: *env.vault.as_array(),
        log_seq: 1,
        inputs_root: [0xE1; 32],
        zoda_da_root: [0xE2; 32],
    };
    let anchor_signers: Vec<([u8; 32], [u8; 64], Pubkey)> = (0..5)
        .map(|i| {
            let pk = seat_kps[i].1.verifying_key().to_bytes();
            let sig = seat_kps[i].1.sign(&in_flight_seal.to_bytes()).to_bytes();
            (pk, sig, staker_pdas[i])
        })
        .collect();

    // 10 concurrent crossing `DEPOSIT (33)` entries arrive while the `ANCHOR (41)` is in flight!
    let mut cross_chain = c_after_1;
    for k in 0..10u64 {
        let to = [0x30 + k as u8; 32];
        env.deposit(1_000 + k, &to, &to);
        let mut to50 = [0u8; 50];
        to50[..32].copy_from_slice(&to);
        let d = word_bytes(&carried(&dg(&to), &ZERO));
        cross_chain = deposit_link(&H, &cross_chain, 2 + k, 1_000 + k, &to50, KIND_VALUE, &d);
    }

    // In-flight `ANCHOR (41)` signed at `vLogSeq = 1` STILL SUCCEEDS despite 10 new deposits!
    env.anchor_ulog(&in_flight_seal, &anchor_signers).unwrap();
    let u_after_1 = anchor_log_link(&H, &u_after_0, 1, &in_flight_seal.inputs_root, &in_flight_seal.zoda_da_root);

    let vdata = env.vault_data();
    assert_eq!(u64_at(&vdata, V_DEPOSITS), 12);
    assert_eq!(u64_at(&vdata, V_RESOLVED), 12);
    assert_eq!(bytes32_at(&vdata, V_CHAIN), cross_chain, "crossing V_CHAIN must match SolanaSquaredBook exactly");
    assert_eq!(u64_at(&vdata, V_LOG_SEQ), 2);
    assert_eq!(bytes32_at(&vdata, V_INPUTS_CHAIN), u_after_1);

    // 2. 240-deposit refundable-rent queue flood regression (`3a9d0b061`) on a LIVE HTTP sequencer:
    //    proves bounded `<= 10` draft runs AND uninterrupted `< 500 ms` `GET /status` and `GET /manifest`.
    let dir = tempfile::tempdir().unwrap();
    let cluster = generate_cluster_configs(&KeygenOptions {
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        seats: 20,
        pool: false,
        producers: SEAT_STAKES.to_vec(),
        execution: L1ExecutionKind::in_room("open"),
        ..KeygenOptions::new(dir.path().join("flood240"))
    })
    .unwrap();
    // Bootstrap directly onto Lean's 23-opcode `vault_node.so` (`L1ExecutionKind::in_room("open")` + `wind_slots != 0`).
    let sbf_bytes = load_vault_node_so();
    let l1 = bootstrap_l1(&cluster.manifest, &sbf_bytes, &cluster.keys_dir).unwrap();

    // Flood 240 refundable-rent deposits of 1,000 lamports each onto L1!
    for i in 0..240u64 {
        l1.deposit(1_000 + (i % 17), &solana_key(&[0x99; 32]), None).unwrap();
    }
    let snap = l1.observe_vault().unwrap();
    assert!(snap.pending_deposits.len() >= 240, "expected >= 240 pending deposits, got {}", snap.pending_deposits.len());

    let rt = tokio::runtime::Runtime::new().unwrap();
    let rpc_srv = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").unwrap();
    let mut manifest = cluster.manifest.clone();
    manifest.l1_rpc_url = rpc_srv.url.clone();
    let mut seq_cfg = RoleConfig::load(&cluster.sequencer).unwrap();
    seq_cfg.bind_addr = "127.0.0.1:0".into();
    seq_cfg.wal_dir = dir.path().join("seq_flood_wal");
    seq_cfg.poll_interval_ms = 50;

    let before_runs = draft_runs_begun();
    let daemon = rt.block_on(spawn_daemon_with_shutdown(seq_cfg, manifest.clone())).unwrap();
    let base = format!("http://{}", daemon.addr);

    // Poll `/status` and `/manifest` continuously while the sequencer digests the 240-deposit flood!
    let mut saw_pending_240 = false;
    for _ in 0..20 {
        let t_req = Instant::now();
        let (st_status, body_status) = http_req("GET", &format!("{base}/status"), &[], None);
        let (st_manifest, body_manifest) = http_req("GET", &format!("{base}/manifest"), &[], None);
        let elapsed = t_req.elapsed();
        assert_eq!(st_status, 200, "/status must stay 200 OK under 240-deposit flood: {body_status}");
        assert_eq!(st_manifest, 200, "/manifest must stay 200 OK under 240-deposit flood: {body_manifest}");
        assert!(elapsed < Duration::from_millis(500), "/status + /manifest stalled for {elapsed:?}");
        let v_status: Value = serde_json::from_str(&body_status).unwrap();
        let v_manifest: Value = serde_json::from_str(&body_manifest).unwrap();
        assert_eq!(v_manifest["vault_address_hex"], manifest.vault_address_hex);
        assert_eq!(v_status["ok"]["role"], "sequencer");
        if v_status["ok"]["vault"]["deposits_waiting"].as_u64().unwrap_or(0) >= 240 {
            saw_pending_240 = true;
            if draft_runs_begun() > before_runs {
                break;
            }
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    // Give the sequencer several extra poll ticks after observing 240 deposits to verify it does NOT re-run drafts!
    std::thread::sleep(Duration::from_millis(300));
    let (st_after, _) = http_req("GET", &format!("{base}/status"), &[], None);
    assert_eq!(st_after, 200);
    let runs_during_flood = draft_runs_begun() - before_runs;
    rt.block_on(daemon.shutdown());
    drop(rpc_srv);

    assert!(saw_pending_240, "sequencer must observe the 240-deposit L1 queue");
    assert!(
        runs_during_flood <= 10,
        "3a9d0b061 regression: expected <= 10 Draft::new runs for 240-deposit flood, got {runs_during_flood}"
    );
}

#[test]
fn confidential_flow_curve_ggm_s2_decider_settle_and_trampoline_exit() {
    // 1. Confidential `FlowCurveOrder` batch summation (`7` seats, `t = 5`, `4,096 B` `FlowBatchShare` -> `AggregateExcessDemand`,
    //    `0` individual orders decrypted!).
    let deal = FlowKeyDeal::deal_seeded([0x51; 32], 7, 5, 0, 0).unwrap();
    let venue_id = [0x33; 32];
    let collateral_per_lot = 100u64;
    let specs = [
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 64, lot_qty: 10 },
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 60, lot_qty: 15 },
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 55, lot_qty: 20 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 58, lot_qty: 12 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 62, lot_qty: 18 },
    ];
    let mut ciphertexts = Vec::with_capacity(specs.len());
    for (idx, &spec) in specs.iter().enumerate() {
        let payee = FlowPayee {
            money_owner: [0x10 + idx as u8; 32],
            goods_owner: [0x20 + idx as u8; 32],
            salt: [0x30 + idx as u8; 24],
        };
        let app_tag = flow_escrow_app_tag(&venue_id, &flow_terms(&spec, &payee), collateral_per_lot);
        let escrow = DrgPool5Note {
            asset_id: [0u8; 32],
            amount: spec.lot_qty * collateral_per_lot,
            owner_root: [0x40 + idx as u8; 32],
            app_tag,
            salt: [0x50 + idx as u8; 24],
        };
        let (ct, witness) = encrypt_flow_limit_order(
            &deal.epoch_key,
            venue_id,
            spec,
            collateral_per_lot,
            escrow,
            payee,
            &[0x60 + idx as u8; 32],
        )
        .unwrap();
        verify_flow_order_ntt_relation(&deal.epoch_key, &ct, &witness).unwrap();
        ciphertexts.push(ct);
    }
    let agg = try_sum_flow_batch(venue_id, &ciphertexts).unwrap();
    assert_eq!(agg.order_count, 5);
    let shares: Vec<_> = (0..5)
        .map(|s| {
            let sh = deal.seat_secrets[s].partial_decrypt(&agg, 0).unwrap();
            assert_eq!(FLOW_BATCH_SHARE_PAYLOAD_BYTES, 4_096);
            assert_eq!(sh.d_share.len() * 16, 4_096);
            sh
        })
        .collect();
    // `t - 1 = 4` shares MUST fail!
    assert!(matches!(
        reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &shares[..4]),
        Err(FlowError::InsufficientQuorumWeight { got: 4, need: 5 })
    ));
    // Tampered share signature MUST fail!
    let mut tampered_shares = shares.clone();
    tampered_shares[0].d_share[0][0] ^= 1;
    assert!(matches!(
        reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &tampered_shares),
        Err(FlowError::InvalidShareSignature(0))
    ));
    // 5 honest shares reconstruct ONLY the aggregate excess-demand curve (`0` individual orders decrypted).
    let demand = reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &shares).unwrap();
    assert_eq!(demand.buy_demand_by_tick[60], 25); // 10 (tick 64) + 15 (tick 60)
    assert_eq!(demand.buy_demand_by_tick[55], 45); // 10 + 15 + 20
    assert_eq!(demand.sell_supply_by_tick[60], 12); // 12 (tick 58)
    assert_eq!(demand.sell_supply_by_tick[62], 30); // 12 (tick 58) + 18 (tick 62)
    assert_eq!(demand.clearable_volume_at(60), 12);
    assert_eq!(demand.buy_demand_by_tick.len(), FLOW_TICKS);

    // 2. `SingleUseTicketEnvelope` `S2` leave-out secrecy at `N = 27, t = 19` (`2,062 B` compact header) AND `N = 7, t = 5`:
    {
        let setup27 = Setup::new_single_use([0x27; 32], 27).unwrap();
        let masters27: Vec<GgmTicketMaster> = (0..27)
            .map(|i| GgmTicketMaster::from_seed(i, 1, [0x10 + i as u8; 32]))
            .collect();
        let trees27: Vec<TicketSlabTree> = masters27.iter().map(|m| m.build_slab_tree(&setup27, 0, 4).unwrap()).collect();
        let roots27: Vec<_> = trees27.iter().map(TicketSlabTree::root).collect();
        let cols27: Vec<_> = trees27.iter().map(|t| t.open_column(0).unwrap()).collect();
        let u_keys_0 = verify_all_ticket_columns(&setup27, 1, 0, 0, 4, &roots27, &cols27).unwrap();
        let (env27, _) = seal_single_use_ticket(&setup27, 1, 0, 0, 19, &u_keys_0, None, b"order-27", &[0xAA; 32]).unwrap();
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(27, 19), 2_062);
        assert_eq!(GGM_SHARED_C1_BYTES + 27 * GGM_COMPACT_WRAP_BYTES, 2_062);
        assert!(env27.ciphertext.len() <= MAX_DIRECT_SEAL_ENVELOPE);
    }

    let setup7 = Setup::new_single_use([0x07; 32], 7).unwrap();
    let mut masters7: Vec<GgmTicketMaster> = (0..7)
        .map(|i| GgmTicketMaster::from_seed(i, 1, [0x80 + i as u8; 32]))
        .collect();
    let trees7: Vec<TicketSlabTree> = masters7.iter().map(|m| m.build_slab_tree(&setup7, 0, 4).unwrap()).collect();
    let roots7: Vec<_> = trees7.iter().map(TicketSlabTree::root).collect();
    let cols_t0: Vec<_> = trees7.iter().map(|t| t.open_column(0).unwrap()).collect();
    let cols_t1: Vec<_> = trees7.iter().map(|t| t.open_column(1).unwrap()).collect();
    let u_t0 = verify_all_ticket_columns(&setup7, 1, 0, 0, 4, &roots7, &cols_t0).unwrap();
    let u_t1 = verify_all_ticket_columns(&setup7, 1, 0, 1, 4, &roots7, &cols_t1).unwrap();
    let (env_included, _) = seal_single_use_ticket(&setup7, 1, 0, 0, 5, &u_t0, None, b"included-intent", &[0xBB; 32]).unwrap();
    let (env_excluded, _) = seal_single_use_ticket(&setup7, 1, 0, 1, 5, &u_t1, None, b"excluded-secret", &[0xCC; 32]).unwrap();

    // Honest seats (0..5) release & puncture ticket 0, and puncture excluded ticket 1 WITHOUT releasing!
    let mut rels_t0 = Vec::new();
    for m in &mut masters7[..5] {
        rels_t0.push(m.release_and_puncture(&setup7, 0, 0).unwrap().into_release());
        assert!(m.puncture_excluded(0, 1));
        assert!(matches!(
            m.release_and_puncture(&setup7, 0, 1),
            Err(GgmEnvelopeError::TicketAlreadyPunctured { slab_id: 0, ticket_j: 1 })
        ));
    }
    let (_, opened_pt) = open_single_use_ticket(&setup7, 5, &u_t0, &env_included, &rels_t0).unwrap();
    assert_eq!(opened_pt, b"included-intent");
    // Corrupt seats (5, 6) only hold 2 < t=5 releases for excluded ticket 1 -> permanently sealed (`S2`)!
    let corrupt_rels: Vec<_> = masters7[5..7]
        .iter_mut()
        .map(|m| m.release_and_puncture(&setup7, 0, 1).unwrap().into_release())
        .collect();
    assert!(matches!(
        open_single_use_ticket(&setup7, 5, &u_t1, &env_excluded, &corrupt_rels),
        Err(GgmEnvelopeError::TooFewReleases { got: 2, need: 5 })
    ));

    // Ticketless L1 forced slab envelope (`L1_FORCED_SLAB_ID`) ready for single-tx `SEAL (84)`!
    let forced_trees: Vec<TicketSlabTree> = masters7.iter().map(|m| m.build_slab_tree(&setup7, L1_FORCED_SLAB_ID, 2).unwrap()).collect();
    let forced_roots: Vec<_> = forced_trees.iter().map(TicketSlabTree::root).collect();
    let forced_cols0: Vec<_> = forced_trees.iter().map(|t| t.open_column(0).unwrap()).collect();
    let forced_u0 = verify_all_ticket_columns(&setup7, 1, L1_FORCED_SLAB_ID, 0, 2, &forced_roots, &forced_cols0).unwrap();
    let (forced_env, _) = seal_for_l1_forced_seq(&setup7, 1, 0, 5, &forced_u0, b"l1-censorship-free-order", &[0xDD; 32]).unwrap();
    let forced_wire = forced_env.to_bytes();
    assert!(forced_wire.len() <= MAX_DIRECT_SEAL_ENVELOPE, "forced L1 envelope must fit single-tx SEAL (84): {} B", forced_wire.len());

    // 3. Real LiteSVM `vault_node.so` Dual-Verifier (`SSQBDEC1` `[100, 1]` + `SSQLAST1` `[100]`) -> `FLOWS (49)` ->
    //    `CHECK_SETTLE (50)` -> `SETTLE (34)` -> `CLAIM (35)` + stateless `trampoline.so` (`TRAMPOLINE_OP 81`, `SSQTRAMP`) + `DEPOSIT_CLOSE (66)`!
    let mut seat_kps: Vec<(Keypair, SigningKey, u64)> = SEAT_STAKES
        .iter()
        .enumerate()
        .map(|(i, &stake)| {
            let seed = [0x20 + i as u8; 32];
            (Keypair::new_from_array(seed), SigningKey::from_bytes(&seed), stake)
        })
        .collect();
    seat_kps.sort_by_key(|(kp, _, _)| kp.pubkey().to_bytes());

    let state0_root = [10u64, 11, 12, 13];
    let state1_root = [20u64, 21, 22, 23];
    let state2_root = [30u64, 31, 32, 33];
    let state3_root = [40u64, 41, 42, 43];
    let mut env = LeanVaultSvm::new([0x03; 32], [0x77; 32], state0_root);
    let staker_pdas: Vec<Pubkey> = seat_kps
        .iter()
        .enumerate()
        .map(|(i, (kp, _, stake))| env.bond_seat(kp, *stake, [0xB0 + i as u8; 32]))
        .collect();
    env.warp_to(100);
    let qax_root_live = bytes32_at(&env.vault_data(), V_ROSTER_OR_QAX_ROOT);
    let qax_root_words = dg(&qax_root_live);

    let sender = Keypair::new_from_array([0x88; 32]);
    env.svm.airdrop(&sender.pubkey(), 10_000_000_000).unwrap();

    // Enqueue 2 crossing deposits (`SSQDEPST[0]`, `SSQDEPST[1]`) + 2 input-log entries (`SSQULOG1[0]` = forced `SEAL`, `SSQULOG1[1]` = `ANCHOR`).
    let dep0_pk = [0x11; 32];
    let dep1_pk = [0x22; 32];
    let dep0_rec = env.deposit(5_000_000, &dep0_pk, &dep0_pk);
    let dep1_rec = env.deposit(6_000_000, &dep1_pk, &dep1_pk);
    let forced_commit = H.keccak256(&forced_wire);
    let ulog0_rec = env.seal_ulog(0, &sender, &forced_commit, &forced_wire).unwrap();
    let seal_u1 = AnchorSeal { vault: *env.vault.as_array(), log_seq: 1, inputs_root: [0xF1; 32], zoda_da_root: [0xF2; 32] };
    let u1_signers: Vec<_> = (0..5)
        .map(|i| (seat_kps[i].1.verifying_key().to_bytes(), seat_kps[i].1.sign(&seal_u1.to_bytes()).to_bytes(), staker_pdas[i]))
        .collect();
    let ulog1_rec = env.anchor_ulog(&seal_u1, &u1_signers).unwrap();
    let ulog_chain_after_2 = bytes32_at(&env.vault_data(), V_INPUTS_CHAIN);
    assert_eq!(u64_at(&env.vault_data(), V_LOG_SEQ), 2);
    assert_eq!(u64_at(&env.vault_data(), V_DEPOSITS), 2);

    // Helper to install a checked `SSQBDEC1` state account and a fresh zeroed `SSQCHK04` check account.
    let make_decider_accounts = |env: &mut LeanVaultSvm, tag: u8, words32: &[u64; 32]| -> (Pubkey, Pubkey) {
        let s_pk = Pubkey::new_from_array([0xD0 + tag; 32]);
        let c_pk = Pubkey::new_from_array([0xC0 + tag; 32]);
        let mut s_data = vec![0u8; S_WORK];
        s_data[0..8].copy_from_slice(&CHECKED.to_le_bytes());
        s_data[S_NAME..S_PROOF].copy_from_slice(&[0xCD; 32]);
        s_data[S_PROOF..S_DIGEST].copy_from_slice(&[0x11; 32]);
        s_data[S_DIGEST..S_OPENER].copy_from_slice(&[0x22; 32]);
        s_data[S_OPENER..S_STATEMENT].copy_from_slice(env.payer.pubkey().as_ref());
        s_data[S_STATEMENT..S_STATEMENT + 8 * STATEMENT_WORDS].copy_from_slice(statement_bytes(words32));
        env.svm.set_account(s_pk, SvmAccount { lamports: 10_000_000, data: s_data, owner: DECIDER_PROG, executable: false, rent_epoch: 0 }).unwrap();
        env.svm.set_account(c_pk, SvmAccount { lamports: 10_000_000, data: vec![0u8; 8 * CHECK_WORDS], owner: VAULT_PROG, executable: false, rent_epoch: 0 }).unwrap();
        (s_pk, c_pk)
    };

    // --- Batch 0: Pure crossing settlement (`SSQDEPST[0]`, `ulog_seq = 0`, `ulog_chain = 0`) WHILE `SSQULOG1[0..2]` exist! ---
    let c0 = Crossing { to: dg(&dep0_pk), n: 5_000_000, kind: VALUE, data: carried(&dg(&dep0_pk), &ZERO) };
    let frame0 = RootPublicFrame {
        pre_root: state0_root,
        post_root: state1_root,
        inputs_chain: told_inputs_chain(&[c0]),
        exits_root: told_exits_chain(&[]),
        exits_total: 0,
        exits_count: 0,
        roster_or_qax_root: qax_root_words,
    };
    let words0 = frame0.to_decider_words(env.instance_words, 1, [0u64; 6]);
    let (s0, chk0) = make_decider_accounts(&mut env, 0, &words0);
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(s0), rw(chk0)],
            data: vec![TAKE, TAKE_DECIDER_MODE],
        }],
        &[],
    )
    .unwrap();
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk0)],
            data: [&[CHECK_FLOWS, FLOW_DEPOSIT][..], &c0.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();
    let keys_concat = [env.decider_vk.as_slice(), env.last_proof_vk.as_slice()].concat();
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk0)],
            data: [&[CHECK_SETTLE][..], &keys_concat].concat(),
        }],
        &[],
    )
    .unwrap();
    let mut pre0 = [0u8; 50];
    pre0[..32].copy_from_slice(&word_bytes(&state0_root));
    let mut post0 = [0u8; 50];
    post0[..32].copy_from_slice(&word_bytes(&state1_root));
    let chain_after_dep0 = bytes32_at(&env.svm.get_account(&dep0_rec).unwrap().data, 74);
    let hdr0 = Header {
        instance: *env.vault.as_array(),
        epoch: 0,
        seq: 0,
        prev_state: pre0,
        post_state: post0,
        zoda: [0u8; 144],
        inbox: 1,
        inbox_chain: chain_after_dep0,
        exits_root: exit_root_and_claim(&env.vault, 0, &[Crossing::value(ZERO, 0)], 0).0, // overwritten below for 0 exits
        exits_total: 0,
        tip: Tip { length: 0, slot: 0, counts: [0; 11] },
        trail: [0u8; 32],
    };
    // Exact 0-exit root: 8 levels of `exit_node(z, z)` starting from `[0; 32]`.
    let zero_exits_root = (0..EXIT_DEPTH).fold([0u8; 32], |acc, _| exit_node(&H, &acc, &acc));
    let hdr0 = Header { exits_root: zero_exits_root, ..hdr0 };
    let batch0_pda = pda(&VAULT_PROG, &[BATCH_SEED, env.vault.as_ref(), &0u64.to_le_bytes()]);
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![
                by(env.payer.pubkey()),
                rw(env.vault),
                rw(batch0_pda),
                ro(dep0_rec),
                ro(dep1_rec),
                ro(SYSVAR_INSTRUCTIONS),
                ro(SYSTEM_PROG),
                ro(chk0),
            ],
            data: [&[SETTLE][..], &hdr0.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();
    assert_eq!(u64_at(&env.vault_data(), V_SEQ), 1);
    assert_eq!(u64_at(&env.vault_data(), V_INBOX), 1);
    assert_eq!(u64_at(&env.vault_data(), V_CONSUMED_LOG_SEQ), 0, "pure crossing batch leaves V_CONSUMED_LOG_SEQ untouched");

    // --- Batch 1: Unified settlement consuming `SSQDEPST[1]` + `SSQULOG1[0..2]` via 4-account non-racy prefix match! ---
    // First, append a concurrent `ANCHOR (41)` (`SSQULOG1[2]`) BEFORE `CHECK_SETTLE (50)` so `vLogSeq = 3 > bUlogSeq = 2`!
    let seal_u2 = AnchorSeal { vault: *env.vault.as_array(), log_seq: 2, inputs_root: [0xF3; 32], zoda_da_root: [0xF4; 32] };
    let u2_signers: Vec<_> = (0..5)
        .map(|i| (seat_kps[i].1.verifying_key().to_bytes(), seat_kps[i].1.sign(&seal_u2.to_bytes()).to_bytes(), staker_pdas[i]))
        .collect();
    let ulog2_rec = env.anchor_ulog(&seal_u2, &u2_signers).unwrap();
    assert_eq!(u64_at(&env.vault_data(), V_LOG_SEQ), 3);

    // Prepare 2 exits: exit 0 (`kValue` 1,500,000 lamports to `alice`), exit 1 (`kCall` 4,000,000 lamports via stateless `trampoline.so`!).
    let alice = Pubkey::new_from_array([0x51; 32]);
    let bob = Pubkey::new_from_array([0x52; 32]);
    env.svm.set_account(alice, SvmAccount { lamports: 1_000_000, data: vec![], owner: SYSTEM_PROG, executable: false, rent_epoch: 0 }).unwrap();
    env.svm.set_account(bob, SvmAccount { lamports: 2_000_000, data: vec![], owner: SYSTEM_PROG, executable: false, rent_epoch: 0 }).unwrap();

    let call_from = [0x33u8; 32];
    let caller_pda = pda(&TRAMPOLINE_PROG, &[CALLER_SEED, env.vault.as_ref(), &call_from]);
    env.svm.set_account(caller_pda, SvmAccount { lamports: 2_000_000, data: vec![], owner: SYSTEM_PROG, executable: false, rent_epoch: 0 }).unwrap();
    // System transfer 3,000,000 lamports from `caller_pda` (signed by `trampoline.so`) to `bob`!
    let sys_transfer_ix = [&2u32.to_le_bytes()[..], &3_000_000u64.to_le_bytes()].concat();
    let mut call_bytes = Vec::new();
    call_bytes.extend_from_slice(SYSTEM_PROG.as_ref());
    call_bytes.push(0); // told = false
    call_bytes.push(2); // 2 accounts
    call_bytes.extend_from_slice(caller_pda.as_ref());
    call_bytes.push(1);
    call_bytes.extend_from_slice(bob.as_ref());
    call_bytes.push(1);
    call_bytes.extend_from_slice(&sys_transfer_ix);

    let x0 = Crossing::value(dg(alice.as_array()), 1_500_000);
    let x1 = Crossing { to: dg(caller_pda.as_array()), n: 4_000_000, kind: CALL, data: call_digest(&call_from, &call_bytes) };
    let exits1 = [x0, x1];
    let (exits1_root, claim_x0) = exit_root_and_claim(&env.vault, 1, &exits1, 0);
    let (_, claim_x1) = exit_root_and_claim(&env.vault, 1, &exits1, 1);

    let c1 = Crossing { to: dg(&dep1_pk), n: 6_000_000, kind: VALUE, data: carried(&dg(&dep1_pk), &ZERO) };
    let frame1 = RootPublicFrame {
        pre_root: state1_root,
        post_root: state2_root,
        inputs_chain: told_inputs_chain(&[c1]),
        exits_root: told_exits_chain(&exits1),
        exits_total: 5_500_000,
        exits_count: 2,
        roster_or_qax_root: qax_root_words,
    };
    let words1 = frame1.to_decider_words(env.instance_words, 2, ulog_evidence(&ulog_chain_after_2, 2));
    let (s1, chk1) = make_decider_accounts(&mut env, 1, &words1);
    env.send_ixs(
        &[Instruction { program_id: VAULT_PROG, accounts: vec![by(env.payer.pubkey()), ro(s1), rw(chk1)], data: vec![TAKE, TAKE_DECIDER_MODE] }],
        &[],
    )
    .unwrap();
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk1)],
            data: [&[CHECK_FLOWS, FLOW_DEPOSIT][..], &c1.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk1)],
            data: [&[CHECK_FLOWS, FLOW_EXIT][..], &x0.to_bytes(), &x1.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();

    // 3-account tip `CHECK_SETTLE (50)` MUST fail because `vLogSeq = 3 != bUlogSeq = 2`,
    // whereas 4-account prefix `CHECK_SETTLE (50)` with `acct 3 = ulog1_rec (SSQULOG1[1])` SUCCEEDS!
    assert!(
        env.send_ixs(
            &[Instruction {
                program_id: VAULT_PROG,
                accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk1)],
                data: [&[CHECK_SETTLE][..], &keys_concat].concat(),
            }],
            &[],
        )
        .is_err(),
        "3-acct tip CHECK_SETTLE must reject stale prefix when vLogSeq moved ahead"
    );
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(env.payer.pubkey()), ro(env.vault), rw(chk1), ro(ulog1_rec)],
            data: [&[CHECK_SETTLE][..], &keys_concat].concat(),
        }],
        &[],
    )
    .unwrap();

    let mut post1 = [0u8; 50];
    post1[..32].copy_from_slice(&word_bytes(&state2_root));
    let chain_after_dep1 = bytes32_at(&env.svm.get_account(&dep1_rec).unwrap().data, 74);
    let hdr1 = Header {
        instance: *env.vault.as_array(),
        epoch: 0,
        seq: 1,
        prev_state: post0,
        post_state: post1,
        zoda: [0u8; 144],
        inbox: 2,
        inbox_chain: chain_after_dep1,
        exits_root: exits1_root,
        exits_total: 5_500_000,
        tip: Tip { length: 0, slot: 0, counts: [0; 11] },
        trail: hdr0.leaves(&H),
    };
    let batch1_pda = pda(&VAULT_PROG, &[BATCH_SEED, env.vault.as_ref(), &1u64.to_le_bytes()]);
    let dummy_wait = Pubkey::new_from_array([0xDD; 32]);
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![
                by(env.payer.pubkey()),
                rw(env.vault),
                rw(batch1_pda),
                ro(dep1_rec),
                ro(dummy_wait),
                ro(SYSVAR_INSTRUCTIONS),
                ro(SYSTEM_PROG),
                ro(chk1),
            ],
            data: [&[SETTLE][..], &hdr1.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();
    assert_eq!(u64_at(&env.vault_data(), V_SEQ), 2);
    assert_eq!(u64_at(&env.vault_data(), V_CONSUMED_LOG_SEQ), 2, "SETTLE must advance V_CONSUMED_LOG_SEQ to 2");

    // 4-acct `CLAIM (35)` pays `alice` (`kValue` exit 0).
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![rw(env.vault), rw(batch1_pda), rw(alice), rw(env.payer.pubkey())],
            data: [&[CLAIM][..], &claim_x0].concat(),
        }],
        &[],
    )
    .unwrap();
    assert_eq!(env.svm.get_account(&alice).unwrap().lamports, 2_500_000);

    // Stateless `trampoline.so` (`TRAMPOLINE_OP = 81`, `[SSQTRAMP, vault]` -> `vault_node.so` 5-acct `CLAIM 35` -> System CPI)
    // executes `kCall` exit 1, debiting vault by 4,000,000 and transferring 3,000,000 from `caller_pda` to `bob`!
    let tramp_pda = pda(&TRAMPOLINE_PROG, &[TRAMPOLINE_SEED, env.vault.as_ref()]);
    let tramp_accts = vec![
        rw(env.vault),
        rw(batch1_pda),
        rw(caller_pda),
        rw(env.payer.pubkey()),
        ro(tramp_pda),
        ro(VAULT_PROG),
        ro(SYSTEM_PROG),
        rw(caller_pda),
        rw(bob),
    ];
    let tramp_data = [&[TRAMPOLINE_OP][..], &claim_x1, &call_from, &call_bytes].concat();
    // Direct opcode 81 on `vault_node.so` is gone (0 self-CPI)!
    assert!(
        env.send_ixs(&[Instruction { program_id: VAULT_PROG, accounts: tramp_accts.clone(), data: tramp_data.clone() }], &[]).is_err(),
        "vault_node.so must reject opcode 81 (no self-CPI)"
    );
    env.send_ixs(&[Instruction { program_id: TRAMPOLINE_PROG, accounts: tramp_accts.clone(), data: tramp_data.clone() }], &[]).unwrap();
    assert_eq!(env.svm.get_account(&caller_pda).unwrap().lamports, 3_000_000); // 2M + 4M - 3M
    assert_eq!(env.svm.get_account(&bob).unwrap().lamports, 5_000_000); // 2M + 3M
    assert!(env.svm.get_account(&batch1_pda).is_none(), "last claimed exit closes SSQBATCH");
    assert!(
        env.send_ixs(&[Instruction { program_id: TRAMPOLINE_PROG, accounts: tramp_accts, data: tramp_data }], &[]).is_err(),
        "kCall exit cannot be replayed"
    );

    // `DEPOSIT_CLOSE (66)` refunds BOTH consumed crossing `SSQDEPST[0..2]` AND consumed `SSQULOG1[0..2]`,
    // while refusing unconsumed `SSQULOG1[2]` (`dIndex = 2 >= V_CONSUMED_LOG_SEQ = 2`)!
    let payer_pk = env.payer.pubkey();
    env.deposit_close(dep0_rec, payer_pk).unwrap();
    env.deposit_close(dep1_rec, payer_pk).unwrap();
    env.deposit_close(ulog0_rec, payer_pk).unwrap();
    env.deposit_close(ulog1_rec, payer_pk).unwrap();
    assert!(env.deposit_close(ulog2_rec, payer_pk).is_err(), "unconsumed SSQULOG1[2] must not close yet");
    assert!(env.svm.get_account(&ulog0_rec).is_none() && env.svm.get_account(&ulog1_rec).is_none());

    // --- Batch 2: Live `LastProof` (`SSQLAST1`, single-byte `[100]`) dual-verifier check -> `SETTLE (34)` side-by-side! ---
    let mut lp_stmt = [0u64; STATEMENT_WORDS];
    lp_stmt[0..4].copy_from_slice(&[101, 102, 103, 104]);
    lp_stmt[4..8].copy_from_slice(&state2_root);
    lp_stmt[8] = 999_999; // arbitrary LastProof VM run word (NOT exits_total!)
    lp_stmt[9] = 777;     // arbitrary LastProof VM run word (NOT exits_count!)
    lp_stmt[10] = 105;    // 5th fixed word (NOT bUlogSeq!)
    lp_stmt[11..15].copy_from_slice(&state3_root);
    lp_stmt[15..19].copy_from_slice(&env.instance_words);
    lp_stmt[19] = 1;
    lp_stmt[20..24].copy_from_slice(&ZERO);
    lp_stmt[24..28].copy_from_slice(&told_inputs_chain(&[]));
    lp_stmt[28..32].copy_from_slice(&told_exits_chain(&[]));

    let lp_s_pk = Pubkey::new_from_array([0xD9; 32]);
    let lp_chk = Pubkey::new_from_array([0xC9; 32]);
    let mut lp_s_data = vec![0u8; S_WORK];
    lp_s_data[0..8].copy_from_slice(&CHECKED.to_le_bytes());
    lp_s_data[S_NAME..S_PROOF].copy_from_slice(&[0xEF; 32]);
    lp_s_data[S_OPENER..S_STATEMENT].copy_from_slice(payer_pk.as_ref());
    lp_s_data[S_STATEMENT..S_STATEMENT + 8 * STATEMENT_WORDS].copy_from_slice(statement_bytes(&lp_stmt));
    env.svm.set_account(lp_s_pk, SvmAccount { lamports: 10_000_000, data: lp_s_data, owner: LAST_PROOF_PROG, executable: false, rent_epoch: 0 }).unwrap();
    env.svm.set_account(lp_chk, SvmAccount { lamports: 10_000_000, data: vec![0u8; 8 * CHECK_WORDS], owner: VAULT_PROG, executable: false, rent_epoch: 0 }).unwrap();

    // Single-byte `[TAKE]` (`[100]`) takes `SSQLAST1`!
    env.send_ixs(
        &[Instruction { program_id: VAULT_PROG, accounts: vec![by(payer_pk), ro(lp_s_pk), rw(lp_chk)], data: vec![TAKE] }],
        &[],
    )
    .unwrap();
    env.send_ixs(
        &[Instruction { program_id: VAULT_PROG, accounts: vec![by(payer_pk), ro(env.vault), rw(lp_chk)], data: vec![CHECK_FLOWS, FLOW_DEPOSIT] }],
        &[],
    )
    .unwrap();
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![by(payer_pk), ro(env.vault), rw(lp_chk)],
            data: [&[CHECK_SETTLE][..], &keys_concat].concat(),
        }],
        &[],
    )
    .unwrap();
    let mut post2 = [0u8; 50];
    post2[..32].copy_from_slice(&word_bytes(&state3_root));
    let hdr2 = Header {
        instance: *env.vault.as_array(),
        epoch: 0,
        seq: 2,
        prev_state: post1,
        post_state: post2,
        zoda: [0u8; 144],
        inbox: 2,
        inbox_chain: chain_after_dep1,
        exits_root: zero_exits_root,
        exits_total: 0,
        tip: Tip { length: 0, slot: 0, counts: [0; 11] },
        trail: hdr1.leaves(&H),
    };
    let batch2_pda = pda(&VAULT_PROG, &[BATCH_SEED, env.vault.as_ref(), &2u64.to_le_bytes()]);
    env.send_ixs(
        &[Instruction {
            program_id: VAULT_PROG,
            accounts: vec![
                by(payer_pk),
                rw(env.vault),
                rw(batch2_pda),
                ro(dep1_rec),
                ro(dummy_wait),
                ro(SYSVAR_INSTRUCTIONS),
                ro(SYSTEM_PROG),
                ro(lp_chk),
            ],
            data: [&[SETTLE][..], &hdr2.to_bytes()].concat(),
        }],
        &[],
    )
    .unwrap();
    assert_eq!(u64_at(&env.vault_data(), V_SEQ), 3, "dual-verifier live SSQLAST1 batch settled cleanly");
    assert_eq!(u64_at(&env.vault_data(), V_CONSUMED_LOG_SEQ), 2, "SSQLAST1 settlement leaves V_CONSUMED_LOG_SEQ untouched");
}
