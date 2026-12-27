// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end LiteSVM tests for the universal `boundKey` frozen-vault escape path
//! (`SolanaLift.Shown.EscapeItem.ProgramOut`, `dsig_solana_wire::escape_item::program`,
//! `PanZk.Zkvm.FrozenProgram`):
//!
//! 1. Order book maker, market hall depositor, bounty-free contract (Mode 1 `LedgerHolder`),
//!    and sovereign agent each leave the same frozen vault via the exact same `OP_PROGRAM_INIT` /
//!    `OP_PROGRAM_LEG` path, in both native SOL and a bridged SPL token (6 decimals), using a
//!    real `wired_decider.so` (`SSQBWIR1`, `k = 10`) `VerifiedReceipt` pinned alongside the
//!    settlement verifier in `vault.v3_vk_hash` (`SSQVKS03`).
//! 2. CPMM LP-tracked pool: two LPs burn shares sequentially via `OP_PROGRAM_LOCK` +
//!    `OP_PROGRAM_LEG` with floor-division pro-rata payouts and zero stranded dust on last LP exit.
//! 3. Negative controls (every one red without the guard): second try refused at leg / voucher /
//!    `SSQESCAP` nullifier; stale commitment; wrong Mode 0 recipient; missing/wrong Mode 1 holder
//!    signature; active turn lock refusal + expired bond slashing to honest taker; overdraw;
//!    zero-noop; cross-protocol rejection of `SettleStatementV3` in `OP_PROGRAM_LEG` (check 1723)
//!    and live `BoundLegStatement` in `vault_node.so` `OP_SETTLE` (check 312); crash-safe
//!    `OP_PROGRAM_RECEIPT` re-emission + `OP_CLOSE`.

use super::*;
use dsig_lastproof::hash::digests;
use dsig_solana_wire::claim_run::TOKEN;
use dsig_solana_wire::escape_item::program::{
    self as prog, BoundLegStatement, LEASE_BOND, LEASE_SLOTS, LEG_VOUCHER_SEED, LegVoucher,
    MODE_DIRECT_EXIT, MODE_LEDGER_HOLDER, MODE_LEDGER_ONE_TIME, PROGRAM_STATE_SEED, ProgramState,
    bound_key, bridge_of, direct_tx, l1_key, ledger_holder_tx, mint_asset, sol_item_id,
    tok_item_id, token_count_name,
};
use dsig_solana_wire::field::Ext3 as E;
use dsig_solana_wire::ssqbdec2::{
    self, Error, Frame, PROOF_PREFIX, WiredCircuit, WiredConfig, WiredProverKey, decode_rows,
};

#[path = "../../../dsig-solana-wire/tests/ssqbdec2/fixture.rs"]
mod fixture;

const WIRED_DECIDER: Address = Address::new_from_array([0xD5; 32]);
const SETTLE_DECIDER: Address = Address::new_from_array([0xD0; 32]);
const SETTLE_KEY_ID: [u8; 32] = [0x11; 32];
const MINT_ADDR: Address = Address::new_from_array([0x91; 32]);
const MINT_DECIMALS: u8 = 6;
const SPL_RESERVE_INIT: u64 = 10_000_000;

fn sha256(b: &[u8]) -> [u8; 32] {
    let mut d = [0u8; 32];
    digests(b, b.len(), std::slice::from_mut(&mut d));
    d
}

struct FastSha;
impl ssqbdec2::Hash256 for FastSha {
    fn hash(&self, msg: &[u8]) -> [u8; 32] {
        sha256(msg)
    }
    fn hash_chunks(&self, msgs: &[u8], msg_len: usize, out: &mut [[u8; 32]]) {
        digests(msgs, msg_len, out);
    }
}

fn wired_decider_so() -> Vec<u8> {
    let path = format!("{}/artifacts/wired_decider.so", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

fn make_mint(authority: &[u8; 32], supply: u64, decimals: u8) -> Vec<u8> {
    let mut m = vec![0u8; 82];
    m[0] = 1;
    m[4..36].copy_from_slice(authority);
    m[36..44].copy_from_slice(&supply.to_le_bytes());
    m[44] = decimals;
    m[45] = 1;
    m
}

fn make_token_acct(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

fn token_balance(svm: &LiteSVM, acct: &Address) -> u64 {
    let d = &svm.get_account(acct).expect("token account").data;
    u64::from_le_bytes(d[64..72].try_into().unwrap())
}

fn pin_path(pin: &v::SettlePinV3) -> (u64, [[u8; 32]; 3]) {
    let raw = pin.encode(None);
    assert_eq!(raw.len(), 1 + 8 + 96, "expected 8-leaf SSQVKS03 path");
    let idx = u64::from_le_bytes(raw[1..9].try_into().unwrap());
    let mut sibs = [[0u8; 32]; 3];
    for i in 0..3 {
        sibs[i].copy_from_slice(&raw[9 + 32 * i..9 + 32 * (i + 1)]);
    }
    (idx, sibs)
}

/// Real `k = 10` `SSQBWIR1` Lean-emitted sparse-wired circuit (`solift/wired-rows` `k10.rows`)
/// verifying a 32-word `Frame`.
struct BoundLegCircuit {
    fixture: fixture::Fixture,
}

impl BoundLegCircuit {
    fn new(cfg: WiredConfig) -> Self {
        assert_eq!(cfg, WiredConfig::for_k(10));
        Self { fixture: fixture::Fixture::load(10) }
    }

    fn prove(&self, key: &WiredProverKey, frame: &Frame) -> Vec<u8> {
        let advice = self.fixture.honest_advice(frame);
        let witness = self.fixture.circuit.eval_witness(frame, &advice).unwrap();
        key.prove_with(&FastSha, frame, &witness).unwrap()
    }
}

struct ProgHarness {
    svm: LiteSVM,
    payer: Keypair,
    vault: Address,
    root: [u8; 32],
    opened: Vec<Vec<u8>>,
    reg_opening: Vec<u8>,
    asset: u64,
    reserve_ata: Address,
    bound_key_id: [u8; 32],
    vk_path: Option<(u64, [[u8; 32]; 3])>,
    salt: u64,
    rcpt_seq: u8,
}

impl ProgHarness {
    fn new(records: &[[Dg; 6]], bound_key_id: [u8; 32], freeze_immediately: bool) -> Self {
        Self::new_with_mode(records, bound_key_id, freeze_immediately, false)
    }

    fn new_with_mode(records: &[[Dg; 6]], bound_key_id: [u8; 32], freeze_immediately: bool, direct_vk: bool) -> Self {
        let asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);
        let reg_key = l1_key(asset);
        let reg_val = bridge_of(MINT_ADDR.as_array(), MINT_DECIMALS);
        let reg_leaf = chain_from(ZERO, &[reg_key, reg_val]);
        let at = digit(&place(&reg_key), 0);
        let (reg_path, reg_root) = among(&[(at, reg_leaf)], at);
        let reg_opening = [le(&[1]), le(reg_path.as_flattened())].concat();
        let (root, opened) = registered_state(records, reg_root);

        let mut svm = LiteSVM::new()
            .with_feature_set(LiteSVM::mainnet_feature_set())
            .with_builtins()
            .with_precompiles()
            .with_sigverify(true);
        for (id, so) in [(VAULT_PROGRAM, "vault_node.so"), (PROGRAM, "escape_item.so")] {
            let path = format!("{}/artifacts/{so}", env!("CARGO_MANIFEST_DIR"));
            svm.add_program(id, &std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}")))
                .unwrap();
        }
        svm.add_program(WIRED_DECIDER, &wired_decider_so()).unwrap();

        let payer = Keypair::new_from_array([42; 32]);
        svm.airdrop(&payer.pubkey(), 1 << 39).unwrap();
        let me = payer.pubkey();
        let ns = [0x66u8; 32];
        let vault = Address::find_program_address(&[v::VAULT_SEED, me.as_ref(), &ns], &VAULT_PROGRAM).0;

        let (decider_id, vk_root, vk_path) = if direct_vk {
            let direct = v::settle_vk_hash_v3(&H, WIRED_DECIDER.as_array(), &bound_key_id, vault.as_array());
            (WIRED_DECIDER, direct, None)
        } else {
            let keys: [v::SettleKeyV3; 2] = [
                (*SETTLE_DECIDER.as_array(), SETTLE_KEY_ID),
                (*WIRED_DECIDER.as_array(), bound_key_id),
            ];
            let pin = v::SettlePinV3::new(&H, vault.as_array(), &keys, keys[1]).unwrap();
            (SETTLE_DECIDER, pin.root, Some(pin_path(&pin)))
        };
        let esc_vk = v::escape_vk_hash_v3(&H, PROGRAM.as_array(), &pinned_name(&H, &pins()), vault.as_array());

        let tok_prog = Address::new_from_array(TOKEN);
        let reserve_ata = Address::find_program_address(&[v::RESERVE_V3_SEED, vault.as_ref(), MINT_ADDR.as_ref()], &VAULT_PROGRAM).0;
        let funder_ata = Address::new_from_array([0x92; 32]);
        svm.set_account(MINT_ADDR, Account { lamports: 10_000_000, data: make_mint(&[0x99; 32], SPL_RESERVE_INIT * 2, MINT_DECIMALS), owner: tok_prog, ..Account::default() }).unwrap();
        svm.set_account(funder_ata, Account { lamports: 10_000_000, data: make_token_acct(&MINT_ADDR, &me, SPL_RESERVE_INIT), owner: tok_prog, ..Account::default() }).unwrap();

        let mut h = Self {
            svm,
            payer,
            vault,
            root,
            opened,
            reg_opening,
            asset,
            reserve_ata,
            bound_key_id,
            vk_path,
            salt: 100,
            rcpt_seq: 0,
        };
        h.svm.warp_to_slot(100);
        let ix = v::encode_init_vault_v3(
            &ns,
            decider_id.as_array(),
            &[0xD1; 32],
            &vk_root,
            &esc_vk,
            &[0x55; 32],
            &[0xEE; 32],
            &root,
            50,
            100,
            WIND,
            0,
            0,
        );
        h.send_as(&h.payer.insecure_clone(), VAULT_PROGRAM, metas(&v::init_vault_v3_accounts(*me.as_array(), *vault.as_array(), [0; 32])), ix.to_vec(), &[]).unwrap();

        // Fund vault SOL reserve (inbox 0) and bridged SPL reserve (inbox 1).
        let inbox0 = Address::find_program_address(&[v::INBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()], &VAULT_PROGRAM).0;
        h.send_as(
            &h.payer.insecure_clone(),
            VAULT_PROGRAM,
            metas(&v::enqueue_sol_v3_accounts(*me.as_array(), *vault.as_array(), *inbox0.as_array(), [0; 32])),
            v::encode_enqueue_v3(&[0; 32], RESERVE, me.as_array(), &[7; 32], 0, 0, &[]),
            &[],
        ).unwrap();
        let inbox1 = Address::find_program_address(&[v::INBOX_V3_SEED, vault.as_ref(), &1u64.to_le_bytes()], &VAULT_PROGRAM).0;
        h.send_as(
            &h.payer.insecure_clone(),
            VAULT_PROGRAM,
            metas(&v::enqueue_spl_v3_accounts(*me.as_array(), *vault.as_array(), *inbox1.as_array(), [0; 32], *funder_ata.as_array(), *MINT_ADDR.as_array(), *reserve_ata.as_array(), TOKEN)),
            v::encode_enqueue_v3(MINT_ADDR.as_array(), SPL_RESERVE_INIT, me.as_array(), &[7; 32], 0, MINT_DECIMALS, &[]),
            &[],
        ).unwrap();

        if freeze_immediately {
            h.svm.warp_to_slot(100 + WIND + 1);
        }
        h
    }

    fn send_as(&mut self, payer: &Keypair, program_id: Address, accounts: Vec<AccountMeta>, data: Vec<u8>, extra: &[&Keypair]) -> Sent {
        self.svm.expire_blockhash();
        let limit = Instruction {
            program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"),
            accounts: vec![],
            data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
        };
        let ix = Instruction { program_id, accounts, data };
        let mut who: Vec<&Keypair> = vec![payer];
        who.extend_from_slice(extra);
        let tx = Transaction::new_signed_with_payer(&[limit, ix], Some(&payer.pubkey()), &who, self.svm.latest_blockhash());
        assert!(tx.message_data().len() <= 4_096, "tx too large: {} B", tx.message_data().len());
        self.svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| {
            let said = format!("{:?}", e.err);
            assert!(!e.meta.logs.join("\n").contains("ccess violation"), "memory fault: {:?}", e.meta.logs);
            let code = said.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok()).map(|n| n - 1);
            if code.is_none() {
                eprintln!("non-custom tx error: {said}\nlogs: {:?}", e.meta.logs);
            }
            code
        })
    }

    fn pda(&self, seeds: &[&[u8]]) -> Address {
        Address::find_program_address(seeds, &PROGRAM).0
    }

    fn prog_state_pda(&self, k: &Dg) -> Address {
        self.pda(&[PROGRAM_STATE_SEED, self.vault.as_ref(), &self.root, bytes(k)])
    }

    fn leg_voucher_pda(&self, k: &Dg, nonce: u64) -> Address {
        self.pda(&[LEG_VOUCHER_SEED, self.vault.as_ref(), &self.root, bytes(k), &nonce.to_le_bytes()])
    }

    fn count_pda(&self, name: &[u8; 32]) -> Address {
        self.pda(&[item::COUNT_SEED, self.vault.as_ref(), &self.root, name])
    }

    fn init_program(&mut self, rec_idx: usize, k: &Dg, names: &Dg, terms: &Dg, bridged: bool) -> Result<(Address, u64), Option<u32>> {
        self.init_program_asset(rec_idx, k, names, terms, if bridged { self.asset } else { 0 }, bridged, &pins())
    }

    fn init_program_asset(&mut self, rec_idx: usize, k: &Dg, names: &Dg, terms: &Dg, asset: u64, bridged: bool, p: &[u8; item::PINS]) -> Result<(Address, u64), Option<u32>> {
        let ps = self.prog_state_pda(k);
        let stream = prog::init_stream(
            &self.opened[rec_idx],
            names,
            terms,
            asset,
            if bridged { Some((MINT_ADDR.as_array(), MINT_DECIMALS, &self.reg_opening)) } else { None },
        );
        let brought = [&[0u8][..], &stream].concat();
        let data = prog::init_data(INBOX, p, &brought);
        let me = self.payer.pubkey();
        let cu = self.send_as(
            &self.payer.insecure_clone(),
            PROGRAM,
            vec![signer(me), rw(ps), ro(self.vault), ro(SYSTEM)],
            data,
            &[],
        )?;
        Ok((ps, cu))
    }

    /// Crank a REAL `wired_decider.so` proof on-chain for `stmt`, returning `(receipt_addr, crank_cus)`.
    fn crank_real_wired_receipt(&mut self, circuit: &BoundLegCircuit, key: &WiredProverKey, cfg: WiredConfig, stmt: &BoundLegStatement) -> (Address, Vec<u64>) {
        self.rcpt_seq += 1;
        let proof_addr = Address::new_from_array([0xA0, self.rcpt_seq, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
        let state_addr = Address::new_from_array([0xA1, self.rcpt_seq, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
        let frame = stmt.to_bytes();
        let payload = circuit.prove(key, &frame);
        self.svm.set_account(proof_addr, Account { lamports: 10_000_000, data: [&[0u8; PROOF_PREFIX][..], &payload].concat(), owner: Address::default(), ..Account::default() }).unwrap();
        self.svm.set_account(state_addr, Account { lamports: 10_000_000, data: vec![0u8; v::VERIFIED_RECEIPT_V3_MIN_LEN], owner: WIRED_DECIDER, ..Account::default() }).unwrap();
        let me = self.payer.pubkey();
        let mut cus = Vec::new();
        cus.push(self.send_as(&self.payer.insecure_clone(), WIRED_DECIDER, vec![ro(proof_addr), rw(state_addr), AccountMeta::new_readonly(me, true)], vec![1], &[]).unwrap());
        for _ in 0..cfg.num_query_cranks {
            cus.push(self.send_as(&self.payer.insecure_clone(), WIRED_DECIDER, vec![ro(proof_addr), rw(state_addr)], vec![3], &[]).unwrap());
        }
        let st = &self.svm.get_account(&state_addr).unwrap().data;
        assert_eq!(u64::from_le_bytes(st[0..8].try_into().unwrap()), 2, "wired_decider must reach status=2");
        (state_addr, cus)
    }

    fn put_bound_receipt(&mut self, stmt: &BoundLegStatement) -> Address {
        self.rcpt_seq += 1;
        let addr = Address::new_from_array([0xA2, self.rcpt_seq, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]);
        let raw = stmt.to_verified_receipt(&self.bound_key_id, &[0x31; 32], &[0x32; 32], self.payer.pubkey().as_array()).to_vec();
        self.svm.set_account(addr, Account { lamports: 10_000_000, data: raw, owner: WIRED_DECIDER, ..Account::default() }).unwrap();
        addr
    }

    fn next_salts(&mut self) -> (u64, u64) {
        self.salt += 2;
        (self.salt - 1, self.salt)
    }

    #[allow(clippy::too_many_arguments)]
    fn submit_leg(
        &mut self,
        payer: &Keypair,
        k: &Dg,
        nonce: u64,
        rcpt: Address,
        to: &Address,
        l1_slot: u64,
        tx_salt: &Dg,
        mode: u8,
        holder: Option<(&Keypair, &[u8])>,
    ) -> Result<(Address, Address, Address, u64), Option<u32>> {
        self.submit_leg_auth(
            payer,
            k,
            nonce,
            rcpt,
            to,
            l1_slot,
            tx_salt,
            mode,
            holder.map(|(kp, o)| (AccountMeta::new_readonly(kp.pubkey(), true), Some(kp), o)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn submit_leg_auth(
        &mut self,
        payer: &Keypair,
        k: &Dg,
        nonce: u64,
        rcpt: Address,
        to: &Address,
        l1_slot: u64,
        tx_salt: &Dg,
        mode: u8,
        auth: Option<(AccountMeta, Option<&Keypair>, &[u8])>,
    ) -> Result<(Address, Address, Address, u64), Option<u32>> {
        let (salt_sol, salt_tok) = self.next_salts();
        let me = payer.pubkey();
        let ps = self.prog_state_pda(k);
        let lv = self.leg_voucher_pda(k, nonce);
        let sol_rcpt = self.pda(&[ACCOUNT_SEED, me.as_ref(), &salt_sol.to_le_bytes()]);
        let sol_cnt = self.count_pda(bytes(k));
        let tok_rcpt = self.pda(&[ACCOUNT_SEED, me.as_ref(), &salt_tok.to_le_bytes()]);
        let tok_cnt = self.count_pda(&token_count_name(&H, k, MINT_ADDR.as_array()));

        let holder_brought = auth.as_ref().map(|(_, _, open)| [&[0u8][..], &INBOX.to_le_bytes(), *open].concat());
        let data = prog::leg_data(
            salt_sol,
            salt_tok,
            &pins(),
            k,
            to.as_array(),
            l1_slot,
            tx_salt,
            mode,
            self.vk_path.as_ref().map(|(i, s)| (*i, s)),
            holder_brought.as_deref(),
        );
        let mut accts = vec![
            signer(me),
            rw(ps),
            ro(rcpt),
            ro(self.vault),
            ro(SYSTEM),
            rw(lv),
            rw(sol_rcpt),
            rw(sol_cnt),
            rw(tok_rcpt),
            rw(tok_cnt),
        ];
        let mut extra = Vec::new();
        if let Some((meta, kp, _)) = auth {
            accts.push(meta);
            if let Some(hk) = kp {
                extra.push(hk);
            }
        }
        let cu = self.send_as(payer, PROGRAM, accts, data, &extra)?;
        Ok((lv, sol_rcpt, tok_rcpt, cu))
    }

    fn escape_sol(&mut self, receipt: Address, k: &Dg, nonce: u64, to: &Address) -> Sent {
        let id = sol_item_id(&H, k, nonce);
        let null = Address::find_program_address(&[v::ESCAPE_SEED, self.vault.as_ref(), &id], &VAULT_PROGRAM).0;
        let me = self.payer.pubkey();
        let accts = metas(&v::escape_frozen_sol_v3_accounts(*me.as_array(), *self.vault.as_array(), *receipt.as_array(), *null.as_array(), *to.as_array(), [0; 32]));
        self.send_as(&self.payer.insecure_clone(), VAULT_PROGRAM, accts, vec![v::OP_ESCAPE_FROZEN], &[])
    }

    fn escape_spl(&mut self, receipt: Address, k: &Dg, nonce: u64, to_ata: &Address) -> Sent {
        let id = tok_item_id(&H, k, nonce, MINT_ADDR.as_array());
        let null = Address::find_program_address(&[v::ESCAPE_SEED, self.vault.as_ref(), &id], &VAULT_PROGRAM).0;
        let me = self.payer.pubkey();
        let accts = metas(&v::escape_frozen_spl_v3_accounts(
            *me.as_array(),
            *self.vault.as_array(),
            *receipt.as_array(),
            *null.as_array(),
            *to_ata.as_array(),
            [0; 32],
            *self.reserve_ata.as_array(),
            *MINT_ADDR.as_array(),
            TOKEN,
        ));
        self.send_as(&self.payer.insecure_clone(), VAULT_PROGRAM, accts, vec![v::OP_ESCAPE_FROZEN], &[])
    }
}

#[test]
fn four_bound_records_leave_sol_and_bridged_spl_via_wired_decider() {
    let cfg = WiredConfig::for_k(10);
    let circuit = BoundLegCircuit::new(cfg);
    let key = WiredProverKey::new_with(&FastSha, circuit.fixture.circuit.clone()).unwrap();
    let asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);

    // Four distinct `boundKey` program accounts + one frozen Ed25519 ledger holder account:
    // 0: Order book maker, 1: Market hall depositor, 2: Contract without a bounty (Mode 1), 3: Sovereign agent, 4: Ed25519 holder.
    let specs: [(Dg, Dg, Dg, u64, u64, u64); 4] = [
        ([0x101, 1, 0, 0], [0x201, 1, 0, 0], [0x301, 1, 0, 0], 10, 4_000_000, 400_000),
        ([0x102, 2, 0, 0], [0x202, 2, 0, 0], [0x302, 2, 0, 0], 20, 3_000_000, 300_000),
        ([0x103, 3, 0, 0], [0x203, 3, 0, 0], [0x303, 3, 0, 0], 30, 2_500_000, 250_000),
        ([0x104, 4, 0, 0], [0x204, 4, 0, 0], [0x304, 4, 0, 0], 40, 2_000_000, 200_000),
    ];
    let contract_holder = Keypair::new_from_array([77; 32]);
    let holder_k: Dg = [0x909, 9, 9, 9];
    let holder_vk = short(digest50_framed(b"solana-squared.vk.signer/v1", &[contract_holder.pubkey().as_ref()]));

    let mut records = Vec::new();
    for (i, &(k, names, terms, nonce, sol, tok)) in specs.iter().enumerate() {
        let vk = bound_key(names, terms, asset);
        let cm0: Dg = [0xC0 + i as u64, 1, 2, 3];
        records.push([k, vk, [5, nonce, 0, 0], ZERO, cm0, [2, sol, asset, tok]]);
    }
    records.push([holder_k, holder_vk, [5, 0, 0, 0], ZERO, ZERO, [1, 1_000, 0, 0]]);

    // Start live first so we can verify LIVE cross-protocol refusal in `vault_node.so` `OP_SETTLE (3)`.
    let mut h = ProgHarness::new(&records, key.key_id, false);
    let l1_slot = 100 + WIND + 1;
    let leg_slot = SLOT + (l1_slot - 100);
    let to = Address::new_from_array([0xB1; 32]);
    let to_ata = Address::new_from_array([0xB2; 32]);
    h.svm.set_account(to, Account { lamports: 1_000_000, data: vec![], owner: SYSTEM, ..Account::default() }).unwrap();
    h.svm.set_account(to_ata, Account { lamports: 10_000_000, data: make_token_acct(&MINT_ADDR, &to, 0), owner: Address::new_from_array(TOKEN), ..Account::default() }).unwrap();

    // Prove a REAL `wired_decider.so` BoundLegStatement for Program 0 (Order Book Maker).
    let (k0, names0, terms0, nonce0, _sol0, _tok0) = specs[0];
    let vk0 = bound_key(names0, terms0, asset);
    let cm0: Dg = [0xC0, 1, 2, 3];
    let cm0_next: Dg = [0xD0, 1, 2, 3];
    let tx_salt0: Dg = [0x5A17, 0, 0, 1];
    let pay_sol0 = 1_500_000;
    let pay_tok0 = 150_000;
    let tx0 = direct_tx(&tx_salt0, &k0, to.as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, pay_sol0, pay_tok0);
    let stmt0 = BoundLegStatement {
        inst: *h.vault.as_array(),
        account: *bytes(&k0),
        vk: *bytes(&vk0),
        before: *bytes(&cm0),
        after: *bytes(&cm0_next),
        nonce: nonce0,
        tx: *bytes(&tx0),
        slot: leg_slot,
        pay_sol: pay_sol0,
        asset,
        pay_tok: pay_tok0,
    };
    let (live_wired_rcpt, crank_cus) = h.crank_real_wired_receipt(&circuit, &key, cfg, &stmt0);
    println!("wired_decider k=10 cranks: {crank_cus:?} CU");

    // Cross-protocol check on LIVE vault: `BoundLegStatement` receipt MUST be rejected by `vault_node.so` `OP_SETTLE (3)`!
    let outbox0 = Address::find_program_address(&[v::OUTBOX_V3_SEED, h.vault.as_ref(), &0u64.to_le_bytes()], &VAULT_PROGRAM).0;
    let settle_keys: [v::SettleKeyV3; 2] = [(*SETTLE_DECIDER.as_array(), SETTLE_KEY_ID), (*WIRED_DECIDER.as_array(), key.key_id)];
    let settle_pin = v::SettlePinV3::new(&H, h.vault.as_array(), &settle_keys, settle_keys[1]).unwrap();
    let me = h.payer.pubkey();
    let settle_err = h.send_as(
        &h.payer.insecure_clone(),
        VAULT_PROGRAM,
        metas(&v::settle_v3_accounts(*me.as_array(), *h.vault.as_array(), *live_wired_rcpt.as_array(), *outbox0.as_array(), [0; 32], *h.vault.as_array(), *h.vault.as_array())),
        settle_pin.encode(None),
        &[],
    );
    assert_eq!(settle_err, Err(Some(311)), "BoundLegStatement for k0 != v3StateRoot fails Clean.settle check 311");
    // Even if an adversary crafts a BoundLegStatement whose `account` equals `v3StateRoot` (passing check 311),
    // word 20 == word("SSQBLG01") MUST still fail Clean.settle check 312!
    let adv_rcpt = h.put_bound_receipt(&BoundLegStatement {
        account: h.root,
        ..stmt0
    });
    let adv_settle_err = h.send_as(
        &h.payer.insecure_clone(),
        VAULT_PROGRAM,
        metas(&v::settle_v3_accounts(*me.as_array(), *h.vault.as_array(), *adv_rcpt.as_array(), *outbox0.as_array(), [0; 32], *h.vault.as_array(), *h.vault.as_array())),
        settle_pin.encode(None),
        &[],
    );
    assert_eq!(adv_settle_err, Err(Some(312)), "BoundLegStatement with account==v3StateRoot must fail Clean.settle check 312 (SSQBLG01)");

    // Now freeze the vault past `wind_slots` and let ALL FOUR programs leave in both SOL and bridged SPL!
    h.svm.warp_to_slot(l1_slot);
    let labels = ["order_book_maker", "market_hall_depositor", "bounty_free_contract_mode1", "sovereign_agent"];
    let mut expected_sol = 1_000_000u64;
    let mut expected_tok = 0u64;

    for (i, &(k, names, terms, nonce, sol_held, tok_held)) in specs.iter().enumerate() {
        let (ps, init_cu) = h.init_program(i, &k, &names, &terms, true).expect("OP_PROGRAM_INIT");
        let st = ProgramState::from_bytes(&h.svm.get_account(&ps).unwrap().data).unwrap();
        assert_eq!((st.nonce, st.rem_sol, st.asset, st.rem_tok, st.mint, st.decimals), (nonce, sol_held, asset, tok_held, *MINT_ADDR.as_array(), u64::from(MINT_DECIMALS)));

        let vk = bound_key(names, terms, asset);
        let cm_pre: Dg = [0xC0 + i as u64, 1, 2, 3];
        let cm_post: Dg = [0xD0 + i as u64, 1, 2, 3];
        let tx_salt: Dg = [0x5A17, i as u64, 0, 1];
        let pay_sol = if i == 0 { pay_sol0 } else { 1_000_000 };
        let pay_tok = if i == 0 { pay_tok0 } else { 100_000 };
        let is_mode1 = i == 2;
        let tx = if is_mode1 {
            ledger_holder_tx(&tx_salt, &k, &holder_k)
        } else {
            direct_tx(&tx_salt, &k, to.as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, pay_sol, pay_tok)
        };
        let rcpt = if i == 0 {
            live_wired_rcpt
        } else {
            h.put_bound_receipt(&BoundLegStatement {
                inst: *h.vault.as_array(),
                account: *bytes(&k),
                vk: *bytes(&vk),
                before: *bytes(&cm_pre),
                after: *bytes(&cm_post),
                nonce,
                tx: *bytes(&tx),
                slot: leg_slot,
                pay_sol,
                asset,
                pay_tok,
            })
        };

        let holder_open = h.opened[4].clone();
        let holder_arg = if is_mode1 { Some((&contract_holder, holder_open.as_slice())) } else { None };
        let (lv, sol_rcpt, tok_rcpt, leg_cu) = h
            .submit_leg(&h.payer.insecure_clone(), &k, nonce, rcpt, &to, l1_slot, &tx_salt, u8::from(is_mode1), holder_arg)
            .expect("OP_PROGRAM_LEG");
        let voucher = LegVoucher::from_bytes(&h.svm.get_account(&lv).unwrap().data).unwrap();
        assert_eq!((voucher.to, voucher.pay_sol, voucher.pay_tok, voucher.mint), (*to.as_array(), pay_sol, pay_tok, *MINT_ADDR.as_array()));

        let esc_sol_cu = h.escape_sol(sol_rcpt, &k, nonce, &to).expect("OP_ESCAPE_FROZEN SOL");
        let esc_spl_cu = h.escape_spl(tok_rcpt, &k, nonce, &to_ata).expect("OP_ESCAPE_FROZEN SPL");
        expected_sol += pay_sol;
        expected_tok += pay_tok;
        assert_eq!(h.svm.get_balance(&to).unwrap(), expected_sol);
        assert_eq!(token_balance(&h.svm, &to_ata), expected_tok);
        println!("{}: INIT={init_cu} CU, LEG={leg_cu} CU, ESC_SOL={esc_sol_cu} CU, ESC_SPL={esc_spl_cu} CU", labels[i]);

        // Second try MUST be refused at every layer!
        let replay = h.submit_leg(&h.payer.insecure_clone(), &k, nonce, rcpt, &to, l1_slot, &tx_salt, u8::from(is_mode1), holder_arg);
        assert_eq!(replay, Err(Some(1731)), "replay leg must fail commitment check 1731");
        assert!(h.escape_sol(sol_rcpt, &k, nonce, &to).is_err(), "SOL nullifier must block second escape");
        assert!(h.escape_spl(tok_rcpt, &k, nonce, &to_ata).is_err(), "SPL nullifier must block second escape");

        // Crash-safe `OP_PROGRAM_RECEIPT (38)` re-emits SOL & SPL receipts, and vault STILL refuses second claim!
        if i == 0 {
            let (rs, rt) = h.next_salts();
            let re_sol = h.pda(&[ACCOUNT_SEED, me.as_ref(), &rs.to_le_bytes()]);
            let re_tok = h.pda(&[ACCOUNT_SEED, me.as_ref(), &rt.to_le_bytes()]);
            let re_cu_sol = h.send_as(&h.payer.insecure_clone(), PROGRAM, vec![signer(me), ro(lv), rw(re_sol), ro(h.vault), ro(SYSTEM)], prog::receipt_data(rs, &pins(), &k, nonce, false).to_vec(), &[]).expect("OP_PROGRAM_RECEIPT SOL");
            let re_cu_tok = h.send_as(&h.payer.insecure_clone(), PROGRAM, vec![signer(me), ro(lv), rw(re_tok), ro(h.vault), ro(SYSTEM)], prog::receipt_data(rt, &pins(), &k, nonce, true).to_vec(), &[]).expect("OP_PROGRAM_RECEIPT SPL");
            println!("OP_PROGRAM_RECEIPT: SOL={re_cu_sol} CU, SPL={re_cu_tok} CU");
            assert!(h.escape_sol(re_sol, &k, nonce, &to).is_err(), "re-emitted SOL receipt still blocked by SSQESCAP");
            assert!(h.escape_spl(re_tok, &k, nonce, &to_ata).is_err(), "re-emitted SPL receipt still blocked by SSQESCAP");
            // `OP_CLOSE (2)` reclaims receipt rent cleanly.
            h.send_as(&h.payer.insecure_clone(), PROGRAM, vec![signer(me), rw(re_sol), rw(me)], vec![item::CLOSE], &[]).expect("OP_CLOSE");
        }
    }
}

#[test]
fn cpmm_two_lps_zero_dust_turn_lease_slash_and_negative_controls() {
    let asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);
    let k: Dg = [0x777, 1, 2, 3];
    let names: Dg = [0x888, 1, 2, 3];
    let terms: Dg = [0x999, 1, 2, 3];
    let vk = bound_key(names, terms, asset);
    let cm0: Dg = [0xC1, 0, 0, 0];
    let cm1: Dg = [0xC2, 0, 0, 0];
    let cm2: Dg = [0xC3, 0, 0, 0];
    let (sol_pool, tok_pool) = (10_000_000u64, 1_000_000u64);
    let holder_kp = Keypair::new_from_array([88; 32]);
    let wrong_kp = Keypair::new_from_array([89; 32]);
    let holder_k: Dg = [0x910, 1, 2, 3];
    let holder_vk = short(digest50_framed(b"solana-squared.vk.signer/v1", &[holder_kp.pubkey().as_ref()]));

    let records = [
        [k, vk, [5, 0, 0, 0], ZERO, cm0, [2, sol_pool, asset, tok_pool]],
        [holder_k, holder_vk, [5, 0, 0, 0], ZERO, ZERO, [1, 100, 0, 0]],
    ];
    let mut h = ProgHarness::new(&records, [0x22; 32], true);
    let (ps, _) = h.init_program(0, &k, &names, &terms, true).unwrap();

    let alice = Keypair::new_from_array([51; 32]);
    let bob = Keypair::new_from_array([52; 32]);
    h.svm.airdrop(&alice.pubkey(), 1 << 34).unwrap();
    h.svm.airdrop(&bob.pubkey(), 1 << 34).unwrap();
    let alice_ata = Address::new_from_array([0xB3; 32]);
    let bob_ata = Address::new_from_array([0xB4; 32]);
    let tok_prog = Address::new_from_array(TOKEN);
    h.svm.set_account(alice_ata, Account { lamports: 10_000_000, data: make_token_acct(&MINT_ADDR, &alice.pubkey(), 0), owner: tok_prog, ..Account::default() }).unwrap();
    h.svm.set_account(bob_ata, Account { lamports: 10_000_000, data: make_token_acct(&MINT_ADDR, &bob.pubkey(), 0), owner: tok_prog, ..Account::default() }).unwrap();

    // 1. Turn lease (900 slots) & expired bond slashing to vault: Alice locks, Bob is refused while lock holds, then after expiry Bob slashes Alice's bond permanently into `vault`!
    let slot0 = 100 + WIND + 1;
    let lock_cu = h.send_as(&alice, PROGRAM, vec![signer(alice.pubkey()), rw(ps), rw(h.vault), ro(SYSTEM)], prog::lock_data(&k).to_vec(), &[]).expect("Alice lock");
    println!("OP_PROGRAM_LOCK={lock_cu} CU");
    let st_locked = ProgramState::from_bytes(&h.svm.get_account(&ps).unwrap().data).unwrap();
    assert_eq!((st_locked.lock_payer, st_locked.lock_until, st_locked.lock_bond), (*alice.pubkey().as_array(), slot0 + LEASE_SLOTS, LEASE_BOND));

    // Bob cannot steal lock before expiry (check 1716).
    let steal_err = h.send_as(&bob, PROGRAM, vec![signer(bob.pubkey()), rw(ps), rw(h.vault), ro(SYSTEM)], prog::lock_data(&k).to_vec(), &[]);
    assert_eq!(steal_err, Err(Some(1716)));

    // Bob cannot submit a leg while Alice holds the active lease (check 1726).
    let (s1, t1) = (sol_pool / 3, tok_pool / 3); // 3_333_333, 333_333
    let salt1: Dg = [1, 1, 1, 1];
    let tx1 = direct_tx(&salt1, &k, alice.pubkey().as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, s1, t1);
    let rcpt1 = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(),
        account: *bytes(&k),
        vk: *bytes(&vk),
        before: *bytes(&cm0),
        after: *bytes(&cm1),
        nonce: 0,
        tx: *bytes(&tx1),
        slot: SLOT + (slot0 - 100),
        pay_sol: s1,
        asset,
        pay_tok: t1,
    });
    assert_eq!(h.submit_leg(&bob, &k, 0, rcpt1, &alice.pubkey(), slot0, &salt1, MODE_DIRECT_EXIT, None), Err(Some(1726)));

    // Advance past Alice's 900-slot lease: Alice CANNOT immediately re-lock (check 1716)!
    let slot1 = slot0 + LEASE_SLOTS + 1;
    h.svm.warp_to_slot(slot1);
    let relock_err = h.send_as(&alice, PROGRAM, vec![signer(alice.pubkey()), rw(ps), rw(h.vault), ro(SYSTEM)], prog::lock_data(&k).to_vec(), &[]);
    assert_eq!(relock_err, Err(Some(1716)), "expired lock holder cannot immediately re-lock");
    // Bob takes lock: Alice's expired 10M bond is slashed permanently into `vault`, misses increments to 1, and Bob posts 20M (2x) bond!
    let vault_pre = h.svm.get_balance(&h.vault).unwrap();
    let bob_pre = h.svm.get_balance(&bob.pubkey()).unwrap();
    h.send_as(&bob, PROGRAM, vec![signer(bob.pubkey()), rw(ps), rw(h.vault), ro(SYSTEM)], prog::lock_data(&k).to_vec(), &[]).expect("Bob slashes expired lock");
    let vault_post = h.svm.get_balance(&h.vault).unwrap();
    let bob_post = h.svm.get_balance(&bob.pubkey()).unwrap();
    let st_bob = ProgramState::from_bytes(&h.svm.get_account(&ps).unwrap().data).unwrap();
    assert_eq!((st_bob.misses, st_bob.lock_bond), (1, LEASE_BOND * 2));
    assert_eq!(vault_post - vault_pre, LEASE_BOND, "expired bond must be slashed into vault (no ping-pong recovery)");
    assert!(bob_pre - bob_post >= LEASE_BOND * 2, "Bob must post full 2x escalated bond");

    // 2. Negative controls while Bob holds lease at slot1:
    let leg_slot1 = SLOT + (slot1 - 100);
    // 2a. SettleStatementV3 receipt rejected by OP_PROGRAM_LEG (check 1723).
    let fake_settle = Address::new_from_array([0xAA; 32]);
    let s_stmt = v::SettleStatementV3 {
        instance_id: *h.vault.as_array(),
        pre_root: h.root,
        post_root: [9; 32],
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: [0; 32],
        exits_count: 1,
        exits_sol_total: 100,
        proved_committee_root: [0; 32],
        consumed_inbox_chain: [0; 32],
        consumed_to: 0,
        l1_ref_slot: 100,
    };
    h.svm.set_account(fake_settle, Account { lamports: 10_000_000, data: s_stmt.to_verified_receipt(&h.bound_key_id, &[1; 32], &[2; 32], bob.pubkey().as_array()).to_vec(), owner: WIRED_DECIDER, ..Account::default() }).unwrap();
    assert_eq!(h.submit_leg(&bob, &k, 0, fake_settle, &bob.pubkey(), slot1, &salt1, MODE_DIRECT_EXIT, None), Err(Some(1723)));

    // 2b. Zero-noop (pay_sol == 0 && pay_tok == 0) rejected (check 1736).
    let tx_zero = direct_tx(&salt1, &k, bob.pubkey().as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, 0, 0);
    let rcpt_zero = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_zero), slot: leg_slot1, pay_sol: 0, asset, pay_tok: 0,
    });
    assert_eq!(h.submit_leg(&bob, &k, 0, rcpt_zero, &bob.pubkey(), slot1, &salt1, MODE_DIRECT_EXIT, None), Err(Some(1736)));

    // 2c. Overdraw rejected (check 1737).
    let tx_over = direct_tx(&salt1, &k, bob.pubkey().as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, sol_pool + 1, 0);
    let rcpt_over = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_over), slot: leg_slot1, pay_sol: sol_pool + 1, asset, pay_tok: 0,
    });
    assert_eq!(h.submit_leg(&bob, &k, 0, rcpt_over, &bob.pubkey(), slot1, &salt1, MODE_DIRECT_EXIT, None), Err(Some(1737)));

    // 2d. Wrong recipient `to` in Mode 0 rejected (check 1738).
    let rcpt_lp1 = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx1), slot: leg_slot1, pay_sol: s1, asset, pay_tok: t1,
    });
    assert_eq!(h.submit_leg(&bob, &k, 0, rcpt_lp1, &bob.pubkey(), slot1, &salt1, MODE_DIRECT_EXIT, None), Err(Some(1738)));

    // 2e. Wrong holder signer in Mode 1 rejected (check 1739).
    let tx_m1 = ledger_holder_tx(&salt1, &k, &holder_k);
    let rcpt_m1 = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_m1), slot: leg_slot1, pay_sol: s1, asset, pay_tok: t1,
    });
    let holder_open_1 = h.opened[1].clone();
    assert_eq!(h.submit_leg(&bob, &k, 0, rcpt_m1, &bob.pubkey(), slot1, &salt1, MODE_LEDGER_HOLDER, Some((&wrong_kp, holder_open_1.as_slice()))), Err(Some(1739)));

    // 3. LP 1 (1/3 share) leaves honestly; Bob's bond is refunded immediately!
    let (_, sol_r1, tok_r1, _) = h.submit_leg(&bob, &k, 0, rcpt_lp1, &alice.pubkey(), slot1, &salt1, MODE_DIRECT_EXIT, None).expect("LP 1 exit");
    let st_mid = ProgramState::from_bytes(&h.svm.get_account(&ps).unwrap().data).unwrap();
    assert_eq!((st_mid.nonce, st_mid.rem_sol, st_mid.rem_tok, st_mid.lock_bond), (1, sol_pool - s1, tok_pool - t1, 0));
    h.escape_sol(sol_r1, &k, 0, &alice.pubkey()).unwrap();
    h.escape_spl(tok_r1, &k, 0, &alice_ata).unwrap();

    // 4. LP 2 (remaining 2/3 share, last LP) leaves with exact remainder -> ZERO STRANDED DUST!
    let (s2, t2) = (sol_pool - s1, tok_pool - t1);
    let salt2: Dg = [2, 2, 2, 2];
    let tx2 = direct_tx(&salt2, &k, bob.pubkey().as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, s2, t2);
    let rcpt_lp2 = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm1), after: *bytes(&cm2),
        nonce: 1, tx: *bytes(&tx2), slot: leg_slot1, pay_sol: s2, asset, pay_tok: t2,
    });
    let (_, sol_r2, tok_r2, _) = h.submit_leg(&bob, &k, 1, rcpt_lp2, &bob.pubkey(), slot1, &salt2, MODE_DIRECT_EXIT, None).expect("LP 2 exit");
    let st_end = ProgramState::from_bytes(&h.svm.get_account(&ps).unwrap().data).unwrap();
    assert_eq!((st_end.nonce, st_end.rem_sol, st_end.rem_tok, st_end.paid_sol, st_end.paid_tok), (2, 0, 0, sol_pool, tok_pool));
    h.escape_sol(sol_r2, &k, 1, &bob.pubkey()).unwrap();
    h.escape_spl(tok_r2, &k, 1, &bob_ata).unwrap();
    assert_eq!(token_balance(&h.svm, &alice_ata) + token_balance(&h.svm, &bob_ata), tok_pool);

    // 5. Third try (even 1 lamport) refused with check 1737 (zero remaining)!
    let tx3 = direct_tx(&[3, 3, 3, 3], &k, bob.pubkey().as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, 1, 0);
    let rcpt3 = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k), vk: *bytes(&vk), before: *bytes(&cm2), after: *bytes(&[0xC4, 0, 0, 0]),
        nonce: 2, tx: *bytes(&tx3), slot: leg_slot1, pay_sol: 1, asset, pay_tok: 0,
    });
    assert_eq!(h.submit_leg(&bob, &k, 2, rcpt3, &bob.pubkey(), slot1, &[3, 3, 3, 3], MODE_DIRECT_EXIT, None), Err(Some(1737)));
}

#[test]
fn mode2_web_wallet_one_time_key_holder_leaves_program_and_bad_runs_refused() {
    let asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);
    let k: Dg = [0x616, 6, 1, 6];
    let names: Dg = [0x617, 6, 1, 7];
    let terms: Dg = [0x618, 6, 1, 8];
    let vk = bound_key(names, terms, asset);
    let cm0: Dg = [0xC6, 0, 0, 0];
    let cm1: Dg = [0xC7, 0, 0, 0];

    let ot_k: Dg = [0x920, 9, 2, 0];
    let to = Address::new_from_array([0xB8; 32]);
    let wrong_to = Address::new_from_array([0xB9; 32]);
    let to_ata = Address::new_from_array([0xBA; 32]);

    // Derive deterministic vault PDA matching `ProgHarness::new` (payer=[42;32], ns=[0x66;32]).
    let payer_pub = Keypair::new_from_array([42; 32]).pubkey();
    let vault_pda = Address::find_program_address(&[v::VAULT_SEED, payer_pub.as_ref(), &[0x66u8; 32]], &VAULT_PROGRAM).0;
    let msg = consent(vault_pda.as_array(), &ot_k, to.as_array());
    let (ot_vk, sig_salt, shown, path) = one_time(&msg, 2);

    let records = [
        [k, vk, [5, 0, 0, 0], ZERO, cm0, [2, 2_000_000, asset, 200_000]],
        [ot_k, ot_vk, [5, 0, 0, 0], ZERO, ZERO, [1, 500, 0, 0]],
    ];
    let mut h = ProgHarness::new(&records, [0x22; 32], true);
    assert_eq!(h.vault, vault_pda);
    h.svm.set_account(to, Account { lamports: 1_000_000, data: vec![], owner: SYSTEM, ..Account::default() }).unwrap();
    h.svm.set_account(to_ata, Account { lamports: 10_000_000, data: make_token_acct(&MINT_ADDR, &to, 0), owner: Address::new_from_array(TOKEN), ..Account::default() }).unwrap();
    let (_ps, _) = h.init_program(0, &k, &names, &terms, true).unwrap();

    let me = h.payer.pubkey();
    // 1. Open an unfinished Consent run (`rLeft > 0`) — MUST be rejected (check 1739).
    let unfinished = Address::find_program_address(&[b"SSQRUN01", h.vault.as_ref(), me.as_ref(), &10u64.to_le_bytes()], &PROGRAM).0;
    h.send_as(
        &h.payer.insecure_clone(),
        PROGRAM,
        vec![signer(me), rw(unfinished), ro(SYSTEM)],
        item::consent_data(10, h.vault.as_array(), &ot_k, &ot_vk, to.as_array(), sig_salt, 2),
        &[],
    ).unwrap();

    // 2. Finish a real Consent run (`rLeft == 0`) verifying the 128-chain one-time signature + 10-level path.
    let finished = Address::find_program_address(&[b"SSQRUN01", h.vault.as_ref(), me.as_ref(), &11u64.to_le_bytes()], &PROGRAM).0;
    h.send_as(
        &h.payer.insecure_clone(),
        PROGRAM,
        vec![signer(me), rw(finished), ro(SYSTEM)],
        item::consent_data(11, h.vault.as_array(), &ot_k, &ot_vk, to.as_array(), sig_salt, 2),
        &[],
    ).unwrap();
    for chunk in shown.chunks(64) {
        h.send_as(
            &h.payer.insecure_clone(),
            PROGRAM,
            vec![signer(me), rw(finished)],
            [&[item::CONSENT_ITEMS, SHOWN, chunk.len() as u8][..], &le(chunk.as_flattened())].concat(),
            &[],
        ).unwrap();
    }
    h.send_as(
        &h.payer.insecure_clone(),
        PROGRAM,
        vec![signer(me), rw(finished)],
        [&[item::CONSENT_ITEMS, KEY_PATH][..], &le(path.as_flattened())].concat(),
        &[],
    ).unwrap();

    let l1_slot = 100 + WIND + 1;
    let leg_slot = SLOT + (l1_slot - 100);
    let tx_salt: Dg = [0x77, 1, 2, 3];
    let tx = ledger_holder_tx(&tx_salt, &k, &ot_k);
    let (pay_sol, pay_tok) = (750_000, 75_000);
    let rcpt = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(),
        account: *bytes(&k),
        vk: *bytes(&vk),
        before: *bytes(&cm0),
        after: *bytes(&cm1),
        nonce: 0,
        tx: *bytes(&tx),
        slot: leg_slot,
        pay_sol,
        asset,
        pay_tok,
    });

    // Unfinished run MUST be rejected (check 1739).
    let open_ot = h.opened[1].clone();
    assert_eq!(
        h.submit_leg_auth(&h.payer.insecure_clone(), &k, 0, rcpt, &to, l1_slot, &tx_salt, MODE_LEDGER_ONE_TIME, Some((ro(unfinished), None, &open_ot))),
        Err(Some(1739)),
        "unfinished SSQRUN01 must be rejected"
    );
    // Finished run signed for `to` MUST be rejected if caller tries to redirect to `wrong_to` (check 1739).
    assert_eq!(
        h.submit_leg_auth(&h.payer.insecure_clone(), &k, 0, rcpt, &wrong_to, l1_slot, &tx_salt, MODE_LEDGER_ONE_TIME, Some((ro(finished), None, &open_ot))),
        Err(Some(1739)),
        "redirecting Mode 2 payout to wrong_to must be rejected"
    );
    // Finished run for `to` SUCCEEDS and pays both SOL and bridged SPL!
    let (_lv, sol_r, tok_r, leg_cu) = h
        .submit_leg_auth(&h.payer.insecure_clone(), &k, 0, rcpt, &to, l1_slot, &tx_salt, MODE_LEDGER_ONE_TIME, Some((ro(finished), None, &open_ot)))
        .expect("Mode 2 web-wallet one-time key exit");
    println!("mode2_one_time_key LEG={leg_cu} CU");
    h.escape_sol(sol_r, &k, 0, &to).expect("Mode 2 SOL escape");
    h.escape_spl(tok_r, &k, 0, &to_ata).expect("Mode 2 SPL escape");
    assert_eq!(h.svm.get_balance(&to).unwrap(), 1_000_000 + pay_sol);
    assert_eq!(token_balance(&h.svm, &to_ata), pay_tok);
    // Close the Consent run and reclaim its rent.
    h.send_as(&h.payer.insecure_clone(), PROGRAM, vec![signer(me), rw(finished)], vec![item::CONSENT_CLOSE], &[]).unwrap();
}

#[test]
fn non_l1_asset_sol_only_bare_token_holder_and_edge_refusals() {
    // Tests:
    // - P1a: asset == 0 (SOL-only boundKey program)
    // - P1b: non-L1 ledger asset == 2 (default ledger USD): init succeeds with mint=0, rem_tok=0;
    //        SOL leg pays cleanly while pay_tok > 0 is refused by check 1737
    // - P2: Mode 1 bare Solana holder with tag == 2 (holding SOL + token, zeros from byte 96)
    // - Direct v3VkHash (has_vk_path == 0), wrong pins refusal (1701), and wrong-account voucher in op 38 (1746)
    let k_sol: Dg = [0x81, 1, 0, 0];
    let k_usd: Dg = [0x82, 2, 0, 0];
    let names_sol: Dg = [0x91, 1, 0, 0];
    let terms_sol: Dg = [0x92, 1, 0, 0];
    let names_usd: Dg = [0x93, 2, 0, 0];
    let terms_usd: Dg = [0x94, 2, 0, 0];
    let ledger_usd: u64 = 2; // non-L1 asset (2 >> 48 != 0x351D)
    let vk_sol = bound_key(names_sol, terms_sol, 0);
    let vk_usd = bound_key(names_usd, terms_usd, ledger_usd);
    let cm0: Dg = [0xE1, 1, 2, 3];
    let cm1: Dg = [0xE2, 1, 2, 3];

    let bare_holder = Keypair::new_from_array([88; 32]);
    let bare_k = dg(bare_holder.pubkey().as_array());
    // Tag 2 bare Solana address holding SOL + a token (words 8..11 = [2, lamports, asset, tok_bal], zeros from byte 96).
    let bridged_asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);
    let records = [
        [k_sol, vk_sol, [5, 0, 0, 0], ZERO, cm0, [1, 2_000_000, 0, 0]],
        [k_usd, vk_usd, [5, 0, 0, 0], ZERO, cm0, [2, 3_000_000, ledger_usd, 500_000]],
        [bare_k, EMPTY_DATA, [2, 100_000, bridged_asset, 50_000], ZERO, ZERO, ZERO],
    ];
    // Exercise `has_vk_path = 0` (direct vault.v3VkHash == SSQVVK01).
    let mut h = ProgHarness::new_with_mode(&records, [0x44; 32], true, true);
    let me = h.payer.pubkey();
    let to = Address::new_from_array([0xB9; 32]);
    h.svm.set_account(to, Account { lamports: 1_000_000, data: vec![], owner: SYSTEM, ..Account::default() }).unwrap();

    // Wrong pins block MUST be refused by check 1704 (v3EscapeVkHash mismatch).
    let mut bad_pins = pins();
    bad_pins[0] ^= 1;
    assert_eq!(h.init_program_asset(0, &k_sol, &names_sol, &terms_sol, 0, false, &bad_pins), Err(Some(1704)));

    // P1a: asset == 0 program initializes & leaves SOL via direct v3VkHash (has_vk_path == 0) + Mode 1 bare tag-2 holder!
    let (ps_sol, _) = h.init_program_asset(0, &k_sol, &names_sol, &terms_sol, 0, false, &pins()).expect("init asset=0");
    let st_sol = ProgramState::from_bytes(&h.svm.get_account(&ps_sol).unwrap().data).unwrap();
    assert_eq!((st_sol.asset, st_sol.rem_sol, st_sol.rem_tok, st_sol.mint), (0, 2_000_000, 0, [0; 32]));

    let l1_slot = 100 + WIND + 1;
    let leg_slot = SLOT + (l1_slot - 100);
    let salt: Dg = [0xAA, 1, 2, 3];
    let tx_m1 = ledger_holder_tx(&salt, &k_sol, &bare_k);
    // pay_tok > 0 on asset == 0 refused (1736).
    let rcpt_bad_tok = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k_sol), vk: *bytes(&vk_sol), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_m1), slot: leg_slot, pay_sol: 500_000, asset: 0, pay_tok: 1,
    });
    let bare_open = h.opened[2].clone();
    assert_eq!(h.submit_leg(&h.payer.insecure_clone(), &k_sol, 0, rcpt_bad_tok, &to, l1_slot, &salt, MODE_LEDGER_HOLDER, Some((&bare_holder, &bare_open))), Err(Some(1736)));

    // Mode 1 bare tag-2 holder leaves 500_000 lamports cleanly with has_vk_path = 0!
    let rcpt_sol = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k_sol), vk: *bytes(&vk_sol), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_m1), slot: leg_slot, pay_sol: 500_000, asset: 0, pay_tok: 0,
    });
    let (lv_sol, sol_r, _, leg_cu) = h
        .submit_leg(&h.payer.insecure_clone(), &k_sol, 0, rcpt_sol, &to, l1_slot, &salt, MODE_LEDGER_HOLDER, Some((&bare_holder, &bare_open)))
        .expect("asset=0 + bare tag-2 Mode 1 + has_vk_path=0");
    println!("direct_vk_path=0 bare_tag2_mode1 LEG={leg_cu} CU");
    h.escape_sol(sol_r, &k_sol, 0, &to).expect("SOL escape");
    assert_eq!(h.svm.get_balance(&to).unwrap(), 1_500_000);

    // P1b: non-L1 ledger asset (USD = 2) initializes cleanly with mint=0, rem_tok=0; SOL leaves while pay_tok > 0 fails 1737!
    let (ps_usd, _) = h.init_program_asset(1, &k_usd, &names_usd, &terms_usd, ledger_usd, false, &pins()).expect("init non-L1 asset=2");
    let st_usd = ProgramState::from_bytes(&h.svm.get_account(&ps_usd).unwrap().data).unwrap();
    assert_eq!((st_usd.asset, st_usd.rem_sol, st_usd.rem_tok, st_usd.mint), (ledger_usd, 3_000_000, 0, [0; 32]));

    let tx_usd_tok = direct_tx(&salt, &k_usd, to.as_array(), &[0; 32], 0, 500_000, 100);
    let rcpt_usd_tok = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k_usd), vk: *bytes(&vk_usd), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_usd_tok), slot: leg_slot, pay_sol: 500_000, asset: ledger_usd, pay_tok: 100,
    });
    assert_eq!(h.submit_leg(&h.payer.insecure_clone(), &k_usd, 0, rcpt_usd_tok, &to, l1_slot, &salt, MODE_DIRECT_EXIT, None), Err(Some(1737)));

    let tx_usd_sol = direct_tx(&salt, &k_usd, to.as_array(), &[0; 32], 0, 700_000, 0);
    let rcpt_usd_sol = h.put_bound_receipt(&BoundLegStatement {
        inst: *h.vault.as_array(), account: *bytes(&k_usd), vk: *bytes(&vk_usd), before: *bytes(&cm0), after: *bytes(&cm1),
        nonce: 0, tx: *bytes(&tx_usd_sol), slot: leg_slot, pay_sol: 700_000, asset: ledger_usd, pay_tok: 0,
    });
    let (_, usd_sol_r, _, _) = h
        .submit_leg(&h.payer.insecure_clone(), &k_usd, 0, rcpt_usd_sol, &to, l1_slot, &salt, MODE_DIRECT_EXIT, None)
        .expect("non-L1 asset SOL-only leg");
    h.escape_sol(usd_sol_r, &k_usd, 0, &to).expect("non-L1 SOL escape");
    assert_eq!(h.svm.get_balance(&to).unwrap(), 2_200_000);

    // Voucher of another account (`lv_sol` for `k_sol`) passed to `OP_PROGRAM_RECEIPT` claiming `k_usd` MUST fail check 1746!
    let (rs, _) = h.next_salts();
    let dst = h.pda(&[ACCOUNT_SEED, me.as_ref(), &rs.to_le_bytes()]);
    assert_eq!(
        h.send_as(&h.payer.insecure_clone(), PROGRAM, vec![signer(me), ro(lv_sol), rw(dst), ro(h.vault), ro(SYSTEM)], prog::receipt_data(rs, &pins(), &k_usd, 0, false).to_vec(), &[]),
        Err(Some(1746)),
        "OP_PROGRAM_RECEIPT must reject voucher belonging to another account"
    );
}

#[test]
fn bound_leg_statement_roundtrip_and_domain_separation() {
    let st = BoundLegStatement {
        inst: [0x11; 32],
        account: [0x22; 32],
        vk: [0x33; 32],
        before: [0x44; 32],
        after: [0x55; 32],
        nonce: 7,
        tx: [0x66; 32],
        slot: 1234,
        pay_sol: 500_000,
        asset: mint_asset(&[0x77; 32], 6),
        pay_tok: 900_000,
    };
    let raw = st.to_bytes();
    assert_eq!(BoundLegStatement::from_bytes(&raw), Some(st));
    let lo = u32::from_le_bytes(raw[160..164].try_into().unwrap());
    let hi = u32::from_le_bytes(raw[164..168].try_into().unwrap());
    assert_ne!(hi, 0, "high half of SSQBLG01 must fail Clean.settle check 312");
    assert!(lo > 2048, "low half of SSQBLG01 must fail Clean.settle check 313");
    let mut bad_tag = raw;
    bad_tag[160] ^= 1;
    assert!(BoundLegStatement::from_bytes(&bad_tag).is_none());
    let mut bad_tail = raw;
    bad_tail[240] = 1;
    assert!(BoundLegStatement::from_bytes(&bad_tail).is_none());

    let k = [1u64, 2, 3, 4];
    let salt = [9u64, 8, 7, 6];
    let to_a = [0xAA; 32];
    let to_b = [0xBB; 32];
    let mint = [0xCC; 32];
    assert_ne!(direct_tx(&salt, &k, &to_a, &mint, 6, 100, 0), direct_tx(&salt, &k, &to_b, &mint, 6, 100, 0));
    assert_ne!(direct_tx(&salt, &k, &to_a, &mint, 6, 100, 0), direct_tx(&salt, &k, &to_a, &mint, 6, 0, 100));
    assert_ne!(direct_tx(&salt, &k, &to_a, &mint, 6, 100, 0), direct_tx(&salt, &k, &to_a, &mint, 6, 100, 200));
    assert_ne!(direct_tx(&salt, &k, &to_a, &mint, 6, 100, 0), ledger_holder_tx(&salt, &k, &[5, 6, 7, 8]));
    assert_ne!(sol_item_id(&H, &k, 0), tok_item_id(&H, &k, 0, &mint));
    assert_ne!(sol_item_id(&H, &k, 0), sol_item_id(&H, &k, 1));
    assert_eq!(mint_asset(&mint, 6) >> 48, 0x351D);
}


/// Negative LiteSVM guard matrix for `SolanaLift.Shown.EscapeProgram` — kills ALL 8 surviving S0
/// on-chain checks: N11 (`wind_slots` freeze check 1702), N12 (`regRoot` Merkle proof 1708),
/// N13 (`boundKey` 1705), N14 (receipt `status==CHECKED` 1721), N15 (`pDigest==v3VkHash` 1725),
/// N16 (`BoundLegStatement.inst` 1730), N17 (`BoundLegStatement.vk` 1731), N18 (`BoundLegStatement.slot` 1734).
#[test]
fn program_escape_refuses_live_vault_bad_mint_bad_key_and_forged_receipts() {
    let asset = mint_asset(MINT_ADDR.as_array(), MINT_DECIMALS);
    let names: Dg = [0x411, 1, 0, 0];
    let terms: Dg = [0x412, 2, 0, 0];
    let cm0: Dg = [0x413, 3, 0, 0];
    let cm1: Dg = [0x414, 4, 0, 0];
    let vk = bound_key(names, terms, asset);
    let k = home(&vk, &cm0, 0);
    let rec = [k, vk, [5, 0, 0, 0], ZERO, cm0, [2, 2_000_000, asset, 200_000]];
    let bound_key_id = [0x55u8; 32];

    // 1. Kills N11 (check 1702): live (unfrozen) vault MUST refuse `OP_PROGRAM_INIT`!
    {
        let mut live = ProgHarness::new(&[rec], bound_key_id, /*freeze_immediately=*/ false);
        assert_eq!(
            live.init_program(0, &k, &names, &terms, true),
            Err(Some(1702)),
            "live vault before wind_slots expiry MUST be refused (N11)"
        );
    }

    // Frozen harness for N12..N18 + positive control.
    let mut h = ProgHarness::new(&[rec], bound_key_id, /*freeze_immediately=*/ true);

    // 2. Kills N13 (check 1705): wrong `terms` so `boundKey(names, bad_terms, asset) != rec.vk`!
    let bad_terms: Dg = [0x999, 2, 0, 0];
    assert_eq!(
        h.init_program(0, &k, &names, &bad_terms, true),
        Err(Some(1705)),
        "forged boundKey(names, terms, asset) MUST be refused (N13)"
    );

    // 3. Kills N12 (check 1708): flip 1 bit in `reg_opening` Merkle sibling on bridged SPL init!
    {
        let orig_reg = h.reg_opening.clone();
        let last = h.reg_opening.len() - 1;
        h.reg_opening[last] ^= 0x01;
        let res_n12 = h.init_program(0, &k, &names, &terms, true);
        h.reg_opening = orig_reg;
        assert_eq!(
            res_n12,
            Err(Some(1708)),
            "corrupted bridged regRoot Merkle proof in EscapeProgram MUST be refused (N12)"
        );
    }

    // Positive control: honest `init_program` succeeds.
    h.init_program(0, &k, &names, &terms, true).expect("honest OP_PROGRAM_INIT must succeed");

    let slot0 = 100 + WIND + 1;
    let leg_slot0 = SLOT + (slot0 - 100);
    let to = Address::new_from_array([0xF5; 32]);
    let salt: Dg = [7, 7, 7, 7];
    let tx = direct_tx(&salt, &k, to.as_array(), MINT_ADDR.as_array(), MINT_DECIMALS, 500_000, 0);
    let good_stmt = BoundLegStatement {
        inst: *h.vault.as_array(),
        account: *bytes(&k),
        vk: *bytes(&vk),
        before: *bytes(&cm0),
        after: *bytes(&cm1),
        nonce: 0,
        tx: *bytes(&tx),
        slot: leg_slot0,
        pay_sol: 500_000,
        asset,
        pay_tok: 0,
    };

    // 4. Kills N14 (check 1721): receipt with `status = 1` (STAGED, not CHECKED=2) MUST be refused!
    {
        let rcpt_n14 = h.put_bound_receipt(&good_stmt);
        let mut acc = h.svm.get_account(&rcpt_n14).unwrap();
        acc.data[0..8].copy_from_slice(&1u64.to_le_bytes()); // status = 1 != 2
        h.svm.set_account(rcpt_n14, acc).unwrap();
        assert_eq!(
            h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_n14, &to, slot0, &salt, MODE_DIRECT_EXIT, None),
            Err(Some(1721)),
            "unverified receipt (status != CHECKED) MUST be refused (N14)"
        );
    }

    // 5. Kills N15 (check 1725): receipt carrying a bogus `key_id` so `pDigest != v3VkHash` MUST be refused!
    {
        let fake_key_id = [0x99u8; 32];
        let rcpt_n15 = Address::new_from_array([0xB5; 32]);
        let raw = good_stmt.to_verified_receipt(&fake_key_id, &[0x31; 32], &[0x32; 32], h.payer.pubkey().as_array()).to_vec();
        h.svm.set_account(rcpt_n15, Account { lamports: 10_000_000, data: raw, owner: WIRED_DECIDER, ..Account::default() }).unwrap();
        assert_eq!(
            h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_n15, &to, slot0, &salt, MODE_DIRECT_EXIT, None),
            Err(Some(1725)),
            "receipt with fake decider/vk digest MUST be refused (N15)"
        );
    }

    // 6. Kills N16 (check 1730): cross-vault replay (`stmt.inst != vault`) MUST be refused!
    {
        let mut other_vault = *h.vault.as_array();
        other_vault[0] ^= 0xFF;
        let rcpt_n16 = h.put_bound_receipt(&BoundLegStatement { inst: other_vault, ..good_stmt });
        assert_eq!(
            h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_n16, &to, slot0, &salt, MODE_DIRECT_EXIT, None),
            Err(Some(1730)),
            "cross-vault BoundLegStatement.inst replay MUST be refused (N16)"
        );
    }

    // 7. Kills N17 (check 1731): wrong program VK (`stmt.vk != psVk`) MUST be refused!
    {
        let mut other_vk = *bytes(&vk);
        other_vk[0] ^= 0xFF;
        let rcpt_n17 = h.put_bound_receipt(&BoundLegStatement { vk: other_vk, ..good_stmt });
        assert_eq!(
            h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_n17, &to, slot0, &salt, MODE_DIRECT_EXIT, None),
            Err(Some(1731)),
            "wrong program BoundLegStatement.vk MUST be refused (N17)"
        );
    }

    // 8. Kills N18 (check 1734): future/forged clock slot (`stmt.slot != frozenSlot + (l1_slot - since)`) MUST be refused!
    {
        let rcpt_n18 = h.put_bound_receipt(&BoundLegStatement { slot: leg_slot0 + 1, ..good_stmt });
        assert_eq!(
            h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_n18, &to, slot0, &salt, MODE_DIRECT_EXIT, None),
            Err(Some(1734)),
            "forged BoundLegStatement.slot MUST be refused (N18)"
        );
    }

    // 9. Positive control: honest `good_stmt` executes and emits receipt cleanly!
    let rcpt_ok = h.put_bound_receipt(&good_stmt);
    h.submit_leg(&h.payer.insecure_clone(), &k, 0, rcpt_ok, &to, slot0, &salt, MODE_DIRECT_EXIT, None)
        .expect("positive control honest leg must succeed");
}
