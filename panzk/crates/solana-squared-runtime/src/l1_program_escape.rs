// SPDX-License-Identifier: AGPL-3.0-or-later
//! Universal `boundKey` frozen-vault escape client (`OP_PROGRAM_INIT`, `OP_PROGRAM_LOCK`,
//! `OP_PROGRAM_LEG`, `OP_PROGRAM_RECEIPT`, and `OP_ESCAPE_FROZEN` for both native SOL and bridged SPL).

use dsig_solana_wire::claim_run::bytes;
use dsig_solana_wire::escape_item::program::{
    self as prog, BoundLegStatement, LEG_VOUCHER_SEED, LegVoucher, MODE_DIRECT_EXIT,
    MODE_LEDGER_HOLDER, MODE_LEDGER_ONE_TIME, PROGRAM_STATE_SEED, ProgramState, sol_item_id,
    tok_item_id, token_count_name,
};
use panzk_zkvm::solana_squared::step::Keys;

use super::*;

/// Transaction-binding authorization for [`VaultClient::escape_program`].
pub enum ProgramHolderAuth<'a> {
    /// Mode 0 (`DirectExit`): payout `(to, mint, dec, pay_sol, pay_tok)` is bound directly inside `tx`.
    Direct,
    /// Mode 1 (`LedgerHolder`): bare Solana key or Ed25519 ledger account holder signs the transaction.
    Signer { signer: &'a Keypair, holder_opening: &'a [u8] },
    /// Mode 2 (`LedgerOneTime`): web-wallet one-time key finishes an `SSQRUN01` Consent run on `escape_item.so`.
    OneTime { keys: &'a Keys, holder_key: Root, holder_opening: &'a [u8] },
}

/// Opening data needed to initialize `SSQEPRG0` (`OP_PROGRAM_INIT`) if not yet on-chain.
pub struct ProgramEscapeInit<'a> {
    pub opening: &'a [u8],
    pub names: Root,
    pub terms: Root,
    pub asset: u64,
    pub bridged: Option<(&'a Address, u8, &'a [u8])>,
}

/// Complete request for one universal `boundKey` frozen-vault leg escape.
pub struct ProgramEscapeLeg<'a> {
    pub key: Root,
    pub init: ProgramEscapeInit<'a>,
    pub bound_receipt: Pubkey,
    /// Optional leg nonce; when provided, crash recovery via `LegVoucher` works even if
    /// `bound_receipt` has already been closed.
    pub nonce: Option<u64>,
    pub to: Address,
    pub to_ata: Option<Address>,
    pub l1_slot: u64,
    pub tx_salt: Root,
    pub vk_path: Option<(u64, [[u8; 32]; 3])>,
    pub lock: bool,
    pub auth: ProgramHolderAuth<'a>,
}

/// Outcome of [`VaultClient::escape_program`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramEscapeResult {
    pub nonce: u64,
    pub pay_sol: u64,
    pub pay_tok: u64,
    pub paid_sol: bool,
    pub paid_tok: bool,
    pub compute_units: u64,
}

impl<R: L1Rpc> VaultClient<R> {
    /// Execute one universal `boundKey` program leg exit out of a frozen custody vault, paying
    /// native SOL and/or bridged SPL tokens with crash-safe recovery via `LegVoucher` (`SSQELEG0`).
    pub fn escape_program(&self, m: &NetworkManifest, req: &ProgramEscapeLeg<'_>) -> Result<ProgramEscapeResult, String> {
        let programs = &self.settings()?.programs;
        let pins = escape_pins(m)?;
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault is still settling: leave by an exit".into());
        }
        if programs.escape_circuit != pins.circuit_id() {
            return Err("this vault pins another escape_item configuration".into());
        }
        let pins = pins.to_bytes();
        let payer = self.payer()?;
        let me = payer.pubkey();
        let program = Pubkey::new_from_array(programs.verifier(true));
        let state = head.state;
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let send = |accounts, data, extra: &[&Keypair]| {
            let mut who = vec![payer];
            who.extend_from_slice(extra);
            self.send(&[Instruction { program_id: program, accounts, data }], &who, HEAVY_UNITS)
        };
        let close_pda = |pda: Pubkey| {
            if let Err(e) = send(vec![signer(payer), rw(pda), rw(me)], vec![item::CLOSE], &[]) {
                eprintln!("receipt rent remains at {pda} after close failed: {e}");
            }
        };
        let clear_stale_buffer = |salt: u64| -> Result<u64, String> {
            let buf = at(&[item::BUFFER_SEED, me.as_ref(), &salt.to_le_bytes()]);
            if self.account(&buf)?.is_some_and(|a| a.owner == program.to_bytes() && !a.data.is_empty()) {
                return send(vec![signer(payer), rw(buf), ro(SYSTEM)], item::buffer_data(salt, 0, 0, &[]), &[]);
            }
            Ok(0)
        };

        let mut total_cu = 0u64;
        let is_paid = |null: Pubkey| -> Result<bool, String> {
            Ok(self.account(&null)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP")))
        };

        // Helper: finish paying any unpaid SOL/SPL legs directly from an on-chain `LegVoucher`.
        // Works even if `bound_receipt` was already closed after `OP_PROGRAM_LEG`.
        let recover_voucher = |nonce: u64, voucher: &LegVoucher, total_cu: &mut u64| -> Result<ProgramEscapeResult, String> {
            if voucher.to != req.to {
                return Err("this program leg already settled for another recipient".into());
            }
            let lv = at(&[LEG_VOUCHER_SEED, &self.vault_address, &state, bytes(&req.key), &nonce.to_le_bytes()]);
            let sol_id = sol_item_id(&HostKeccak256, &req.key, nonce);
            let tok_id = tok_item_id(&HostKeccak256, &req.key, nonce, &voucher.mint);
            let sol_null = self.pda(&[b"SSQESCAP", &self.vault_address, &sol_id]);
            let tok_null = self.pda(&[b"SSQESCAP", &self.vault_address, &tok_id]);
            let salt_tag = HostKeccak256.keccak256_slices(&[
                b"SSQEPRGL",
                &self.vault_address,
                &state,
                bytes(&req.key),
                &nonce.to_le_bytes(),
            ]);
            let salt_sol = u64::from_le_bytes(salt_tag[0..8].try_into().unwrap());
            let salt_tok = u64::from_le_bytes(salt_tag[8..16].try_into().unwrap());

            let (mut paid_sol, mut paid_tok) = (false, false);
            if voucher.pay_sol > 0 && !is_paid(sol_null)? {
                let re_sol = at(&[item::ACCOUNT_SEED, me.as_ref(), &salt_sol.to_le_bytes()]);
                if self.account(&re_sol)?.is_none_or(|a| a.data.is_empty()) {
                    *total_cu += send(
                        vec![signer(payer), ro(lv), rw(re_sol), ro(self.vault()), ro(SYSTEM)],
                        prog::receipt_data(salt_sol, &pins, &req.key, nonce, false).to_vec(),
                        &[],
                    )?;
                }
                *total_cu += self.escape_frozen(re_sol.to_bytes(), None)?;
                close_pda(re_sol);
                paid_sol = true;
            }
            if voucher.pay_tok > 0 && !is_paid(tok_null)? {
                let re_tok = at(&[item::ACCOUNT_SEED, me.as_ref(), &salt_tok.to_le_bytes()]);
                if self.account(&re_tok)?.is_none_or(|a| a.data.is_empty()) {
                    *total_cu += send(
                        vec![signer(payer), ro(lv), rw(re_tok), ro(self.vault()), ro(SYSTEM)],
                        prog::receipt_data(salt_tok, &pins, &req.key, nonce, true).to_vec(),
                        &[],
                    )?;
                }
                *total_cu += self.escape_frozen(re_tok.to_bytes(), req.to_ata)?;
                close_pda(re_tok);
                paid_tok = true;
            }
            Ok(ProgramEscapeResult {
                nonce,
                pay_sol: voucher.pay_sol,
                pay_tok: voucher.pay_tok,
                paid_sol,
                paid_tok,
                compute_units: *total_cu,
            })
        };

        // 1. Fast crash-recovery check when caller supplies `req.nonce`: recover from `LegVoucher`
        // even if `bound_receipt` has already been closed.
        if let Some(nonce) = req.nonce {
            let lv = at(&[LEG_VOUCHER_SEED, &self.vault_address, &state, bytes(&req.key), &nonce.to_le_bytes()]);
            if let Some(lv_acct) = self.account(&lv)?.filter(|a| !a.data.is_empty()) {
                let voucher = LegVoucher::from_bytes(&lv_acct.data).ok_or("corrupt LegVoucher PDA")?;
                return recover_voucher(nonce, &voucher, &mut total_cu);
            }
        }

        // 2. Read & validate the finished `BoundLegStatement` receipt before submitting anything.
        let rcpt_acct = self.account(&req.bound_receipt)?.ok_or("bound-leg receipt account not found")?;
        if rcpt_acct.data.len() < dsig_solana_wire::bridge_vault::VERIFIED_RECEIPT_V3_MIN_LEN.max(392) {
            return Err("bound-leg receipt account is too short".into());
        }
        let stmt = BoundLegStatement::from_bytes(&rcpt_acct.data[136..392])
            .ok_or("bound-leg receipt does not carry a valid SSQBLG01 BoundLegStatement")?;
        if stmt.inst != self.vault_address || stmt.account != *bytes(&req.key) {
            return Err("bound-leg receipt names another vault or program account".into());
        }
        if let Some(want_nonce) = req.nonce
            && stmt.nonce != want_nonce
        {
            return Err(format!("bound-leg receipt nonce {} does not match requested nonce {want_nonce}", stmt.nonce));
        }

        // Check `LegVoucher` again using `stmt.nonce` when caller left `req.nonce` unset.
        let lv = at(&[LEG_VOUCHER_SEED, &self.vault_address, &state, bytes(&req.key), &stmt.nonce.to_le_bytes()]);
        if let Some(lv_acct) = self.account(&lv)?.filter(|a| !a.data.is_empty()) {
            let voucher = LegVoucher::from_bytes(&lv_acct.data).ok_or("corrupt LegVoucher PDA")?;
            return recover_voucher(stmt.nonce, &voucher, &mut total_cu);
        }

        let ps = at(&[PROGRAM_STATE_SEED, &self.vault_address, &state, bytes(&req.key)]);

        // 3. Initialize `ProgramState` (`SSQEPRG0`) if not yet on-chain.
        if self.account(&ps)?.is_none_or(|a| a.data.is_empty()) {
            let stream = prog::init_stream(
                req.init.opening,
                &req.init.names,
                &req.init.terms,
                req.init.asset,
                req.init.bridged,
            );
            let salt_buf = u64::from_le_bytes(
                HostKeccak256.keccak256_slices(&[b"SSQEPRGI", &self.vault_address, &state, bytes(&req.key)])[..8]
                    .try_into()
                    .unwrap(),
            );
            let do_init = |buf: Option<Pubkey>, brought: Vec<u8>| {
                let mut accts = vec![signer(payer), rw(ps), ro(self.vault()), ro(SYSTEM)];
                if let Some(b) = buf {
                    accts.push(ro(b));
                }
                send(accts, prog::init_data(head.consumed, &pins, &brought), &[])
            };
            total_cu += if stream.len() <= BELOW_INLINE {
                do_init(None, [&[0u8][..], &stream].concat())?
            } else {
                total_cu += clear_stale_buffer(salt_buf)?;
                self.with_escape_bytes(program, salt_buf, &stream, |b, part| do_init(Some(b), part))?
            };
        }

        let ps_raw = self.account(&ps)?.ok_or("ProgramState PDA missing after init")?;
        let st = ProgramState::from_bytes(&ps_raw.data).ok_or("corrupt ProgramState PDA")?;

        // 4. Validate statement & token parameters BEFORE locking or sending consent/leg.
        if stmt.before != st.cm || stmt.nonce != st.nonce {
            return Err(format!(
                "bound-leg receipt targets nonce {} / stale commitment; on-chain ProgramState is at nonce {}",
                stmt.nonce, st.nonce
            ));
        }
        if stmt.pay_tok > 0 && st.mint == [0; 32] {
            return Err("bound-leg receipt pays tokens, but ProgramState has no bridged mint".into());
        }
        let expected_slot = req
            .l1_slot
            .checked_sub(head.last_settle)
            .and_then(|d| st.frozen_slot.checked_add(d))
            .ok_or("l1_slot precedes vault last_settle")?;
        if stmt.slot != expected_slot {
            return Err(format!(
                "bound-leg receipt slot {} does not match frozen_slot + (l1_slot - last_settle) = {expected_slot}",
                stmt.slot
            ));
        }

        // 5. Optional bonded turn lease (`OP_PROGRAM_LOCK`), skipped if this payer already holds an active lease.
        let already_held = st.lock_payer == me.to_bytes() && st.lock_until > head.slot;
        if req.lock && !already_held {
            total_cu += send(
                vec![signer(payer), rw(ps), rw(self.vault()), ro(SYSTEM)],
                prog::lock_data(&req.key).to_vec(),
                &[],
            )?;
        }

        let salt_tag = HostKeccak256.keccak256_slices(&[
            b"SSQEPRGL",
            &self.vault_address,
            &state,
            bytes(&req.key),
            &stmt.nonce.to_le_bytes(),
        ]);
        let salt_sol = u64::from_le_bytes(salt_tag[0..8].try_into().unwrap());
        let salt_tok = u64::from_le_bytes(salt_tag[8..16].try_into().unwrap());
        let salt_ot = u64::from_le_bytes(salt_tag[16..24].try_into().unwrap());

        // 6. Mode 2 (`LedgerOneTime`): crash-safe `SSQRUN01` Consent run on `escape_item.so`.
        // If a prior interrupted run left the deterministic `run` PDA open, close it first;
        // and if any chunk upload fails, close `run` immediately on exit so retries always succeed.
        let mut consent_run: Option<Pubkey> = None;
        let close_consent = |run: Pubkey| {
            let _ = send(vec![signer(payer), rw(run)], vec![item::CONSENT_CLOSE], &[]);
        };
        let (mode, holder_stream, auth_meta, extra_signers): (u8, Option<Vec<u8>>, Option<AccountMeta>, Vec<&Keypair>) =
            match &req.auth {
                ProgramHolderAuth::Direct => (MODE_DIRECT_EXIT, None, None, vec![]),
                ProgramHolderAuth::Signer { signer: hk, holder_opening } => (
                    MODE_LEDGER_HOLDER,
                    Some([&head.consumed.to_le_bytes()[..], holder_opening].concat()),
                    Some(AccountMeta::new_readonly(hk.pubkey(), true)),
                    vec![*hk],
                ),
                ProgramHolderAuth::OneTime { keys, holder_key, holder_opening } => {
                    let run = at(&[ledger_run::RUN_SEED, &self.vault_address, me.as_ref(), &salt_ot.to_le_bytes()]);
                    if self.account(&run)?.is_some_and(|a| a.owner == program.to_bytes() && !a.data.is_empty()) {
                        total_cu += send(vec![signer(payer), rw(run)], vec![item::CONSENT_CLOSE], &[])?;
                    }
                    let msg = wind_out::consent(&self.vault_address, holder_key, &req.to);
                    let sig = keys.sign_last(&msg);
                    let le = |x: &[u64]| x.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
                    total_cu += send(
                        vec![signer(payer), rw(run), ro(SYSTEM)],
                        item::consent_data(salt_ot, &self.vault_address, holder_key, &keys.vk(), &req.to, sig.salt, keys.generation()),
                        &[],
                    )?;
                    consent_run = Some(run);
                    let upload: Result<u64, String> = (|| {
                        let mut cu = 0u64;
                        let chunks = sig.shown.chunks(CONSENT_SHOWN).map(|s| [&[ledger_run::SHOWN, s.len() as u8][..], &le(s.as_flattened())].concat());
                        for piece in chunks.chain([[&[ledger_run::KEY_PATH][..], &le(sig.path.as_flattened())].concat()]) {
                            cu += send(vec![signer(payer), rw(run)], [&[item::CONSENT_ITEMS][..], &piece].concat(), &[])?;
                        }
                        Ok(cu)
                    })();
                    match upload {
                        Ok(cu) => total_cu += cu,
                        Err(e) => {
                            close_consent(run);
                            return Err(e);
                        }
                    }
                    (
                        MODE_LEDGER_ONE_TIME,
                        Some([&head.consumed.to_le_bytes()[..], holder_opening].concat()),
                        Some(ro(run)),
                        vec![],
                    )
                }
            };

        let sol_rcpt = at(&[item::ACCOUNT_SEED, me.as_ref(), &salt_sol.to_le_bytes()]);
        let sol_cnt = at(&[item::COUNT_SEED, &self.vault_address, &state, bytes(&req.key)]);
        let tok_rcpt = at(&[item::ACCOUNT_SEED, me.as_ref(), &salt_tok.to_le_bytes()]);
        let tok_cnt = at(&[
            item::COUNT_SEED,
            &self.vault_address,
            &state,
            &token_count_name(&HostKeccak256, &req.key, &st.mint),
        ]);

        let vk_path_ref = req.vk_path.as_ref().map(|(i, s)| (*i, s));
        let submit_leg = |buf: Option<Pubkey>, holder_brought: Option<Vec<u8>>| {
            let mut accts = vec![
                signer(payer),
                rw(ps),
                ro(req.bound_receipt),
                ro(self.vault()),
                ro(SYSTEM),
                rw(lv),
                rw(sol_rcpt),
                rw(sol_cnt),
                rw(tok_rcpt),
                rw(tok_cnt),
            ];
            if let Some(m) = auth_meta.clone() {
                accts.push(m);
            }
            if let Some(b) = buf {
                accts.push(ro(b));
            }
            let data = prog::leg_data(
                salt_sol,
                salt_tok,
                &pins,
                &req.key,
                &req.to,
                req.l1_slot,
                &req.tx_salt,
                mode,
                vk_path_ref,
                holder_brought.as_deref(),
            );
            send(accts, data, &extra_signers)
        };

        let leg_res = match holder_stream {
            None => submit_leg(None, None),
            Some(stream) if stream.len() <= BELOW_INLINE => submit_leg(None, Some([&[0u8][..], &stream].concat())),
            Some(stream) => {
                let buf_salt = salt_ot.wrapping_add(1);
                if let Err(e) = clear_stale_buffer(buf_salt) {
                    if let Some(run) = consent_run {
                        close_consent(run);
                    }
                    return Err(e);
                }
                self.with_escape_bytes(program, buf_salt, &stream, |b, part| submit_leg(Some(b), Some(part)))
            }
        };
        if let Some(run) = consent_run {
            close_consent(run);
        }
        total_cu += leg_res?;

        // 7. Pay out SOL and/or bridged SPL from the vault and reclaim receipt rent.
        let (mut paid_sol, mut paid_tok) = (false, false);
        if stmt.pay_sol > 0 {
            total_cu += self.escape_frozen(sol_rcpt.to_bytes(), None)?;
            close_pda(sol_rcpt);
            paid_sol = true;
        }
        if stmt.pay_tok > 0 {
            total_cu += self.escape_frozen(tok_rcpt.to_bytes(), req.to_ata)?;
            close_pda(tok_rcpt);
            paid_tok = true;
        }

        Ok(ProgramEscapeResult {
            nonce: stmt.nonce,
            pay_sol: stmt.pay_sol,
            pay_tok: stmt.pay_tok,
            paid_sol,
            paid_tok,
            compute_units: total_cu,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
    use crate::config::BridgedMint;
    use crate::l1::clean::Kind;
    use crate::vault_program;
    use dsig_solana_wire::claim_run::{TOKEN, dg};
    use dsig_solana_wire::escape_item::program::{
        bound_key, direct_tx, ledger_holder_tx, mint_asset,
    };
    use panzk_zkvm::solana_squared::evidence::VkDesc;
    use panzk_zkvm::solana_squared::step::claims::vk_of;
    use panzk_zkvm::solana_squared::step::{Batch, Ledger, home_of, wide};
    use panzk_zkvm::solana_squared::{Account, VkAccount};

    const USDC: Address = [0x91; 32];
    const DECIMALS: u8 = 6;
    const PLAIN: Root = [1, 0, 0, 0];
    const ATA_PROGRAM: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

    fn holding(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
        let mut d = vec![0u8; 165];
        d[0..32].copy_from_slice(mint);
        d[32..64].copy_from_slice(owner);
        d[64..72].copy_from_slice(&amount.to_le_bytes());
        d[108] = 1;
        d
    }

    #[test]
    fn escape_program_modes_sol_spl_and_crash_recovery() {
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            bridged_mints: vec![BridgedMint::of(&USDC, DECIMALS)],
            pool: false,
            custody: true,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let m = &mut made.manifest;
        let (esc_circuit, esc_prog) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], esc_circuit, esc_prog);
        let p = p.clone();
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer_pk = l.payer().unwrap().pubkey().to_bytes();

        // Set up bridged USDC mint + funder ATA and enqueue SOL + USDC deposits into vault reserves.
        let mut mint = vec![0u8; 82];
        mint[36..44].copy_from_slice(&10_000_000u64.to_le_bytes());
        (mint[44], mint[45]) = (DECIMALS, 1);
        l.rpc.put(&USDC, &TOKEN, mint).unwrap();
        let ata_of = |owner: &Address| Pubkey::find_program_address(&[owner, &TOKEN, &USDC], &ATA_PROGRAM).0.to_bytes();
        let tok_bal = |owner: &Address| {
            let d = l.account(&ata_of(owner).into()).unwrap().unwrap().data;
            u64::from_le_bytes(d[64..72].try_into().unwrap())
        };
        l.rpc.put(&ata_of(&payer_pk), &TOKEN, holding(&USDC, &payer_pk, 10_000_000)).unwrap();

        let asset = mint_asset(&USDC, DECIMALS);
        let names: Root = [0xA1, 0xA2, 0xA3, 0xA4];
        let terms: Root = [0xB1, 0xB2, 0xB3, 0xB4];
        let prog_vk = bound_key(names, terms, asset);
        let cm0: Root = [0xC0, 1, 2, 3];
        let prog_key = home_of(&prog_vk, None, &cm0, 0);

        let ed_kp = Keypair::new_from_array([0x41; 32]);
        let ed_vk = vk_of(&VkDesc::Signer(ed_kp.pubkey().to_bytes()));
        let ed_key = home_of(&ed_vk, None, &PLAIN, 0);

        let ot_keys = Keys::new([0x42; 32]);
        let ot_key = home_of(&ot_keys.vk(), None, &PLAIN, 0);

        l.enqueue(Kind::Deposit, *bytes(&prog_key), 50_000_000, None, &[], None).unwrap();
        l.enqueue(Kind::Deposit, *bytes(&prog_key), 5_000_000, None, &[], Some((USDC, ata_of(&payer_pk)))).unwrap();

        // Build and settle the ledger state holding the single bridged registry entry + 3 accounts.
        let genesis = Ledger::genesis_of(
            vec![
                (prog_key, Account::Vk(VkAccount {
                    vk: wide(&prog_vk),
                    floor: None,
                    commitment: wide(&cm0),
                    nonce: 0,
                    port: vec![],
                })),
                (ed_key, Account::Vk(VkAccount {
                    vk: wide(&ed_vk),
                    floor: None,
                    commitment: wide(&PLAIN),
                    nonce: 0,
                    port: vec![],
                })),
                (ot_key, Account::Vk(VkAccount {
                    vk: wide(&ot_keys.vk()),
                    floor: None,
                    commitment: wide(&PLAIN),
                    nonce: 0,
                    port: vec![],
                })),
            ],
            &[],
            &[],
            &[(dg(&USDC), DECIMALS)],
        )
        .unwrap();
        let mut batch = Batch::new(m.step_chain().unwrap().instance(), &genesis);
        batch.deposit(prog_key, 50_000_000).unwrap();
        assert!(batch.tokens(prog_key, 5_000_000, dg(&payer_pk), dg(&USDC), DECIMALS).unwrap());
        let ledger = batch.ledger().clone();
        let h = l.head().unwrap();
        assert_eq!(ledger.inbox, h.total);
        let frame = l.frame_to_sign(&h, *bytes(&ledger.root()), &[], h.total, None).unwrap();
        l.rpc.put(&[0x82; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer_pk).to_vec()).unwrap();
        l.settle_receipt([0x82; 32], &frame).unwrap();

        // Freeze the vault past wind_slots.
        l.warp_slots(m.wind_slots + 1).unwrap();
        let prog_open = ledger.escape(&prog_key, SELF).unwrap().split_off(1);
        let ed_open = ledger.escape(&ed_key, SELF).unwrap().split_off(1);
        let ot_open = ledger.escape(&ot_key, SELF).unwrap().split_off(1);
        // Single bridged entry in `registry`: depth-1 tree has 32 empty-subtree siblings `E[0..32]`.
        let mut reg_open = Vec::with_capacity(8 + 32 * 32);
        reg_open.extend_from_slice(&1u64.to_le_bytes());
        let mut cur = [0u64; 4];
        for _ in 0..32 {
            reg_open.extend_from_slice(bytes(&cur));
            cur = ledger_run::compress(&cur, &cur);
        }
        let init = ProgramEscapeInit {
            opening: &prog_open,
            names,
            terms,
            asset,
            bridged: Some((&USDC, DECIMALS, &reg_open)),
        };

        let put_stmt = |tag: u8, stmt: &BoundLegStatement| -> Pubkey {
            let addr = [0xD0, tag, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
            l.rpc.put(&addr, &p.decider, stmt.to_verified_receipt(&p.batch_circuit, &[3; 32], &[4; 32], &payer_pk).to_vec()).unwrap();
            Pubkey::new_from_array(addr)
        };
        let head = l.head().unwrap();
        let slot = head.slot;
        let stmt_slot = ledger.slot + (slot - head.last_settle);
        let cm1: Root = [0xC1, 1, 2, 3];
        let cm2: Root = [0xC2, 1, 2, 3];
        let cm3: Root = [0xC3, 1, 2, 3];
        let cm4: Root = [0xC4, 1, 2, 3];

        // --- Leg 0: Mode 0 (DirectExit), paying BOTH native SOL (10M) and bridged USDC (1M) ---
        let to0: Address = [0xE0; 32];
        l.airdrop(&to0, 2_000_000).unwrap();
        l.rpc.put(&ata_of(&to0), &TOKEN, holding(&USDC, &to0, 0)).unwrap();
        let (sol0_pre, tok0_pre) = (l.balance(&to0).unwrap(), tok_bal(&to0));
        let salt0: Root = [10, 0, 0, 0];
        let tx0 = direct_tx(&salt0, &prog_key, &to0, &USDC, DECIMALS, 10_000_000, 1_000_000);
        let rcpt0 = put_stmt(0, &BoundLegStatement {
            inst: l.vault_address,
            account: *bytes(&prog_key),
            vk: *bytes(&prog_vk),
            before: *bytes(&cm0),
            after: *bytes(&cm1),
            tx: *bytes(&tx0),
            nonce: 0,
            slot: stmt_slot,
            pay_sol: 10_000_000,
            asset,
            pay_tok: 1_000_000,
        });
        let r0 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: init.opening, names, terms, asset, bridged: init.bridged },
            bound_receipt: rcpt0,
            nonce: Some(0),
            to: to0,
            to_ata: Some(ata_of(&to0)),
            l1_slot: slot,
            tx_salt: salt0,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::Direct,
        }).unwrap();
        assert_eq!((r0.nonce, r0.pay_sol, r0.pay_tok, r0.paid_sol, r0.paid_tok), (0, 10_000_000, 1_000_000, true, true));
        assert_eq!(l.balance(&to0).unwrap() - sol0_pre, 10_000_000);
        assert_eq!(tok_bal(&to0) - tok0_pre, 1_000_000);

        // --- Leg 1: Mode 1 (LedgerHolder Ed25519) with `lock: true` ---
        let to1: Address = [0xE1; 32];
        l.airdrop(&to1, 2_000_000).unwrap();
        let sol1_pre = l.balance(&to1).unwrap();
        let salt1: Root = [11, 0, 0, 0];
        let tx1 = ledger_holder_tx(&salt1, &prog_key, &ed_key);
        let rcpt1 = put_stmt(1, &BoundLegStatement {
            inst: l.vault_address,
            account: *bytes(&prog_key),
            vk: *bytes(&prog_vk),
            before: *bytes(&cm1),
            after: *bytes(&cm2),
            tx: *bytes(&tx1),
            nonce: 1,
            slot: stmt_slot,
            pay_sol: 7_000_000,
            asset,
            pay_tok: 0,
        });
        let r1 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: init.opening, names, terms, asset, bridged: init.bridged },
            bound_receipt: rcpt1,
            nonce: Some(1),
            to: to1,
            to_ata: None,
            l1_slot: slot,
            tx_salt: salt1,
            vk_path: None,
            lock: true,
            auth: ProgramHolderAuth::Signer { signer: &ed_kp, holder_opening: &ed_open },
        }).unwrap();
        assert_eq!((r1.nonce, r1.pay_sol, r1.paid_sol, r1.paid_tok), (1, 7_000_000, true, false));
        assert_eq!(l.balance(&to1).unwrap() - sol1_pre, 7_000_000);

        // --- Leg 2: Mode 2 (LedgerOneTime SSQRUN01) WITH S2 orphaned partial consent run recovery! ---
        let to2: Address = [0xE2; 32];
        l.airdrop(&to2, 2_000_000).unwrap();
        let sol2_pre = l.balance(&to2).unwrap();
        let salt2: Root = [12, 0, 0, 0];
        let tx2 = ledger_holder_tx(&salt2, &prog_key, &ot_key);
        let rcpt2 = put_stmt(2, &BoundLegStatement {
            inst: l.vault_address,
            account: *bytes(&prog_key),
            vk: *bytes(&prog_vk),
            before: *bytes(&cm2),
            after: *bytes(&cm3),
            tx: *bytes(&tx2),
            nonce: 2,
            slot: stmt_slot,
            pay_sol: 6_000_000,
            asset,
            pay_tok: 0,
        });
        // Plant an interrupted partial `SSQRUN01` Consent PDA at the exact deterministic `salt_ot`!
        let esc_id = Pubkey::new_from_array(l.settings().unwrap().programs.verifier(true));
        let st_root = l.head().unwrap().state;
        let salt_tag2 = HostKeccak256.keccak256_slices(&[b"SSQEPRGL", &l.vault_address, &st_root, bytes(&prog_key), &2u64.to_le_bytes()]);
        let salt_ot2 = u64::from_le_bytes(salt_tag2[16..24].try_into().unwrap());
        let orphan_run = Pubkey::find_program_address(&[ledger_run::RUN_SEED, &l.vault_address, &payer_pk, &salt_ot2.to_le_bytes()], &esc_id).0;
        let msg2 = wind_out::consent(&l.vault_address, &ot_key, &to2);
        let sig2 = ot_keys.sign_last(&msg2);
        let payer = l.payer().unwrap();
        l.send(
            &[Instruction {
                program_id: esc_id,
                accounts: vec![signer(payer), rw(orphan_run), ro(SYSTEM)],
                data: item::consent_data(salt_ot2, &l.vault_address, &ot_key, &ot_keys.vk(), &to2, sig2.salt, ot_keys.generation()),
            }],
            &[payer],
            HEAVY_UNITS,
        )
        .unwrap();
        assert!(l.account(&orphan_run).unwrap().is_some_and(|a| !a.data.is_empty()), "planted partial run must exist");
        // Calling `escape_program` MUST close the orphaned run, finish fresh consent, and pay!
        let r2 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: init.opening, names, terms, asset, bridged: init.bridged },
            bound_receipt: rcpt2,
            nonce: Some(2),
            to: to2,
            to_ata: None,
            l1_slot: slot,
            tx_salt: salt2,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::OneTime { keys: &ot_keys, holder_key: ot_key, holder_opening: &ot_open },
        }).unwrap();
        assert_eq!((r2.nonce, r2.pay_sol, r2.paid_sol), (2, 6_000_000, true));
        assert_eq!(l.balance(&to2).unwrap() - sol2_pre, 6_000_000);
        assert!(l.account(&orphan_run).unwrap().is_none_or(|a| a.data.is_empty()), "consent run must be closed after leg");

        // --- Leg 3: S3 crash recovery after OP_PROGRAM_LEG with `bound_receipt` CLOSED! ---
        let to3: Address = [0xE3; 32];
        l.airdrop(&to3, 2_000_000).unwrap();
        l.rpc.put(&ata_of(&to3), &TOKEN, holding(&USDC, &to3, 0)).unwrap();
        let (sol3_pre, tok3_pre) = (l.balance(&to3).unwrap(), tok_bal(&to3));
        let salt3: Root = [13, 0, 0, 0];
        let tx3 = direct_tx(&salt3, &prog_key, &to3, &USDC, DECIMALS, 4_000_000, 500_000);
        let rcpt3 = put_stmt(3, &BoundLegStatement {
            inst: l.vault_address,
            account: *bytes(&prog_key),
            vk: *bytes(&prog_vk),
            before: *bytes(&cm3),
            after: *bytes(&cm4),
            tx: *bytes(&tx3),
            nonce: 3,
            slot: stmt_slot,
            pay_sol: 4_000_000,
            asset,
            pay_tok: 500_000,
        });
        // Submit ONLY `OP_PROGRAM_LEG` directly (creating `LegVoucher` + receipts, without calling `escape_frozen`),
        // then close the receipts and wipe `bound_receipt` to simulate a mid-payout crash!
        let pins_b = escape_pins(m).unwrap().to_bytes();
        let ps_pda = Pubkey::find_program_address(&[PROGRAM_STATE_SEED, &l.vault_address, &st_root, bytes(&prog_key)], &esc_id).0;
        let lv3 = Pubkey::find_program_address(&[LEG_VOUCHER_SEED, &l.vault_address, &st_root, bytes(&prog_key), &3u64.to_le_bytes()], &esc_id).0;
        let sol_r3 = Pubkey::find_program_address(&[item::ACCOUNT_SEED, &payer_pk, &901u64.to_le_bytes()], &esc_id).0;
        let tok_r3 = Pubkey::find_program_address(&[item::ACCOUNT_SEED, &payer_pk, &902u64.to_le_bytes()], &esc_id).0;
        let sol_c3 = Pubkey::find_program_address(&[item::COUNT_SEED, &l.vault_address, &st_root, bytes(&prog_key)], &esc_id).0;
        let tok_c3 = Pubkey::find_program_address(&[item::COUNT_SEED, &l.vault_address, &st_root, &token_count_name(&HostKeccak256, &prog_key, &USDC)], &esc_id).0;
        l.send(
            &[Instruction {
                program_id: esc_id,
                accounts: vec![signer(payer), rw(ps_pda), ro(rcpt3), ro(l.vault()), ro(SYSTEM), rw(lv3), rw(sol_r3), rw(sol_c3), rw(tok_r3), rw(tok_c3)],
                data: prog::leg_data(901, 902, &pins_b, &prog_key, &to3, slot, &salt3, MODE_DIRECT_EXIT, None, None),
            }],
            &[payer],
            HEAVY_UNITS,
        )
        .unwrap();
        // Wipe `bound_receipt` completely so recovery MUST use `LegVoucher` alone!
        l.rpc.put(&rcpt3.to_bytes(), &[0; 32], vec![]).unwrap();
        let r3 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: init.opening, names, terms, asset, bridged: init.bridged },
            bound_receipt: rcpt3,
            nonce: Some(3),
            to: to3,
            to_ata: Some(ata_of(&to3)),
            l1_slot: slot,
            tx_salt: salt3,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::Direct,
        }).unwrap();
        assert_eq!((r3.nonce, r3.pay_sol, r3.pay_tok, r3.paid_sol, r3.paid_tok), (3, 4_000_000, 500_000, true, true));
        assert_eq!(l.balance(&to3).unwrap() - sol3_pre, 4_000_000);
        assert_eq!(tok_bal(&to3) - tok3_pre, 500_000);

        // Second call after payout pays nothing further (`paid_sol = false, paid_tok = false`).
        let r3_again = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: init.opening, names, terms, asset, bridged: init.bridged },
            bound_receipt: rcpt3,
            nonce: Some(3),
            to: to3,
            to_ata: Some(ata_of(&to3)),
            l1_slot: slot,
            tx_salt: salt3,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::Direct,
        }).unwrap();
        assert_eq!((r3_again.paid_sol, r3_again.paid_tok), (false, false));
        assert_eq!(l.balance(&to3).unwrap() - sol3_pre, 4_000_000);
        assert_eq!(tok_bal(&to3) - tok3_pre, 500_000);
    }

    /// Kills N24 (`recover_voucher` `voucher.to != req.to`) and N25 (`bound_receipt` `stmt.inst`/`stmt.account` check).
    #[test]
    fn escape_program_refuses_wrong_receipt_binding_and_mismatched_recovery_voucher_recipient() {
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            bridged_mints: vec![],
            pool: false,
            custody: true,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 4,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let m = &mut made.manifest;
        let (esc_circuit, esc_prog) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], esc_circuit, esc_prog);
        let p = p.clone();
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
        let payer_pk = l.payer().unwrap().pubkey().to_bytes();

        let names: Root = [0xA1, 0xA2, 0xA3, 0xA4];
        let terms: Root = [0xB1, 0xB2, 0xB3, 0xB4];
        let prog_vk = bound_key(names, terms, 0);
        let cm0: Root = [0xC0, 1, 2, 3];
        let cm1: Root = [0xC1, 1, 2, 3];
        let prog_key = home_of(&prog_vk, None, &cm0, 0);

        l.enqueue(Kind::Deposit, *bytes(&prog_key), 20_000_000, None, &[], None).unwrap();
        let genesis = Ledger::genesis_of(
            vec![(prog_key, Account::Vk(VkAccount { vk: wide(&prog_vk), floor: None, commitment: wide(&cm0), nonce: 0, port: vec![] }))],
            &[],
            &[],
            &[],
        )
        .unwrap();
        let mut batch = Batch::new(m.step_chain().unwrap().instance(), &genesis);
        batch.deposit(prog_key, 20_000_000).unwrap();
        let ledger = batch.ledger().clone();
        let h = l.head().unwrap();
        let frame = l.frame_to_sign(&h, *bytes(&ledger.root()), &[], h.total, None).unwrap();
        l.rpc.put(&[0x82; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer_pk).to_vec()).unwrap();
        l.settle_receipt([0x82; 32], &frame).unwrap();
        l.warp_slots(m.wind_slots + 1).unwrap();

        let prog_open = ledger.escape(&prog_key, SELF).unwrap().split_off(1);
        let head = l.head().unwrap();
        let slot = head.slot;
        let stmt_slot = ledger.slot + (slot - head.last_settle);
        let to0: Address = [0xE0; 32];
        let attacker: Address = [0xEE; 32];
        let salt0: Root = [10, 0, 0, 0];
        let tx0 = direct_tx(&salt0, &prog_key, &to0, &[0; 32], 0, 5_000_000, 0);

        // Kills N25: bound receipt with wrong `inst` MUST be refused client-side before sending tx!
        let mut wrong_inst = l.vault_address;
        wrong_inst[0] ^= 0x01;
        let bad_rcpt_addr = [0xD1; 32];
        let bad_stmt = BoundLegStatement {
            inst: wrong_inst,
            account: *bytes(&prog_key),
            vk: *bytes(&prog_vk),
            before: *bytes(&cm0),
            after: *bytes(&cm1),
            tx: *bytes(&tx0),
            nonce: 0,
            slot: stmt_slot,
            pay_sol: 5_000_000,
            asset: 0,
            pay_tok: 0,
        };
        l.rpc.put(&bad_rcpt_addr, &p.decider, bad_stmt.to_verified_receipt(&p.batch_circuit, &[3; 32], &[4; 32], &payer_pk).to_vec()).unwrap();
        let err_n25 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: &prog_open, names, terms, asset: 0, bridged: None },
            bound_receipt: Pubkey::new_from_array(bad_rcpt_addr),
            nonce: Some(0),
            to: to0,
            to_ata: None,
            l1_slot: slot,
            tx_salt: salt0,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::Direct,
        }).unwrap_err();
        assert!(err_n25.contains("another vault or program account"), "expected N25 refusal, got: {err_n25}");

        // Kills N24: pre-seed a LegVoucher PDA whose `voucher.to == attacker`, call `escape_program` with `req.to == to0`:
        let lv_pda = Pubkey::find_program_address(
            &[LEG_VOUCHER_SEED, &l.vault_address, bytes(&ledger.root()), bytes(&prog_key), &0u64.to_le_bytes()],
            &Pubkey::new_from_array(esc_prog),
        ).0;
        let mut lv_bytes = vec![0u8; dsig_solana_wire::escape_item::program::LEG_VOUCHER_LEN];
        lv_bytes[0..8].copy_from_slice(dsig_solana_wire::escape_item::program::LEG_TAG);
        lv_bytes[8..40].copy_from_slice(&attacker); // voucher.to != to0
        lv_bytes[40..48].copy_from_slice(&5_000_000u64.to_le_bytes()); // pay_sol
        l.rpc.put(&lv_pda.to_bytes(), &esc_prog, lv_bytes).unwrap();

        let good_rcpt_addr = [0xD2; 32];
        let good_stmt = BoundLegStatement { inst: l.vault_address, ..bad_stmt };
        l.rpc.put(&good_rcpt_addr, &p.decider, good_stmt.to_verified_receipt(&p.batch_circuit, &[3; 32], &[4; 32], &payer_pk).to_vec()).unwrap();
        let err_n24 = l.escape_program(m, &ProgramEscapeLeg {
            key: prog_key,
            init: ProgramEscapeInit { opening: &prog_open, names, terms, asset: 0, bridged: None },
            bound_receipt: Pubkey::new_from_array(good_rcpt_addr),
            nonce: Some(0),
            to: to0,
            to_ata: None,
            l1_slot: slot,
            tx_salt: salt0,
            vk_path: None,
            lock: false,
            auth: ProgramHolderAuth::Direct,
        }).unwrap_err();
        assert!(err_n24.contains("another recipient") || err_n24.contains("voucher"), "expected N24 refusal, got: {err_n24}");
    }

}
