// SPDX-License-Identifier: AGPL-3.0-or-later
//! External LastProof.inCalls and SSQBDEC1 transport. Only the verifier writes the receipt.
//! Proof bytes are staged directly in a verifier-owned account tagged with `STAGE_MAGIC`
//! (`"STAGEBUF"`, word 0 ≠ 0, ≠ 2, ≥ 256) via v1 transactions carrying 3,600-byte chunks
//! past the 64-byte header (`P_STATEMENT = 64`). Neither staging nor receipt belongs to the vault.

use super::*;
use super::settling::program::{CleanOp, clean as run_clean};
use dsig_solana_wire::semvm::last_proof::{CHECKED, P_STATEMENT, S_WORK};
use dsig_solana_wire::{field::Ext3, ssqbdec1, ssqbdec2};
use sha2::{Digest as _, Sha256};
use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};

/// Word-0 tag of a verifier-owned staging buffer (`"STAGEBUF"` LE; outside `0..255`).
const STAGE_MAGIC: [u8; 8] = 0x5354_4147_4542_5546u64.to_le_bytes();
const STAGE_HEADER: usize = 40; // [0..8) STAGE_MAGIC, [8..40) opener pubkey
const OP_STAGE_OPEN: u8 = 250;
const OP_STAGE_WRITE: u8 = 251;
const OP_STAGE_CLOSE: u8 = 252;
// Direct verifier-owned staging uses v1 Solana transactions (up to 4,096 B),
// carrying 3,600 B of proof payload per packet instead of BPFLoaderUpgradeab1e's
// 900 B legacy-decoded writes.
const WRITE_SIZE: usize = CHUNK;
const SMALL_WRITE: usize = 900;

const DECIDER_STATE: usize = vault::VERIFIED_RECEIPT_V3_MIN_LEN;
const _: () = assert!(ssqbdec1::PROOF_PREFIX == P_STATEMENT);

fn sha256(bytes: &[u8]) -> Address {
    Sha256::digest(bytes).into()
}

fn proof_accounts(
    payer: &Pubkey,
    verifier: &Pubkey,
    digest: &Address,
) -> Result<(String, String, Pubkey, Pubkey), String> {
    // Keep staging buffer and receipt seeds disjoint since both are owned by `verifier`:
    // `state_seed` is 32 hex chars; `buf_seed` is 31 chars starting with non-hex `'s'`.
    let state_seed = hex::encode(&digest[..16]);
    let buf_seed = format!("s{}", hex::encode(&digest[..15]));
    let at = |seed: &str| {
        Pubkey::create_with_seed(payer, seed, verifier).map_err(|e| format!("proof account: {e:?}"))
    };
    let (buffer, state) = (at(&buf_seed)?, at(&state_seed)?);
    Ok((buf_seed, state_seed, buffer, state))
}

fn stage_open_ix(verifier: Pubkey, buffer: Pubkey, payer: &Keypair) -> Instruction {
    Instruction {
        program_id: verifier,
        accounts: vec![AccountMeta::new_readonly(payer.pubkey(), true), rw(buffer)],
        data: vec![OP_STAGE_OPEN],
    }
}

fn stage_write_ix(
    verifier: Pubkey,
    buffer: Pubkey,
    payer: &Keypair,
    offset: u32,
    piece: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(5 + piece.len());
    data.push(OP_STAGE_WRITE);
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(piece);
    Instruction {
        program_id: verifier,
        accounts: vec![AccountMeta::new_readonly(payer.pubkey(), true), rw(buffer)],
        data,
    }
}

fn stage_close_ix(verifier: Pubkey, buffer: Pubkey, payer: &Keypair) -> Instruction {
    Instruction {
        program_id: verifier,
        accounts: vec![
            AccountMeta::new_readonly(payer.pubkey(), true),
            rw(buffer),
            rw(payer.pubkey()),
        ],
        data: vec![OP_STAGE_CLOSE],
    }
}

enum ExternalAction<'a> {
    Crank,
    Verify,
    Settle(&'a clean::Frame, Option<clean::Head>),
}

struct Progress {
    receipt: Address,
    checked: bool,
    settlement_units: u64,
}

fn check_proof_buffer(
    b: &L1Account,
    verifier: &Pubkey,
    payer: &Pubkey,
    len: usize,
) -> Result<(), String> {
    if b.owner != verifier.to_bytes()
        || b.data.len() != P_STATEMENT + len
        || b.data[..8] != STAGE_MAGIC
        || b.data[8..STAGE_HEADER] != payer.to_bytes()
    {
        return Err("wrong proof buffer".into());
    }
    Ok(())
}

fn proof_windows<'a>(
    bytes: &'a [u8],
    held: Option<&[u8]>,
    chunk: usize,
) -> impl Iterator<Item = Vec<(usize, &'a [u8])>> {
    let mut missing = bytes
        .chunks(chunk)
        .enumerate()
        .filter_map(move |(i, piece)| {
            let offset = P_STATEMENT + i * chunk;
            let found = held.is_some_and(|b| b[offset..offset + piece.len()] == *piece);
            (!found).then_some((offset, piece))
        });
    std::iter::from_fn(move || {
        let window: Vec<_> = missing.by_ref().take(PIECES_AT_ONCE).collect();
        (!window.is_empty()).then_some(window)
    })
}

impl<R: L1Rpc> VaultClient<R> {
    fn write_proof_windows(
        &self,
        verifier: Pubkey,
        buffer: Pubkey,
        payer: &Keypair,
        bytes: &[u8],
        held: Option<&L1Account>,
    ) -> Result<(), String> {
        // Staging writes at disjoint offsets commute. Wait for every window
        // before starting another one or calling the verifier.
        let mut chunk = WRITE_SIZE;
        let mut recovered = None;
        'upload: loop {
            let previous = recovered.take();
            let have = previous.as_ref().or(held).map(|a| a.data.as_slice());
            for mut window in proof_windows(bytes, have, chunk) {
                for attempt in 0.. {
                    let hash = self.rpc.latest_blockhash()?;
                    let txs = window
                        .iter()
                        .map(|&(offset, piece)| {
                            let rel = u32::try_from(offset - P_STATEMENT)
                                .map_err(|_| "staging offset overflow".to_string())?;
                            let write = stage_write_ix(verifier, buffer, payer, rel, piece);
                            signed_tx(&[write], &[payer], CALL_UNITS, hash)
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    match self.rpc.submit_all(&txs, Until::Confirmed) {
                        Ok(_) => break,
                        Err(Unlanded::Refused(why) | Unlanded::Unanswered(why))
                            if chunk == WRITE_SIZE && super::slab::packet_refused(&why)
                                && txs.iter().any(|tx| matches!(tx.message, VersionedMessage::V1(_))) =>
                        {
                            // Any subset of this window can already be on chain.
                            let current = self.account(&buffer)?.ok_or("proof buffer disappeared")?;
                            check_proof_buffer(&current, &verifier, &payer.pubkey(), bytes.len())?;
                            recovered = Some(current);
                            chunk = SMALL_WRITE;
                            continue 'upload;
                        }
                        Err(Unlanded::Unanswered(_) | Unlanded::Expired(_)) if attempt < STANDS => {
                            // Any subset can have landed, including the last
                            // piece. Never infer a prefix from a single offset.
                            let b = self.account(&buffer)?.ok_or("proof buffer disappeared")?;
                            check_proof_buffer(&b, &verifier, &payer.pubkey(), bytes.len())?;
                            window.retain(|&(offset, piece)| {
                                b.data[offset..offset + piece.len()] != *piece
                            });
                            if window.is_empty() {
                                break;
                            }
                        }
                        Err(e) => return Err(format!("writing proof at {}: {e}", window[0].0)),
                    }
                }
            }
            break;
        }
        Ok(())
    }

    /// Prove the exact 32 public words selected before staging. The caller
    /// supplies the registered matrices and a satisfying private assignment.
    pub fn prove_decider_settlement(
        &self,
        frame: &clean::Frame,
        circuit: &ssqbdec1::Circuit,
        witness: &[Ext3; 32],
    ) -> Result<Vec<u8>, String> {
        if frame.statement.instance_id != self.vault_address {
            return Err("settlement is for another vault".into());
        }
        let pin = self.settings()?.programs.batch_circuit;
        crate::vault_program::check_circuit_id(&pin)?;
        circuit
            .prove(sha256, pin, &frame.bytes(), witness)
            .map_err(|e| format!("SSQBDEC1 settlement: {e:?}"))
    }

    /// Prove the exact 32 public words under a sparse-wired `SSQBWIR1` (`10 <= k <= 18`) circuit.
    pub fn prove_wired_decider_settlement(
        &self,
        frame: &clean::Frame,
        key: &ssqbdec2::WiredProverKey,
        witness: &[Ext3],
    ) -> Result<Vec<u8>, String> {
        if frame.statement.instance_id != self.vault_address {
            return Err("settlement is for another vault".into());
        }
        let pin = self.settings()?.programs.batch_circuit;
        crate::vault_program::check_circuit_id(&pin)?;
        if key.key_id != pin {
            return Err("SSQBWIR1 prover key does not match vault batch_circuit pin".into());
        }
        key.prove(sha256, &frame.bytes(), witness)
            .map_err(|e| format!("SSQBWIR1 settlement: {e:?}"))
    }

    /// Escape has its own circuit pin and a zero-padded public frame.
    pub fn prove_decider_escape(
        &self,
        statement: &vault::EscapeStatementV3,
        circuit: &ssqbdec1::Circuit,
        witness: &[Ext3; 32],
    ) -> Result<Vec<u8>, String> {
        if statement.instance_id != self.vault_address {
            return Err("escape is for another vault".into());
        }
        let pin = self.settings()?.programs.escape_circuit;
        crate::vault_program::check_circuit_id(&pin)?;
        circuit
            .prove(sha256, pin, &statement.to_bytes(), witness)
            .map_err(|e| format!("SSQBDEC1 escape: {e:?}"))
    }

    /// Upload missing bytes and run at most one `SSQBWIR1` sparse-wired decider crank.
    pub fn crank_wired_decider(&self, bytes: &[u8], escape: bool) -> Result<(Address, bool), String> {
        let ok = bytes.len() >= ssqbdec2::OFF_CFG + 16
            && ssqbdec2::WiredConfig::from_bytes(&bytes[ssqbdec2::OFF_CFG..ssqbdec2::OFF_CFG + 16])
                .is_some_and(|c| c.ok() && bytes.len() == c.payload_bytes());
        if !ok {
            return Err("wrong SSQBWIR1 proof header or length".into());
        }
        self.drive_external(bytes, DECIDER_STATE, escape, ExternalAction::Crank, None)
            .map(|p| (p.receipt, p.checked))
    }

    /// Upload missing bytes and run at most one SSQBDEC1 crank. Only a true
    /// result denotes a receipt. Resume with the same proof or close the
    /// in-flight state and its buffer with `cancel_decider`.
    pub fn crank_decider(&self, bytes: &[u8], escape: bool) -> Result<(Address, bool), String> {
        if bytes.len() != ssqbdec1::PAYLOAD {
            return Err("wrong SSQBDEC1 proof length".into());
        }
        self.drive_external(bytes, DECIDER_STATE, escape, ExternalAction::Crank, None)
            .map(|p| (p.receipt, p.checked))
    }

    /// Verify a statement and its proof. The program and circuit are taken from
    /// the manifest. Pass 448 for SSQBDEC1 or the state size from the LastProof
    /// plan. A retry resumes from the authenticated on-chain phase. The checked
    /// receipt stays open until the caller consumes and closes it.
    pub fn verify_external(
        &self,
        bytes: &[u8],
        state_size: usize,
        escape: bool,
    ) -> Result<Address, String> {
        self.drive_external(bytes, state_size, escape, ExternalAction::Verify, None)
            .map(|p| p.receipt)
    }

    /// Verify a batch using the exact program and circuit selected by the prover.
    pub fn verify_batch_with(
        &self, bytes: &[u8], state_size: usize, pair: vault::SettleKeyV3,
    ) -> Result<Address, String> {
        self.drive_external(bytes, state_size, false, ExternalAction::Verify, Some(pair))
            .map(|p| p.receipt)
    }

    fn drive_external(
        &self,
        bytes: &[u8],
        state_size: usize,
        escape: bool,
        action: ExternalAction<'_>,
        pair: Option<vault::SettleKeyV3>,
    ) -> Result<Progress, String> {
        let p = &self.settings()?.programs;
        let (program, circuit) = match pair {
            Some(key) => {
                p.validate_batch_keys()?;
                if escape || !p.batch_keys().any(|candidate| candidate == key) {
                    return Err("unapproved batch verifier or circuit".into());
                }
                key
            }
            None if escape => (p.verifier(true), p.escape_circuit),
            None => (p.decider, p.batch_circuit),
        };
        crate::vault_program::check_circuit_id(&circuit)?;
        let verifier = Pubkey::new_from_array(program);
        let payer = self.payer()?;
        let me = payer.pubkey();
        let decider = state_size == DECIDER_STATE && bytes.len() == ssqbdec1::PAYLOAD;
        let wired_cfg = (state_size == DECIDER_STATE && bytes.len() >= ssqbdec2::OFF_CFG + 16)
            .then(|| {
                ssqbdec2::WiredConfig::from_bytes(&bytes[ssqbdec2::OFF_CFG..ssqbdec2::OFF_CFG + 16])
            })
            .flatten()
            .filter(|c| c.ok() && bytes.len() == c.payload_bytes());
        let is_decider_like = decider || wired_cfg.is_some();
        if bytes.len() <= S_WORK - 136
            || bytes[..32] != self.vault_address
            || (!is_decider_like && bytes[256..312] != [0; 56])
            || !(S_WORK..=10 << 20).contains(&state_size)
            || bytes.len() > (10 << 20) - P_STATEMENT
        {
            return Err("invalid statement, proof or verifier size".into());
        }
        // Keep staging addresses specific to every byte, including a damaged
        // opening. Both deciders commit to query batches via their header.
        let full = sha256(bytes);
        let digest = if let Some(cfg) = wired_cfg {
            sha256(&bytes[..cfg.header_bytes()])
        } else if decider {
            sha256(&bytes[..ssqbdec1::HEADER])
        } else {
            full
        };
        let (buf_seed, state_seed, buffer, state) = proof_accounts(&me, &verifier, &full)?;
        let make = |key: &Pubkey, seed: &str, owner: &Pubkey, len: usize| -> Result<Vec<Instruction>, String> {
            let missing = self
                .rpc
                .rent_exempt_minimum(len)?
                .saturating_sub(self.balance(key.as_array())?);
            Ok(vec![
                transfer(&me, key, missing),
                allocate_with_seed(key, &me, seed, len as u64, owner),
                assign_with_seed(key, &me, seed, owner),
            ])
        };
        let step = |first| -> Result<u8, String> {
            let Some(s) = self.account(&state)?.filter(|a| a.owner == verifier.to_bytes()) else {
                return if first {
                    Ok(0)
                } else {
                    Err("verifier state disappeared".into())
                };
            };
            let d = s.data;
            if d.len() != state_size
                || d[8..40] != circuit
                || d[40..72] != buffer.to_bytes()
                || d[72..104] != digest[..]
                || d[104..136] != me.to_bytes()
            {
                return Err("verifier state belongs to another proof or circuit".into());
            }
            let next = u64_at(&d, 0)?;
            if (decider || next == CHECKED) && d[136..392] != bytes[..256] {
                return Err("verifier returned another statement".into());
            }
            if next == CHECKED && d[392..448] != [0; 56] {
                return Err("verifier returned a nonzero receipt guard".into());
            }
            if decider && !matches!(next, CHECKED | 3..=5) {
                return Err("invalid SSQBDEC1 phase".into());
            }
            u8::try_from(next).map_err(|_| "invalid verifier phase".into())
        };
        let stage = || -> Result<(), String> {
            let held = self
                .account(&buffer)?
                .filter(|a| a.owner == verifier.to_bytes());
            if let Some(b) = &held {
                check_proof_buffer(b, &verifier, &me, bytes.len())?;
            } else {
                let mut init = make(&buffer, &buf_seed, &verifier, P_STATEMENT + bytes.len())?;
                init.push(stage_open_ix(verifier, buffer, payer));
                self.send(&init, &[payer], HEAVY_UNITS)?;
            }
            self.write_proof_windows(verifier, buffer, payer, bytes, held.as_ref())
        };
        let verify = |mut next: u8, one_crank: bool| -> Result<bool, Unlanded> {
            for _ in 0..=u8::MAX {
                let mut all = vec![];
                let mut accounts = vec![ro(buffer), rw(state)];
                if next == 0 {
                    all = make(&state, &state_seed, &verifier, state_size).map_err(Unlanded::Unanswered)?;
                    accounts.push(AccountMeta::new_readonly(me, true));
                }
                // LastProof stores the next instruction byte. SSQBDEC1 and SSQBWIR1 use
                // one continuation opcode (3) for every query crank after phase 0 (1).
                let call = match (is_decider_like, next) {
                    (true, 0) => 1,
                    (true, _) => 3,
                    (false, n) => n,
                };
                all.push(Instruction {
                    program_id: verifier,
                    accounts,
                    data: vec![call],
                });
                // Continuations can share a recent blockhash. Give them
                // distinct signed messages even though their opcode is 3.
                let units = if is_decider_like {
                    HEAVY_UNITS - u32::from(next)
                } else {
                    HEAVY_UNITS
                };
                self.try_send(&all, &[payer], units).map_err(|e| match e {
                    Unlanded::Refused(e) => Unlanded::Refused(format!("verifier phase {next}: {e}")),
                    unknown => unknown,
                })?;
                let phase = step(false).map_err(Unlanded::Unanswered)?;
                if decider && !matches!((next, phase), (0, 3) | (3, 4) | (4, 5) | (5, 2)) {
                    return Err(Unlanded::Refused(format!("unexpected SSQBDEC1 transition {next} -> {phase}")));
                }
                if let Some(cfg) = wired_cfg {
                    let last_in = (2 + cfg.num_query_cranks) as u8;
                    let ok_step = match (next, phase) {
                        (0, 3) => true,
                        (n, 2) if n == last_in => true,
                        (n, p) if n >= 3 && n < last_in && p == n + 1 => true,
                        _ => false,
                    };
                    if !ok_step {
                        return Err(Unlanded::Refused(format!(
                            "unexpected SSQBWIR1 transition {next} -> {phase}"
                        )));
                    }
                }
                if u64::from(phase) == CHECKED {
                    return Ok(true);
                }
                if one_crank {
                    return Ok(false);
                }
                if phase <= next {
                    return Err(Unlanded::Refused("verifier did not advance".into()));
                }
                next = phase;
            }
            Err(Unlanded::Refused("too many verifier calls".into()))
        };
        let receipt = state.to_bytes();
        // Closing needs only the two account headers, even with a large
        // proof. A missing RPC result must never count as an absent account.
        let header = |key, owner, len| -> Result<Option<Vec<u8>>, String> {
            let a = self.rpc.heads(&[key], len)?.pop().ok_or("missing staging account response")?;
            Ok(a.filter(|a| a.owner == owner).map(|a| a.data))
        };
        let unstage = || -> Result<bool, String> {
            let Some(d) = header(buffer, verifier.to_bytes(), STAGE_HEADER)? else {
                return Ok(false);
            };
            if d.len() != STAGE_HEADER || d[..8] != STAGE_MAGIC || d[8..STAGE_HEADER] != me.to_bytes() {
                return Err("wrong proof buffer".into());
            }
            self.send(&[stage_close_ix(verifier, buffer, payer)], &[payer], CALL_UNITS)?;
            Ok(true)
        };
        let refund = || -> Result<bool, String> {
            let Some(d) = header(state, verifier.to_bytes(), 136)? else {
                return Ok(false);
            };
            // Bind refund to (buffer, digest, me) without requiring d[8..40] == circuit so a
            // wrong-circuit proof rejected by step(false) still recovers its own state rent.
            if d.len() != 136 || d[40..72] != buffer.to_bytes() || d[72..104] != digest || d[104..136] != me.to_bytes() {
                return Err("cannot refund another proof's verifier account".into());
            }
            self.close_receipt_of(receipt, verifier)?;
            Ok(true)
        };

        // CURRENT must precede even the first allocation. Another payer may
        // have advanced the vault, or we may have missed our own confirmation.
        // Either way we can still return both rents. A changed head alone
        // cannot confirm that this particular statement was settled.
        if let ExternalAction::Settle(frame, observed) = action {
            let mut next = 0;
            let mut units = None;
            let mut reason = None;
            let mut ask = |op| -> Result<bool, String> {
                match op {
                    CleanOp::Current => {
                        let head = match observed {
                            Some(head) => head,
                            None => self.head()?,
                        };
                        if super::settling::clean_current(&head, frame.batch, &frame.statement.pre_root) {
                            return Ok(true);
                        }
                        reason = Some(format!(
                            "batch {} is not current (vault at {}), settlement unconfirmed",
                            frame.batch, head.batch
                        ));
                        Ok(false)
                    }
                    CleanOp::Ready => {
                        next = step(true)?;
                        Ok(u64::from(next) == CHECKED)
                    }
                    CleanOp::Upload => {
                        stage()?;
                        Ok(true)
                    }
                    CleanOp::Verify => match verify(next, false) {
                        Ok(checked) => Ok(checked),
                        Err(Unlanded::Refused(e)) => {
                            reason = Some(e);
                            Ok(false)
                        }
                        Err(e) => Err(e.into()),
                    },
                    CleanOp::Unstage => unstage(),
                    CleanOp::Settle => {
                        units = Some(self.settle_receipt(receipt, frame)?);
                        Ok(true)
                    }
                    CleanOp::Refund => refund(),
                }
            };
            let complete = run_clean(|op| ask(op).map_err(|e| (op, e)));
            return match complete {
                Ok(true) => Ok(Progress {
                    receipt,
                    checked: true,
                    settlement_units: units.ok_or("missing settlement confirmation")?,
                }),
                Ok(false) => Err(format!(
                    "{}; staging accounts cleared",
                    reason.as_deref().unwrap_or("proof was refused")
                )),
                Err((op, e)) => {
                    let status = if units.is_some() { "settled" } else { "unconfirmed" };
                    Err(format!(
                        "batch {} {status}, {} interrupted: {e}; retry with the same proof to recover pending rent ({buffer}, {state})",
                        frame.batch, op.name()
                    ))
                }
            };
        }

        // Standalone verification and single-crank calls leave a checked
        // receipt for a separate consumer (e.g. frozen escape).
        let next = step(true)?;
        if u64::from(next) != CHECKED {
            let result = stage().and_then(|()| verify(next, matches!(action, ExternalAction::Crank)).map_err(String::from));
            match result {
                Ok(false) => return Ok(Progress { receipt, checked: false, settlement_units: 0 }),
                Ok(true) => {}
                Err(mut e) => {
                    if let Err(err) = unstage() {
                        e.push_str(&format!(", closing buffer {buffer}: {err}"));
                    }
                    refund().map_err(|err| format!("{e}, closing verifier state {state}: {err}"))?;
                    return Err(e);
                }
            }
        }
        unstage().map_err(|e| format!("closing buffer {buffer} for receipt {state}: {e}"))?;
        Ok(Progress { receipt, checked: true, settlement_units: 0 })
    }

    /// Refund both temporary accounts in one transaction after an interrupted
    /// crank. Derive both addresses from the original proof and this payer.
    pub fn cancel_decider(&self, bytes: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        if bytes.len() != ssqbdec1::PAYLOAD || bytes[..32] != self.vault_address {
            return Err("invalid SSQBDEC1 payload for this vault".into());
        }
        let verifier = self.settings()?.programs.decider.into();
        let (_, _, buffer, state) = proof_accounts(&payer.pubkey(), &verifier, &sha256(bytes))?;
        let mut instructions = vec![];
        if self
            .account(&buffer)?
            .is_some_and(|a| a.owner == verifier.to_bytes() && a.data.starts_with(&STAGE_MAGIC))
        {
            instructions.push(stage_close_ix(verifier, buffer, payer));
        }
        if self
            .account(&state)?
            .is_some_and(|a| a.owner == verifier.to_bytes())
        {
            instructions.push(self.close_receipt_ix(state.to_bytes(), verifier)?);
        }
        if instructions.is_empty() {
            return Ok(0);
        }
        self.send(&instructions, &[payer], HEAVY_UNITS)
    }

    fn close_receipt_ix(&self, receipt: Address, verifier: Pubkey) -> Result<Instruction, String> {
        let payer = self.payer()?;
        let accounts = vec![
            AccountMeta::new_readonly(payer.pubkey(), true),
            rw(receipt.into()),
            rw(payer.pubkey()),
        ];
        Ok(Instruction {
            program_id: verifier,
            accounts,
            data: vec![2],
        })
    }

    pub fn close_receipt(&self, receipt: Address) -> Result<u64, String> {
        let p = &self.settings()?.programs;
        let a = self.account(&receipt.into())?.ok_or("missing receipt")?;
        let pair = (a.owner, bytes_at(&a.data, 8)?);
        if !p.batch_keys().any(|key| key == pair) && pair != (p.verifier(true), p.escape_circuit) {
            return Err("unapproved receipt owner or circuit".into());
        }
        self.close_receipt_of(receipt, a.owner.into())
    }

    fn close_receipt_of(&self, receipt: Address, verifier: Pubkey) -> Result<u64, String> {
        self.send(
            &[self.close_receipt_ix(receipt, verifier)?],
            &[self.payer()?],
            HEAVY_UNITS,
        )
    }

    /// Replay the same frame and proof after an interrupted upload, crank,
    /// settlement or refund. Success requires both confirmation and cleanup.
    /// If the batch has passed, clear both temporary accounts and report
    /// that this invocation could not confirm the settlement. A confirmed
    /// signature with no compute meter available reports zero units.
    pub fn verify_and_settle(
        &self,
        frame: &clean::Frame,
        bytes: &[u8],
        state_size: usize,
    ) -> Result<u64, String> {
        self.verify_and_settle_at(frame, bytes, state_size, None, None)
    }

    // A caller reconstructing a noncurrent statement from an old header
    // supplies its observation so CURRENT cannot race into the pay path.
    pub(super) fn verify_and_settle_at(
        &self,
        frame: &clean::Frame,
        bytes: &[u8],
        state_size: usize,
        observed: Option<clean::Head>,
        pair: Option<vault::SettleKeyV3>,
    ) -> Result<u64, String> {
        if !bytes.starts_with(&frame.bytes()) {
            return Err("the proof names a different public statement".into());
        }
        self.drive_external(bytes, state_size, false, ExternalAction::Settle(frame, observed), pair)
            .map(|p| p.settlement_units)
    }
}

#[cfg(feature = "last-proof")]
#[path = "l1_external_custody_span.rs"]
pub mod custody_span;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_external_custody.rs"]
mod custody;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_external_decider.rs"]
mod decider;

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use dsig_lastproof::{circuit::sample, prover::Plan, wired};

    #[test]
    fn proof_upload_windows_cover_only_missing_ranges() {
        let bytes = vec![7; 1 << 20];
        let mut held = vec![0; P_STATEMENT + bytes.len()];
        let mut sizes = vec![];
        assert_eq!(proof_windows(&vec![7; 206_000], None, WRITE_SIZE).flatten().count(), 58);
        for window in proof_windows(&bytes, None, WRITE_SIZE) {
            sizes.push(window.len());
            for (offset, piece) in window.into_iter().rev() {
                held[offset..offset + piece.len()].copy_from_slice(piece);
            }
        }
        assert_eq!(sizes, [256, 36]);
        assert_eq!(&held[P_STATEMENT..], bytes);
        assert!(proof_windows(&bytes, Some(&held), WRITE_SIZE).next().is_none());
        let holes = [
            P_STATEMENT,
            P_STATEMENT + 256 * WRITE_SIZE,
            P_STATEMENT + 291 * WRITE_SIZE,
        ];
        for offset in holes {
            held[offset] ^= 1;
        }
        let resumed: Vec<_> = proof_windows(&bytes, Some(&held), WRITE_SIZE).flatten().collect();
        assert_eq!(resumed.len(), holes.len());
        for (&(offset, piece), expected) in resumed.iter().zip(holes) {
            assert_eq!(offset, expected);
            assert_eq!(piece, &bytes[offset - P_STATEMENT..][..piece.len()]);
        }
        assert_eq!(resumed.last().unwrap().1.len(), bytes.len() % WRITE_SIZE);
    }

    // The RPC can accept disjoint writes before refusing v1, losing
    // a reply or expiring a retry. Only the remaining holes need repair.
    struct Interrupted {
        legacy: bool,
        inner: Arc<LiteSvmRpc>,
        windows: Mutex<Vec<(usize, Hash)>>,
    }

    impl L1Rpc for Interrupted {
        fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
            self.inner.accounts(keys)
        }
        fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
            self.inner.heads(keys, len)
        }
        fn owned(&self, key: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
            self.inner.owned(key, len)
        }
        fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
            self.inner.rent_exempt_minimum(len)
        }
        fn latest_blockhash(&self) -> Result<Hash, String> {
            self.inner.latest_blockhash()
        }
        fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
            self.inner.submit(tx)
        }
        fn submit_all(
            &self,
            txs: &[VersionedTransaction],
            until: Until,
        ) -> Result<Landed, Unlanded> {
            assert_eq!(until, Until::Confirmed);
            assert!((1..=PIECES_AT_ONCE).contains(&txs.len()));
            let hash = *txs[0].message.recent_blockhash();
            for tx in txs {
                assert_eq!(*tx.message.recent_blockhash(), hash);
                if self.legacy && matches!(tx.message, VersionedMessage::V1(_)) {
                    assert!(txs.len() > 3);
                    self.inner.submit(txs.last().unwrap())?;
                    self.inner.submit(&txs[1])?;
                    return Err(Unlanded::Refused("v1 transaction too large".into()));
                }
                let wire = encode_transaction(tx).unwrap();
                if self.legacy {
                    assert!(wire.len() <= LEGACY_BYTES);
                    assert!(matches!(decode_transaction(&wire).unwrap().message, VersionedMessage::Legacy(_)));
                } else {
                    assert!(wire.len() <= v1::MAX_TRANSACTION_SIZE);
                }
            }
            let mut windows = self.windows.lock().unwrap();
            assert!(windows.iter().all(|&(_, previous)| previous != hash));
            windows.push((txs.len(), hash));
            if windows.len() == 1 {
                assert!(txs.len() > 5);
                for (i, tx) in txs.iter().enumerate().rev() {
                    if !matches!(i, 0 | 2 | 4) { self.inner.submit(tx)?; }
                }
                return Err(Unlanded::Unanswered("lost window".into()));
            }
            if windows.len() == 2 {
                assert_eq!(txs.len(), 3);
                self.inner.submit(&txs[1])?;
                return Err(Unlanded::Expired("expired retry".into()));
            }
            self.inner.submit_all(txs, until)
        }
    }

    /// The sample checks arithmetic and copies the public statement. It tests
    /// transport and the verifier's receipt, not the ledger relation.
    #[test]
    fn last_proof_checks_the_bytes_and_refunds_both_accounts() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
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
        let mut m = made.manifest;
        let base = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
        let plan = std::fs::read_to_string(base.join("wired-9.plan")).unwrap();
        let size = plan
            .lines()
            .nth(2)
            .unwrap()
            .split_whitespace()
            .nth(3)
            .unwrap()
            .parse()
            .unwrap();
        let (circuit, mut streams) = sample(9, 400);
        let mut words = [0u64; 39];
        words[..4].copy_from_slice(&dsig_solana_wire::claim_run::dg(
            &m.vault_address().unwrap(),
        ));
        for (&at, word) in circuit.statement.iter().zip(words) {
            streams[0][at as usize] = word;
        }
        let key = wired::Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
        let (table, statement) = key.circuit.fill(&streams).unwrap();
        assert_eq!(statement, words);
        let mut bytes = [
            wired::statement_bytes(&statement),
            wired::prove(&key, &table, &statement),
        ]
        .concat();
        let p = m.custody.as_mut().unwrap();
        p.batch_circuit = key.name;
        let rpc = Arc::new(
            LiteSvmRpc::new(&p.decider, &std::fs::read(base.join("wired-9.so")).unwrap()).unwrap(),
        );
        let payer = Arc::new(load_solana_keypair(made.keys_dir.join("payer.key")).unwrap());
        let me = payer.pubkey().to_bytes();
        rpc.airdrop(&me, 5_000_000_000).unwrap();
        let client = VaultClient::new(rpc, &m, Some(payer), None).unwrap();
        let before = client.balance(&me).unwrap();
        bytes[320] ^= 1;
        assert!(client.verify_external(&bytes, size, false).is_err());
        bytes[320] ^= 1;
        let receipt = client.verify_external(&bytes, size, false).unwrap();
        let a = client.account(&receipt.into()).unwrap().unwrap();
        assert_eq!(a.owner, m.custody.as_ref().unwrap().decider);
        assert_eq!(&a.data[136..448], &bytes[..312]);
        assert_eq!(
            client.verify_external(&bytes, size, false).unwrap(),
            receipt
        );
        client.close_receipt(receipt).unwrap();
        assert!(client.account(&receipt.into()).unwrap().is_none());
        assert!(
            before - client.balance(&me).unwrap() < 2_000_000,
            "only transaction fees remain"
        );

        for legacy in [false, true] {
            let interrupted = Arc::new(Interrupted {
                legacy,
                inner: client.rpc.clone(),
                windows: Mutex::default(),
            });
            let retry = VaultClient::new(interrupted.clone(), &m, client.payer.clone(), None).unwrap();
            let resumed = retry.verify_external(&bytes, size, false).unwrap();
            assert_eq!(resumed, receipt);
            assert_eq!(
                retry.account(&resumed.into()).unwrap().unwrap().data,
                a.data
            );
            let windows = interrupted.windows.lock().unwrap();
            let writes = if legacy {
                // The second and last wide writes landed before refusal.
                let last = bytes.len().div_ceil(WRITE_SIZE) - 1;
                bytes.chunks(WRITE_SIZE).enumerate()
                    .filter(|(i, _)| *i != 1 && *i != last)
                    .flat_map(|(_, piece)| piece.chunks(SMALL_WRITE))
                    .filter(|p| p.iter().any(|&b| b != 0)).count()
            } else {
                bytes.len().div_ceil(WRITE_SIZE)
            };
            assert_eq!(windows[0].0, writes.min(PIECES_AT_ONCE));
            assert!(windows[0].0 > 1);
            assert_eq!((windows[1].0, windows[2].0), (3, 2));
            assert_eq!(windows.len(), writes.div_ceil(PIECES_AT_ONCE) + 2);
            drop(windows);
            retry.close_receipt(resumed).unwrap();
        }

        // Adversarial staging and receipt-separation checks on the live emitted sBPF verifier.
        let verifier = Pubkey::new_from_array(m.custody.as_ref().unwrap().decider);
        let payer = client.payer().unwrap();
        let stranger = Keypair::new_from_array([0x5a; 32]);
        client.rpc.airdrop(&stranger.pubkey().to_bytes(), 5_000_000_000).unwrap();

        // 1. Open a fresh staging buffer and verify header magic + opener binding.
        let digest = sha256(&bytes);
        let (buf_seed, _state_seed, buffer, _state) =
            proof_accounts(&payer.pubkey(), &verifier, &digest).unwrap();
        let space = (P_STATEMENT + bytes.len()) as u64;
        let rent = client.rpc.rent_exempt_minimum(space as usize).unwrap();
        let create = [
            allocate_with_seed(&buffer, &payer.pubkey(), &buf_seed, space, &verifier),
            assign_with_seed(&buffer, &payer.pubkey(), &buf_seed, &verifier),
            transfer(&payer.pubkey(), &buffer, rent),
            stage_open_ix(verifier, buffer, payer),
        ];
        client.send(&create, &[payer], CALL_UNITS).unwrap();
        let opened = client.account(&buffer).unwrap().unwrap();
        assert_eq!(&opened.data[..8], &STAGE_MAGIC);
        assert_eq!(&opened.data[8..STAGE_HEADER], payer.pubkey().as_ref());

        // 2. Re-opening an already-tagged staging buffer must fail.
        let reopen = stage_open_ix(verifier, buffer, payer);
        assert!(client.send(&[reopen], &[payer], CALL_UNITS).is_err());

        // 3. A full 3,600-byte write produces a valid v1 transaction <= 4,096 bytes.
        let chunk = &bytes[..WRITE_SIZE.min(bytes.len())];
        let hash = client.rpc.latest_blockhash().unwrap();
        let write_ix = stage_write_ix(verifier, buffer, payer, 0, chunk);
        let write_tx = signed_tx(&[write_ix.clone()], &[payer], CALL_UNITS, hash).unwrap();
        assert!(matches!(write_tx.message, VersionedMessage::V1(_)));
        let packet_len = encode_transaction(&write_tx).unwrap().len();
        assert!(packet_len <= 4_096, "v1 staging packet {packet_len} > 4096");
        client.rpc.submit(&write_tx).unwrap();
        let after_write = client.account(&buffer).unwrap().unwrap();
        assert_eq!(&after_write.data[P_STATEMENT..P_STATEMENT + chunk.len()], chunk);

        // 4. Stranger cannot write to or close payer's staging buffer.
        let bad_write = stage_write_ix(verifier, buffer, &stranger, 0, &[0xff; 16]);
        assert!(client.send(&[bad_write], &[&stranger], CALL_UNITS).is_err());
        let bad_close = stage_close_ix(verifier, buffer, &stranger);
        assert!(client.send(&[bad_close], &[&stranger], CALL_UNITS).is_err());
        assert_eq!(client.account(&buffer).unwrap().unwrap().data, after_write.data);

        // 4b. A genuinely foreign-owned writable account (owned by System, not the verifier)
        // must be refused by STAGE_OPEN, STAGE_WRITE, and STAGE_CLOSE.
        let foreign_seed = "foreignbuf012345678901234567890";
        let foreign_buf = Pubkey::create_with_seed(&payer.pubkey(), foreign_seed, &SYSTEM).unwrap();
        let create_foreign = [
            allocate_with_seed(&foreign_buf, &payer.pubkey(), foreign_seed, space, &SYSTEM),
            transfer(&payer.pubkey(), &foreign_buf, rent),
        ];
        client.send(&create_foreign, &[payer], CALL_UNITS).unwrap();
        assert!(client.send(&[stage_open_ix(verifier, foreign_buf, payer)], &[payer], CALL_UNITS).is_err());
        assert!(client.send(&[stage_write_ix(verifier, foreign_buf, payer, 0, &[0xbb; 16])], &[payer], CALL_UNITS).is_err());
        assert!(client.send(&[stage_close_ix(verifier, foreign_buf, payer)], &[payer], CALL_UNITS).is_err());

        // 5. Out-of-bounds offset and u32::MAX wrap-around writes must be refused.
        let oob_write = stage_write_ix(verifier, buffer, payer, bytes.len() as u32, &[1]);
        assert!(client.send(&[oob_write], &[payer], CALL_UNITS).is_err());
        let wrap_write = stage_write_ix(verifier, buffer, payer, u32::MAX, &[1, 2, 3, 4]);
        assert!(client.send(&[wrap_write], &[payer], CALL_UNITS).is_err());
        assert_eq!(client.account(&buffer).unwrap().unwrap().data, after_write.data);

        // 6. Receipt CLOSE (opcode 2) and verify cranks (opcodes 0 and 1) must refuse a
        // STAGE_MAGIC buffer as state even when acct 0 is a distinct account with >= 64 bytes.
        let close_as_receipt = Instruction {
            program_id: verifier,
            accounts: vec![
                AccountMeta::new_readonly(payer.pubkey(), true),
                rw(buffer),
                rw(payer.pubkey()),
            ],
            data: vec![2],
        };
        assert!(client.send(&[close_as_receipt], &[payer], CALL_UNITS).is_err());
        let other_seed = "otherproof012345678901234567890";
        let other_buf = Pubkey::create_with_seed(&payer.pubkey(), other_seed, &verifier).unwrap();
        let create_other = [
            allocate_with_seed(&other_buf, &payer.pubkey(), other_seed, space, &verifier),
            assign_with_seed(&other_buf, &payer.pubkey(), other_seed, &verifier),
            transfer(&payer.pubkey(), &other_buf, rent),
            stage_open_ix(verifier, other_buf, payer),
        ];
        client.send(&create_other, &[payer], CALL_UNITS).unwrap();
        for op in [0u8, 1u8] {
            let mut accounts = vec![AccountMeta::new_readonly(other_buf, false), rw(buffer)];
            if op == 0 {
                accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
            }
            let crank_into_stage = Instruction {
                program_id: verifier,
                accounts,
                data: vec![op],
            };
            assert!(
                client.send(&[crank_into_stage], &[payer], HEAVY_UNITS).is_err(),
                "verify crank {op} must refuse STAGE_MAGIC buffer as state"
            );
        }
        client.send(&[stage_close_ix(verifier, other_buf, payer)], &[payer], CALL_UNITS).unwrap();
        assert!(client.account(&other_buf).unwrap().is_none());
        assert_eq!(client.account(&buffer).unwrap().unwrap().data, after_write.data);

        // 7. Close the staging buffer cleanly, verify rent reclaimed, then obtain a real receipt
        // and confirm STAGE_WRITE / STAGE_CLOSE / STAGE_OPEN all refuse a checked receipt.
        let close_buf = stage_close_ix(verifier, buffer, payer);
        client.send(&[close_buf], &[payer], CALL_UNITS).unwrap();
        assert!(client.account(&buffer).unwrap().is_none());

        let live_receipt = client.verify_external(&bytes, size, false).unwrap();
        let rcpt_key: Pubkey = live_receipt.into();
        let rcpt_before = client.account(&rcpt_key).unwrap().unwrap();
        assert_eq!(u64_at(&rcpt_before.data, 0).unwrap(), CHECKED);
        assert!(client.send(&[stage_open_ix(verifier, rcpt_key, payer)], &[payer], CALL_UNITS).is_err());
        assert!(client.send(&[stage_write_ix(verifier, rcpt_key, payer, 0, &[0xaa; 8])], &[payer], CALL_UNITS).is_err());
        assert!(client.send(&[stage_close_ix(verifier, rcpt_key, payer)], &[payer], CALL_UNITS).is_err());
        assert_eq!(client.account(&rcpt_key).unwrap().unwrap().data, rcpt_before.data);
        client.close_receipt(live_receipt).unwrap();
    }
}
