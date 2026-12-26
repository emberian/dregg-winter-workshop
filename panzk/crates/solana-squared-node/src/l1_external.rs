// SPDX-License-Identifier: AGPL-3.0-or-later
//! External LastProof.inCalls and SSQBDEC1 transport. Only the verifier writes the receipt.
//! The proof starts at offset 64 of an upgradeable-loader buffer, after the
//! loader's 37-byte Buffer header. Neither account belongs to the vault.

use super::*;
use super::settling::program::{CleanOp, clean as run_clean};
use dsig_solana_wire::semvm::last_proof::{CHECKED, P_STATEMENT, S_WORK};
use dsig_solana_wire::{field::Ext3, ssqbdec1};
use sha2::{Digest as _, Sha256};
use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};

const LOADER: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BUFFER: usize = 37;
// Loader instructions are decoded with the legacy packet limit, even
// when the transaction carrying them is a larger v1 packet.
const WRITE_SIZE: usize = 900;

const DECIDER_STATE: usize = vault::VERIFIED_RECEIPT_V3_MIN_LEN;
const _: () = assert!(ssqbdec1::PROOF_PREFIX == P_STATEMENT);

fn sha256(bytes: &[u8]) -> Address {
    Sha256::digest(bytes).into()
}

fn proof_accounts(
    payer: &Pubkey,
    verifier: &Pubkey,
    digest: &Address,
) -> Result<(String, Pubkey, Pubkey), String> {
    let seed = hex::encode(&digest[..16]);
    let at = |owner| {
        Pubkey::create_with_seed(payer, &seed, owner).map_err(|e| format!("proof account: {e:?}"))
    };
    let (buffer, state) = (at(&LOADER)?, at(verifier)?);
    Ok((seed, buffer, state))
}

fn close_buffer(buffer: Pubkey, payer: &Keypair) -> Instruction {
    Instruction {
        program_id: LOADER,
        accounts: vec![rw(buffer), rw(payer.pubkey()), signer(payer)],
        data: 5u32.to_le_bytes().to_vec(),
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

impl<R: L1Rpc> VaultClient<R> {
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
        circuit
            .prove(sha256, pin, &frame.bytes(), witness)
            .map_err(|e| format!("SSQBDEC1 settlement: {e:?}"))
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
        circuit
            .prove(sha256, pin, &statement.to_bytes(), witness)
            .map_err(|e| format!("SSQBDEC1 escape: {e:?}"))
    }

    /// Upload missing bytes and run at most one SSQBDEC1 crank. Only a true
    /// result denotes a receipt. Resume with the same proof or close the
    /// in-flight state and its buffer with `cancel_decider`.
    pub fn crank_decider(&self, bytes: &[u8], escape: bool) -> Result<(Address, bool), String> {
        if bytes.len() != ssqbdec1::PAYLOAD {
            return Err("wrong SSQBDEC1 proof length".into());
        }
        self.drive_external(bytes, DECIDER_STATE, escape, ExternalAction::Crank)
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
        self.drive_external(bytes, state_size, escape, ExternalAction::Verify)
            .map(|p| p.receipt)
    }

    fn drive_external(
        &self,
        bytes: &[u8],
        state_size: usize,
        escape: bool,
        action: ExternalAction<'_>,
    ) -> Result<Progress, String> {
        let p = &self.settings()?.programs;
        let circuit = if escape {
            p.escape_circuit
        } else {
            p.batch_circuit
        };
        let verifier = Pubkey::new_from_array(p.decider);
        let payer = self.payer()?;
        let me = payer.pubkey();
        let decider = state_size == DECIDER_STATE && bytes.len() == ssqbdec1::PAYLOAD;
        if bytes.len() <= S_WORK - 136
            || bytes[..32] != self.vault_address
            || (!decider && bytes[256..312] != [0; 56])
            || !(S_WORK..=10 << 20).contains(&state_size)
            || bytes.len() > (10 << 20) - P_STATEMENT
        {
            return Err("invalid statement, proof or verifier size".into());
        }
        // Keep staging addresses specific to every byte, including a damaged
        // opening. The decider itself commits to the four batches via the header.
        let full = sha256(bytes);
        let digest = if decider {
            sha256(&bytes[..ssqbdec1::HEADER])
        } else {
            full
        };
        let (seed, buffer, state) = proof_accounts(&me, &verifier, &full)?;
        let make = |key: &Pubkey, owner: &Pubkey, len: usize| -> Result<Vec<Instruction>, String> {
            let missing = self
                .rpc
                .rent_exempt_minimum(len)?
                .saturating_sub(self.balance(key.as_array())?);
            Ok(vec![
                transfer(&me, key, missing),
                allocate_with_seed(key, &me, &seed, len as u64, owner),
                assign_with_seed(key, &me, &seed, owner),
            ])
        };
        let upload = |data| Instruction {
            program_id: LOADER,
            accounts: vec![rw(buffer), signer(payer)],
            data,
        };
        let step = |first| -> Result<u8, String> {
            let Some(s) = self.account(&state)?.filter(|a| a.owner == p.decider) else {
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
                .filter(|a| a.owner == LOADER.to_bytes());
            if let Some(b) = &held {
                if b.data.len() != P_STATEMENT + bytes.len() || b.data[5..37] != me.to_bytes() {
                    return Err("wrong proof buffer".into());
                }
            } else {
                let mut init = make(&buffer, &LOADER, P_STATEMENT + bytes.len())?;
                init.push(upload(0u32.to_le_bytes().to_vec()));
                self.send(&init, &[payer], HEAVY_UNITS)?;
            }
            for (i, piece) in bytes.chunks(WRITE_SIZE).enumerate() {
                let offset = P_STATEMENT + i * WRITE_SIZE;
                if held
                    .as_ref()
                    .is_some_and(|a| a.data[offset..offset + piece.len()] == *piece)
                {
                    continue;
                }
                let data = bincode::serialize(&(1u32, (offset - BUFFER) as u32, piece))
                    .map_err(|e| e.to_string())?;
                self.send(&[upload(data)], &[payer], CALL_UNITS)
                    .map_err(|e| format!("writing proof at {offset}: {e}"))?;
            }
            Ok(())
        };
        let verify = |mut next: u8, one_crank: bool| -> Result<bool, Unlanded> {
            for _ in 0..=u8::MAX {
                let mut all = vec![];
                let mut accounts = vec![ro(buffer), rw(state)];
                if next == 0 {
                    all = make(&state, &verifier, state_size).map_err(Unlanded::Unanswered)?;
                    accounts.push(AccountMeta::new_readonly(me, true));
                }
                // LastProof stores the next instruction byte. SSQBDEC1 uses
                // one continuation opcode for all three remaining batches.
                let call = match (decider, next) {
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
                let units = if decider {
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
            let Some(d) = header(buffer, LOADER.to_bytes(), BUFFER)? else {
                return Ok(false);
            };
            if d.len() != BUFFER || d[5..37] != me.to_bytes() {
                return Err("wrong proof buffer".into());
            }
            self.send(&[close_buffer(buffer, payer)], &[payer], CALL_UNITS)?;
            Ok(true)
        };
        let refund = || -> Result<bool, String> {
            let Some(d) = header(state, p.decider, 136)? else {
                return Ok(false);
            };
            if d.len() != 136 || d[40..72] != buffer.to_bytes() || d[72..104] != digest || d[104..136] != me.to_bytes() {
                return Err("cannot refund another proof's verifier account".into());
            }
            self.close_receipt(receipt)?;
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
        let (_, buffer, state) = proof_accounts(&payer.pubkey(), &verifier, &sha256(bytes))?;
        let mut instructions = vec![];
        if self
            .account(&buffer)?
            .is_some_and(|a| a.owner == LOADER.to_bytes())
        {
            instructions.push(close_buffer(buffer, payer));
        }
        if self
            .account(&state)?
            .is_some_and(|a| a.owner == verifier.to_bytes())
        {
            instructions.push(self.close_receipt_ix(state.to_bytes())?);
        }
        if instructions.is_empty() {
            return Ok(0);
        }
        self.send(&instructions, &[payer], HEAVY_UNITS)
    }

    fn close_receipt_ix(&self, receipt: Address) -> Result<Instruction, String> {
        let payer = self.payer()?;
        let accounts = vec![
            AccountMeta::new_readonly(payer.pubkey(), true),
            rw(receipt.into()),
            rw(payer.pubkey()),
        ];
        Ok(Instruction {
            program_id: self.settings()?.programs.decider.into(),
            accounts,
            data: vec![2],
        })
    }

    pub fn close_receipt(&self, receipt: Address) -> Result<u64, String> {
        self.send(
            &[self.close_receipt_ix(receipt)?],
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
        self.verify_and_settle_at(frame, bytes, state_size, None)
    }

    // A caller reconstructing a noncurrent statement from an old header
    // supplies its observation so CURRENT cannot race into the pay path.
    pub(super) fn verify_and_settle_at(
        &self,
        frame: &clean::Frame,
        bytes: &[u8],
        state_size: usize,
        observed: Option<clean::Head>,
    ) -> Result<u64, String> {
        if !bytes.starts_with(&frame.bytes()) {
            return Err("the proof names a different public statement".into());
        }
        self.drive_external(bytes, state_size, false, ExternalAction::Settle(frame, observed))
            .map(|p| p.settlement_units)
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_external_decider.rs"]
mod decider;

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use dsig_lastproof::{circuit::sample, prover::Plan, wired};

    /// The sample checks arithmetic and copies the public statement. It tests
    /// transport and the verifier's receipt, not the ledger relation.
    #[test]
    fn last_proof_checks_the_bytes_and_refunds_both_accounts() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
            max_rounds: 1,
            max_seqs: 1,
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
        assert_eq!(a.owner, m.custody.unwrap().decider);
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
    }
}
