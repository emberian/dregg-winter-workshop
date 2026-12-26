// SPDX-License-Identifier: AGPL-3.0-or-later
//! External LastProof.inCalls transport. Only the verifier writes the receipt.
//! The proof starts at offset 64 of an upgradeable-loader buffer, after the
//! loader's 37-byte Buffer header. Neither account belongs to the vault.

use super::*;
use dsig_solana_wire::semvm::last_proof::{CHECKED, P_STATEMENT, S_WORK};
use sha2::{Digest as _, Sha256};
use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};

const LOADER: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
const BUFFER: usize = 37;
// Loader instructions are decoded with the legacy packet limit, even
// when the transaction carrying them is a larger v1 packet.
const WRITE_SIZE: usize = 900;

impl<R: L1Rpc> VaultClient<R> {
    /// Verify a statement and its proof. The program and circuit are taken from
    /// the manifest, the required state size from the verifier plan. The buffer
    /// is reusable after interruption. The receipt stays open until consumed.
    pub fn verify_external(
        &self,
        bytes: &[u8],
        state_size: usize,
        escape: bool,
    ) -> Result<Address, String> {
        let p = &self.settings()?.programs;
        let circuit = if escape {
            p.escape_circuit
        } else {
            p.batch_circuit
        };
        let verifier = Pubkey::new_from_array(p.decider);
        let payer = self.payer()?;
        let me = payer.pubkey();
        let digest = Sha256::digest(bytes);
        if bytes.len() <= S_WORK - 136
            || bytes[..32] != self.vault_address
            || bytes[256..312] != [0; 56]
            || !(S_WORK..=10 << 20).contains(&state_size)
            || bytes.len() > (10 << 20) - P_STATEMENT
        {
            return Err("invalid statement, proof or verifier size".into());
        }
        let seed = hex::encode(&digest[..16]);
        let at = |owner: &Pubkey| {
            Pubkey::create_with_seed(&me, &seed, owner).map_err(|e| format!("proof account: {e:?}"))
        };
        let buffer = at(&LOADER)?;
        let state = at(&verifier)?;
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
        let close = Instruction {
            program_id: LOADER,
            accounts: vec![rw(buffer), rw(me), signer(payer)],
            data: 5u32.to_le_bytes().to_vec(),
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
            if next == CHECKED && d[136..448] != bytes[..312] {
                return Err("verifier returned another statement".into());
            }
            u8::try_from(next).map_err(|_| "invalid verifier phase".into())
        };
        let mut next = step(true)?;
        let held = self
            .account(&buffer)?
            .filter(|a| a.owner == LOADER.to_bytes());
        if u64::from(next) == CHECKED {
            if held.is_some() {
                self.send(&[close], &[payer], CALL_UNITS)?;
            }
            return Ok(state.to_bytes());
        }
        if let Some(b) = &held {
            if b.data.len() != P_STATEMENT + bytes.len() || b.data[5..37] != me.to_bytes() {
                return Err("wrong proof buffer".into());
            }
        } else {
            let mut init = make(&buffer, &LOADER, P_STATEMENT + bytes.len())?;
            init.push(upload(0u32.to_le_bytes().to_vec()));
            self.send(&init, &[payer], HEAVY_UNITS)?;
        }
        let mut verify = || -> Result<(), String> {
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
            for _ in 0..=u8::MAX {
                let mut all = vec![];
                let mut accounts = vec![ro(buffer), rw(state)];
                if next == 0 {
                    all = make(&state, &verifier, state_size)?;
                    accounts.push(AccountMeta::new_readonly(me, true));
                }
                all.push(Instruction {
                    program_id: verifier,
                    accounts,
                    data: vec![next],
                });
                self.send(&all, &[payer], HEAVY_UNITS)
                    .map_err(|e| format!("verifier phase {next}: {e}"))?;
                let phase = step(false)?;
                if u64::from(phase) == CHECKED {
                    return Ok(());
                }
                if phase <= next {
                    return Err("verifier did not advance".into());
                }
                next = phase;
            }
            Err("too many verifier calls".into())
        };
        let result = verify();
        let cleanup = self.send(&[close], &[payer], CALL_UNITS);
        if let Err(e) = result {
            if self.account(&state)?.is_some_and(|a| a.owner == p.decider) {
                self.close_receipt(state.to_bytes())
                    .map_err(|err| format!("{e}, closing verifier state: {err}"))?;
            }
            return Err(e);
        }
        cleanup?;
        Ok(state.to_bytes())
    }

    pub fn close_receipt(&self, receipt: Address) -> Result<u64, String> {
        let payer = self.payer()?;
        let accounts = vec![
            AccountMeta::new_readonly(payer.pubkey(), true),
            rw(receipt.into()),
            rw(payer.pubkey()),
        ];
        let ix = Instruction {
            program_id: self.settings()?.programs.decider.into(),
            accounts,
            data: vec![2],
        };
        self.send(&[ix], &[payer], HEAVY_UNITS)
    }

    pub fn verify_and_settle(
        &self,
        frame: &clean::Frame,
        bytes: &[u8],
        state_size: usize,
    ) -> Result<u64, String> {
        if !bytes.starts_with(&frame.bytes()) {
            return Err("the proof names a different public statement".into());
        }
        let receipt = self.verify_external(bytes, state_size, false)?;
        let units = self.settle_receipt(receipt, frame)?;
        if let Err(e) = self.close_receipt(receipt) {
            eprintln!(
                "settled, but could not refund receipt {}: {e}",
                hex::encode(receipt)
            );
        }
        Ok(units)
    }
}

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
