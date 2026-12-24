// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of owners' proofs by the slab verifier's program on L1, beside a batch's settlement ([`crate::l1_shown::SlabCheck`]).
//!
//! That program has a proof in an account at an address that its payer and the proof determine, and checks it in as many calls as it takes. Each call goes on from what is
//! there, so an attempt that stopped is gone on with by the next one. A proof whose check is finished stays until the batch is settled ([`Settling::unchecked`]).

use dsig_solana_wire::prover::ProvedSlab;

use super::settling::{Call, Settling};
use super::*;
use crate::l1_shown::SlabCheck;

/// Calls that a check may take. A spend takes some forty.
const MOST_CALLS: usize = 256;
/// Steps by which an account grows in one transaction.
const STEPS_AT_ONCE: usize = 12;
/// What a call works for: its compute units less those that it does not count.
const COUNTED: u32 = 1_250_000;

/// What a check is made by: a settlement's calls, or a holder's, one after another.
trait By<R: L1Rpc> {
    fn l1(&self) -> &VaultClient<R>;
    /// The beginning of an account, after all that this did.
    fn head(&self, account: &Pubkey) -> Result<Option<Vec<u8>>, String>;
    /// Whether L1 took all of them.
    fn send_all(&mut self, all: &[Call]) -> Result<bool, String>;
}

impl<R: L1Rpc> By<R> for Settling<'_, R> {
    fn l1(&self) -> &VaultClient<R> {
        self.l1
    }

    fn head(&self, account: &Pubkey) -> Result<Option<Vec<u8>>, String> {
        self.now(account, wire::STAGE_STATE_OFF)
    }

    fn send_all(&mut self, all: &[Call]) -> Result<bool, String> {
        self.sent_all(all, false)
    }
}

/// A client whose every call is confirmed before the next.
struct Direct<'a, R>(&'a VaultClient<R>);

impl<R: L1Rpc> By<R> for Direct<'_, R> {
    fn l1(&self) -> &VaultClient<R> {
        self.0
    }

    fn head(&self, account: &Pubkey) -> Result<Option<Vec<u8>>, String> {
        Ok(self.0.rpc.data_prefix(account, wire::STAGE_STATE_OFF)?.filter(|h| !h.is_empty()))
    }

    fn send_all(&mut self, all: &[Call]) -> Result<bool, String> {
        all.iter().try_for_each(|c| self.0.send(&c.instructions, &[self.0.payer()?], c.units).map(drop)).map(|()| true)
    }
}

fn salt(p: &ProvedSlab) -> [u8; 32] {
    HostKeccak256.keccak256(&p.proof_bytes)
}

impl<R: L1Rpc> VaultClient<R> {
    /// The sealed key `payload`, a circuit's with the digest `digest`, of the slab verifier's program at `verifier`; made unless it is there.
    pub fn seal_circuit(&self, verifier: &Address, payload: &[u8], digest: &[u8; 32]) -> Result<Pubkey, String> {
        let (payer, program) = (self.payer()?, Pubkey::new_from_array(*verifier));
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        if let Some(k) = keys.get(digest) {
            return Ok(*k);
        }
        let of = |by: &Address| Pubkey::find_program_address(&[wire::VK_SEED, by, digest], &program).0;
        // One that the network's own key has sealed is as good: the program sealed it under the digest of what it is.
        let theirs = of(&self.authority);
        if self.rpc.data_prefix(&theirs, wire::VK_HEADER_BYTES)?.is_some_and(|h| h.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN)) {
            keys.insert(*digest, theirs);
            return Ok(theirs);
        }
        let at = of(&payer.pubkey().to_bytes());
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let own = || vec![signer(payer), rw(at)];
        let head = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty());
        if head.as_ref().and_then(|h| h.get(wire::VK_PHASE)) != Some(&wire::PHASE_FROZEN) {
            let mut written = match &head {
                Some(h) => u32::from_le_bytes(bytes_at(h, wire::VK_WRITTEN)?) as usize,
                None => {
                    let data = [&[wire::OP_INIT_VK][..], digest, &(payload.len() as u32).to_le_bytes()].concat();
                    self.send(&[ix([own(), vec![ro(SYSTEM)]].concat(), data)], &[payer], CALL_UNITS)?;
                    0
                }
            };
            for piece in payload.get(written..).ok_or("a key that ends before what is written")?.chunks(CHUNK) {
                self.send(&[ix(own(), [&[wire::OP_WRITE_VK][..], &(written as u32).to_le_bytes(), piece].concat())], &[payer], CALL_UNITS)?;
                written += piece.len();
            }
            // The program checks a key before it seals it, some thousands of its terms a call.
            let mut sealed = false;
            for i in 0..MOST_CALLS as u32 {
                self.send(&[ix(own(), vec![wire::OP_FREEZE_VK])], &[payer], HEAVY_UNITS - i)?;
                sealed = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.is_some_and(|h| h.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN));
                if sealed {
                    break;
                }
            }
            if !sealed {
                return Err(format!("a circuit's key that is not sealed after {MOST_CALLS} calls"));
            }
        }
        keys.insert(*digest, at);
        Ok(at)
    }

    /// Lamports for the accounts of the keys that [`Self::seal_circuits`] has still to make.
    pub fn circuits_cost(&self, m: &NetworkManifest) -> Result<u64, String> {
        use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_spend_key};
        let Some(p) = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1) else { return Ok(0) };
        let program = Pubkey::new_from_array(crate::config::decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)?);
        [l1_spend_key(), l1_clear_key()].into_iter().try_fold(0u64, |sum, (k, d)| {
            let at = Pubkey::find_program_address(&[wire::VK_SEED, &self.authority, &d], &program).0;
            let there = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.is_some_and(|h| !h.is_empty());
            Ok(sum + if there { 0 } else { self.rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + k.len())? })
        })
    }

    /// Seal the keys of the circuits of private notes, once for the network, by the key that opens its vault: whoever settles finds them under the manifest's names.
    pub fn seal_circuits(&self, m: &NetworkManifest) -> Result<(), String> {
        use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_spend_key};
        let Some(v) = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1).map(|p| &p.exit_verifier_hex) else { return Ok(()) };
        let verifier = crate::config::decode_hex_exact("exit_verifier_hex", v)?;
        [l1_spend_key(), l1_clear_key()].into_iter().try_for_each(|(k, d)| self.seal_circuit(&verifier, k, &d).map(|_| ()))
    }

    /// The sealed key of the circuit that `p` is of. Which one that is, is in the account's key, and both are known here.
    fn circuit_of(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_spend_key};
        let of = [l1_spend_key(), l1_clear_key()].into_iter().find(|k| k.1 == c.proof.vk_digest).ok_or("a proof of a circuit that this node does not know")?;
        self.seal_circuit(&c.verifier, of.0, &of.1)
    }

    fn stage(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        let (by, salt) = (self.payer()?.pubkey(), salt(&c.proof));
        Ok(Pubkey::find_program_address(&[wire::STAGE_SEED, by.as_ref(), &salt], &Pubkey::new_from_array(c.verifier)).0)
    }

    /// Have a proof checked beside no settlement: the account in which it is.
    pub(super) fn check_proof(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        let key = self.circuit_of(c)?;
        checked(&mut Direct(self), key, c)?.ok_or_else(|| "Solana did not take the check of a proof".into())
    }
}

/// Have the proof checked, from wherever its account is: whether it is, and where. Pieces go one after another, for the program takes them in order.
fn checked<R: L1Rpc>(by: &mut impl By<R>, key: Pubkey, c: &SlabCheck) -> Result<Option<Pubkey>, String> {
    let (p, at, payer) = (&c.proof, by.l1().stage(c)?, by.l1().payer()?.pubkey());
    let signer = |_: ()| AccountMeta::new(payer, true);
    let ix = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: Pubkey::new_from_array(c.verifier), accounts, data };
    let own = || vec![signer(()), rw(at)];
    for i in 0..2 * MOST_CALLS as u32 {
        let head = by.head(&at)?;
        let call = match &head {
            None => {
                let data = [&[wire::OP_INIT_STAGE][..], &salt(p), &p.statements_root, &p.batch_count.to_le_bytes(), &[p.security_tier], &(p.proof_bytes.len() as u32).to_le_bytes()].concat();
                Call::new(vec![ix(vec![signer(()), ro(key), rw(at), ro(SYSTEM)], data)], CALL_UNITS)
            }
            Some(h) => {
                let written = u32::from_le_bytes(bytes_at(h, wire::STAGE_WRITTEN)?) as usize;
                match h[wire::STAGE_PHASE] {
                    wire::PHASE_VERIFIED => return Ok(Some(at)),
                    wire::PHASE_WRITING if written < p.proof_bytes.len() => {
                        // The proof is between the check's state and its scratch, so the account has its whole size before the first piece. Each step has another number, so
                        // that no two transactions are one, and an attempt that sends them again does no harm.
                        if written == 0 {
                            let size = wire::slab_stage_size(h[wire::STAGE_TIER], h[wire::STAGE_LAYOUT], p.proof_bytes.len(), wire::stage_tail_len(h)).ok_or("a stage of no size")?;
                            let steps: Vec<Instruction> = (1..size.div_ceil(wire::MAX_RESIZE_STEP) as u32).map(|i| ix(own(), [&[wire::OP_WRITE_STAGE][..], &i.to_le_bytes()].concat())).collect();
                            let grown: Vec<Call> = steps.chunks(STEPS_AT_ONCE).map(|s| Call::new(s.to_vec(), CALL_UNITS)).collect();
                            if !by.send_all(&grown)? {
                                return Ok(None);
                            }
                        }
                        let end = p.proof_bytes.len().min(written + CHUNK);
                        Call::new(vec![ix(own(), [&[wire::OP_WRITE_STAGE][..], &(written as u32).to_le_bytes(), &p.proof_bytes[written..end]].concat())], CALL_UNITS)
                    }
                    wire::PHASE_WRITING => Call::new(vec![ix(vec![signer(()), ro(key), rw(at)], vec![wire::OP_FREEZE_STAGE])], HEAVY_UNITS),
                    // Each asks for other units than the one before, or L1 would take the two for one transaction.
                    _ => Call::new(vec![ix(vec![ro(key), rw(at)], [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &COUNTED.to_le_bytes()].concat())], HEAVY_UNITS - i),
                }
            }
        };
        if !by.send_all(&[call])? {
            return Ok(None);
        }
    }
    Err(format!("a proof whose check does not end after {} calls", 2 * MOST_CALLS))
}

impl<R: L1Rpc> Settling<'_, R> {
    /// The same beside this settlement.
    pub(super) fn checked(&mut self, c: &SlabCheck) -> Result<Option<Pubkey>, String> {
        let key = self.l1.circuit_of(c)?;
        checked(self, key, c)
    }

    /// The instructions that close the finished checks: their rent goes back to who paid it.
    pub(super) fn unchecked(&self, checks: &[SlabCheck]) -> Result<Vec<Instruction>, String> {
        let payer = self.l1.payer()?;
        let close = |c: &SlabCheck| Ok(Instruction { program_id: Pubkey::new_from_array(c.verifier), accounts: vec![signer(payer), rw(self.l1.stage(c)?)], data: vec![wire::OP_CLOSE_STAGE] });
        checks.iter().map(close).collect()
    }
}
