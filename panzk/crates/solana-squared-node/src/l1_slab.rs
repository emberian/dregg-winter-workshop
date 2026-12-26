// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of owners' proofs by the slab verifier's program on L1, beside a batch's settlement ([`crate::l1_shown::SlabCheck`]).
//!
//! That program has a proof in an account at an address that its payer and the proof determine, and checks it in as many calls as it takes. Each call goes on from what is
//! there, so an attempt that stopped is gone on with by the next one. A proof whose check is finished stays until the batch is settled ([`Settling::unchecked`]).

use dsig_solana_wire::prover::{ProvedSlab, counted_cranks};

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
    /// The first `len` bytes of an account, after all that this did.
    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String>;
    /// Whether L1 took all of them.
    fn send_all(&mut self, all: &[Call]) -> Result<bool, String>;
}

impl<R: L1Rpc> By<R> for Settling<'_, R> {
    fn l1(&self) -> &VaultClient<R> {
        self.l1
    }

    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        self.now(account, len)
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

    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        Ok(self.0.rpc.data_prefix(account, len)?.filter(|h| !h.is_empty()))
    }

    fn send_all(&mut self, all: &[Call]) -> Result<bool, String> {
        all.iter().try_for_each(|c| self.0.send(&c.instructions, &[self.0.payer()?], c.units).map(drop)).map(|()| true)
    }
}

fn salt(p: &ProvedSlab) -> [u8; 32] {
    HostKeccak256.keccak256(&p.proof_bytes)
}

/// The keys of the circuits of private notes as the slab verifier on Solana seals them.
fn l1_circuit_keys() -> [(&'static [u8], [u8; 32]); 3] {
    use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_flow_key, l1_spend_key};
    [l1_spend_key(), l1_clear_key(), l1_flow_key()]
}

impl<R: L1Rpc> VaultClient<R> {
    /// The sealed key `payload`, a circuit's with the digest `digest`, of the slab verifier's program at `verifier`; made unless it is there.
    pub fn seal_circuit(&self, verifier: &Address, payload: &[u8], digest: &[u8; 32]) -> Result<Pubkey, String> {
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        if let Some(k) = keys.get(digest) {
            return Ok(*k);
        }
        let at = self.sealed_circuit(verifier, payload, digest)?;
        keys.insert(*digest, at);
        Ok(at)
    }

    /// The same, for whoever has [`Self::keys`] in hand.
    fn sealed_circuit(&self, verifier: &Address, payload: &[u8], digest: &[u8; 32]) -> Result<Pubkey, String> {
        let (payer, program) = (self.payer()?, Pubkey::new_from_array(*verifier));
        let of = |by: &Address| Pubkey::find_program_address(&[wire::VK_SEED, by, digest], &program).0;
        // One that the network's own key has sealed is as good: the program sealed it under the digest of what it is.
        let theirs = of(&self.authority);
        if self.rpc.data_prefix(&theirs, wire::VK_HEADER_BYTES)?.is_some_and(|h| h.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN)) {
            return Ok(theirs);
        }
        let at = of(&payer.pubkey().to_bytes());
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let own = || vec![signer(payer), rw(at)];
        let head = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty());
        if head.as_ref().and_then(|h| h.get(wire::VK_PHASE)) != Some(&wire::PHASE_FROZEN) {
            let written = match &head {
                Some(h) => u32::from_le_bytes(bytes_at(h, wire::VK_WRITTEN)?) as usize,
                None => {
                    let data = [&[wire::OP_INIT_VK][..], digest, &(payload.len() as u32).to_le_bytes()].concat();
                    self.send(&[ix([own(), vec![ro(SYSTEM)]].concat(), data)], &[payer], CALL_UNITS)?;
                    0
                }
            };
            self.write_bytes(program, at, payload, written)?;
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
        Ok(at)
    }

    /// Lamports for the accounts of the keys that [`Self::seal_circuits`] has still to make.
    pub fn circuits_cost(&self, m: &NetworkManifest) -> Result<u64, String> {
        let Some(p) = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1) else { return Ok(0) };
        let program = Pubkey::new_from_array(crate::config::decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)?);
        l1_circuit_keys().into_iter().try_fold(0u64, |sum, (k, d)| {
            let at = Pubkey::find_program_address(&[wire::VK_SEED, &self.authority, &d], &program).0;
            let there = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.is_some_and(|h| !h.is_empty());
            Ok(sum + if there { 0 } else { self.rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + k.len())? })
        })
    }

    /// Seal the keys of the circuits of private notes, once for the network, by the key that opens its vault: whoever settles finds them under the manifest's names.
    pub fn seal_circuits(&self, m: &NetworkManifest) -> Result<(), String> {
        let Some(v) = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1).map(|p| &p.exit_verifier_hex) else { return Ok(()) };
        let verifier = crate::config::decode_hex_exact("exit_verifier_hex", v)?;
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        // Each is an account that is written from its beginning to its end, a transaction after the other, and none waits for another's.
        let sealed: Vec<_> = std::thread::scope(|s| {
            let work = l1_circuit_keys().map(|(k, d)| s.spawn(move || self.sealed_circuit(&verifier, k, &d).map(|at| (d, at))));
            work.into_iter().map(|w| w.join().unwrap_or_else(|_| Err("a thread that sealed a circuit panicked".into()))).collect()
        });
        for r in sealed {
            let (digest, at) = r?;
            keys.insert(digest, at);
        }
        Ok(())
    }

    /// The sealed key of the circuit that `p` is of. Which one that is, is in the account's key, and all are known here.
    fn circuit_of(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        let of = l1_circuit_keys().into_iter().find(|k| k.1 == c.proof.vk_digest).ok_or("a proof of a circuit that this node does not know")?;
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

/// Have the proof checked, from wherever its account is: whether it is, and where. What can go out together does: the pieces, which the program takes in any order, and then the calls that check, of
/// which each goes on from the one before and it is known here how many it takes. So a proof takes some blocks, and not one for each of its hundred transactions while every later batch waits.
fn checked<R: L1Rpc>(by: &mut impl By<R>, key: Pubkey, c: &SlabCheck) -> Result<Option<Pubkey>, String> {
    let (p, at, payer) = (&c.proof, by.l1().stage(c)?, by.l1().payer()?.pubkey());
    let signer = |_: ()| AccountMeta::new(payer, true);
    let ix = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: Pubkey::new_from_array(c.verifier), accounts, data };
    let own = || vec![signer(()), rw(at)];
    let mut heads = None;
    // Each call that checks asks for other units than any other, or L1 would take two for one transaction.
    let mut others = 0;
    for _ in 0..MOST_CALLS {
        let calls = match &by.head(&at, wire::STAGE_STATE_OFF)? {
            None => {
                let data = [&[wire::OP_INIT_STAGE][..], &salt(p), &p.statements_root, &p.batch_count.to_le_bytes(), &[p.security_tier], &(p.proof_bytes.len() as u32).to_le_bytes()].concat();
                vec![Call::new(vec![ix(vec![signer(()), ro(key), rw(at), ro(SYSTEM)], data)], CALL_UNITS)]
            }
            Some(h) => match h[wire::STAGE_PHASE] {
                wire::PHASE_VERIFIED => return Ok(Some(at)),
                wire::PHASE_WRITING => {
                    let size = wire::slab_stage_size(h[wire::STAGE_TIER], h[wire::STAGE_LAYOUT], p.proof_bytes.len(), wire::stage_tail_len(h)).ok_or("a stage of no size")?;
                    let has = by.head(&at, size)?.ok_or("the account of a proof is gone")?;
                    if has.len() < size {
                        // It has its whole size before the first piece. Each step has another number, so that no two transactions are one.
                        let steps: Vec<Instruction> = ((has.len() / wire::MAX_RESIZE_STEP) as u32..size.div_ceil(wire::MAX_RESIZE_STEP) as u32).map(|i| ix(own(), [&[wire::OP_WRITE_STAGE][..], &i.to_le_bytes()].concat())).collect();
                        steps.chunks(STEPS_AT_ONCE).map(|s| Call::new(s.to_vec(), CALL_UNITS)).collect()
                    } else {
                        let from = wire::stage_payload_off_for_tier(p.security_tier).ok_or("a proof of no tier")?;
                        let written = u32::from_le_bytes(bytes_at(h, wire::STAGE_WRITTEN)?) as usize;
                        let last = p.proof_bytes.chunks(CHUNK).count() - 1;
                        let missing = p.proof_bytes.chunks(CHUNK).enumerate().filter(|(i, piece)| has[from + i * CHUNK..][..piece.len()] != **piece || *i == last && written < p.proof_bytes.len());
                        let pieces: Vec<Call> =
                            missing.map(|(i, piece)| Call::new(vec![ix(own(), [&[wire::OP_WRITE_STAGE][..], &((i * CHUNK) as u32).to_le_bytes(), piece].concat())], CALL_UNITS)).collect();
                        if pieces.is_empty() { vec![Call::new(vec![ix(vec![signer(()), ro(key), rw(at)], vec![wire::OP_FREEZE_STAGE])], HEAVY_UNITS)] } else { pieces }
                    }
                }
                _ => {
                    if heads.is_none() {
                        let payload = l1_circuit_keys().into_iter().find(|k| k.1 == p.vk_digest).ok_or("a proof of a circuit that this node does not know")?.0;
                        heads = Some(counted_cranks(payload, p, COUNTED.into()).map_err(|e| format!("a proof that does not check: {e}"))?);
                    }
                    let heads = heads.as_ref().expect("just made");
                    // Where it is not among them, the next call says.
                    let left = heads.iter().rposition(|x| **x == h[wire::STAGE_TIER..wire::STAGE_STATE_OFF]).map_or(1, |n| heads.len() - 1 - n);
                    let crank = || ix(vec![ro(key), rw(at)], [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &COUNTED.to_le_bytes()].concat());
                    others += left as u32;
                    (0..left as u32).map(|i| Call::new(vec![crank()], HEAVY_UNITS - (others - i) % 20_000)).collect()
                }
            },
        };
        if !by.send_all(&calls)? {
            return Ok(None);
        }
    }
    Err(format!("a proof whose check does not end after {MOST_CALLS} turns"))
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
