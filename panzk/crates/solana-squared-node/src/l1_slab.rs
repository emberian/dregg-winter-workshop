// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of owners' proofs by the slab verifier's program on L1, beside a batch's settlement ([`crate::l1_shown::SlabCheck`]).
//!
//! That program has a proof in an account at an address that its payer and the proof determine, and checks it in as many calls as it takes. Each call goes on from what is
//! there, so an attempt that stopped is gone on with by the next one. A proof whose check is finished stays until the batch is settled ([`Settling::unchecked`]).

use dsig_solana_wire::prover::{ProvedSlab, counted_cranks};

use super::settling::{CLOSED_AT_ONCE, Call, Settling, WRITE_UNITS};
use super::*;
use crate::l1_shown::SlabCheck;

/// Calls that a check may take. A spend takes some forty.
const MOST_CALLS: usize = 256;
/// Steps by which an account grows in one transaction.
const STAGE_STEPS: usize = 12;
/// The same in the one that makes the account. Solana runs 64 instructions in a transaction, those that programs call among them.
const STEPS_WITH_IT: usize = 48;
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

// A frozen owner may bring a proof independently of the circuits sealed at bootstrap.
fn proof_key(digest: [u8; 32]) -> Result<(&'static [u8], [u8; 32]), String> {
    if let Some(key) = l1_circuit_keys().into_iter().find(|k| k.1 == digest) {
        return Ok(key);
    }
    #[cfg(all(test, feature = "litesvm-backend"))]
    {
        use panzk_zkvm::solana_squared::frozen_escape::{leg_key, note_key};
        for (payload, id) in [note_key(), leg_key()] {
            if *id == digest {
                return Ok((payload.as_slice(), digest));
            }
        }
    }
    Err("a proof of a circuit that this node does not know".into())
}

impl<R: L1Rpc> VaultClient<R> {
    /// Lamports for the account of `vk_words` that [`Self::seal_key`] would still make.
    pub fn key_cost(&self, vk_words: &[u64]) -> Result<u64, String> {
        let (me, payload, digest) = (self.payer()?.pubkey(), sealed(vk_words), sealed_key_digest(vk_words));
        // An account has all of its rent from the call that makes it.
        let own = self.rpc.data_prefix(&self.pda(&[wire::VK_SEED, me.as_ref(), &digest]), wire::VK_HEADER_BYTES)?.is_some_and(|h| !h.is_empty());
        let there = own || self.sealer.filter(|k| *k != me).map(|by| self.sealed_by(&by, &digest, &payload)).transpose()?.flatten().is_some();
        if there { Ok(0) } else { self.rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + payload.len()) }
    }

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
            if head.is_none() {
                let data = [&[wire::OP_INIT_VK][..], digest, &(payload.len() as u32).to_le_bytes()].concat();
                self.send(&[ix([own(), vec![ro(SYSTEM)]].concat(), data)], &[payer], CALL_UNITS)?;
            }
            // One that is being checked has all of it.
            if head.as_ref().and_then(|h| h.get(wire::VK_PHASE)).is_none_or(|p| *p == wire::PHASE_WRITING) {
                self.write_bytes(program, at, payload)?;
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
        let of = proof_key(c.proof.vk_digest)?;
        self.seal_circuit(&c.verifier, of.0, &of.1)
    }

    pub(super) fn stage(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        let (by, salt) = (self.payer()?.pubkey(), salt(&c.proof));
        Ok(Pubkey::find_program_address(&[wire::STAGE_SEED, by.as_ref(), &salt], &Pubkey::new_from_array(c.verifier)).0)
    }

    /// Have a proof checked beside no settlement: the account in which it is.
    pub(super) fn check_proof(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        checked(&mut Direct(self), std::slice::from_ref(c))?.map(|at| at[0]).ok_or_else(|| "Solana did not take the check of a proof".into())
    }
}

/// A proof on its way through the verifier's program.
struct One<'a> {
    c: &'a SlabCheck,
    /// The sealed key of its circuit, and the account in which it is checked.
    key: Pubkey,
    at: Pubkey,
    /// What the account begins with before each call that checks, and after the last.
    heads: Option<Vec<Vec<u8>>>,
    /// How many calls that check went out before.
    asked: u32,
}

impl One<'_> {
    /// What can go out together next, from wherever the account is; nothing when the proof is checked.
    fn next<R: L1Rpc>(&mut self, by: &impl By<R>) -> Result<Vec<Call>, String> {
        let (p, at, key, payer) = (&self.c.proof, self.at, self.key, by.l1().payer()?.pubkey());
        let ix = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: Pubkey::new_from_array(self.c.verifier), accounts, data };
        let own = || vec![AccountMeta::new(payer, true), rw(at)];
        // Each step by which the account grows has another number, so that no two transactions are one.
        let grows = |i: usize| ix(own(), [&[wire::OP_WRITE_STAGE][..], &(i as u32).to_le_bytes()].concat());
        let Some(h) = by.head(&at, wire::STAGE_STATE_OFF)? else {
            let data = [&[wire::OP_INIT_STAGE][..], &salt(p), &p.statements_root, &p.batch_count.to_le_bytes(), &[p.security_tier], &(p.proof_bytes.len() as u32).to_le_bytes()].concat();
            let made = ix(vec![AccountMeta::new(payer, true), ro(key), rw(at), ro(SYSTEM)], data);
            // It grows for all of the proof's bytes at the least, and for more a step does nothing.
            let steps = 1..(p.proof_bytes.len() / wire::MAX_RESIZE_STEP + 1).min(STEPS_WITH_IT);
            return Ok(vec![Call::new(std::iter::once(made).chain(steps.map(grows)).collect(), CALL_UNITS)]);
        };
        match h[wire::STAGE_PHASE] {
            wire::PHASE_VERIFIED => Ok(vec![]),
            wire::PHASE_WRITING => {
                let size = wire::slab_stage_size(h[wire::STAGE_TIER], h[wire::STAGE_LAYOUT], p.proof_bytes.len(), wire::stage_tail_len(&h)).ok_or("a stage of no size")?;
                let has = by.head(&at, size)?.ok_or("the account of a proof is gone")?;
                if has.len() < size {
                    // It has its whole size before the first piece.
                    let steps: Vec<Instruction> = (has.len() / wire::MAX_RESIZE_STEP..size.div_ceil(wire::MAX_RESIZE_STEP)).map(grows).collect();
                    return Ok(steps.chunks(STAGE_STEPS).map(|s| Call::new(s.to_vec(), CALL_UNITS)).collect());
                }
                let from = wire::stage_payload_off_for_tier(p.security_tier).ok_or("a proof of no tier")?;
                let written = u32::from_le_bytes(bytes_at(&h, wire::STAGE_WRITTEN)?) as usize;
                let last = p.proof_bytes.chunks(CHUNK).count() - 1;
                let missing = p.proof_bytes.chunks(CHUNK).enumerate().filter(|(i, piece)| has[from + i * CHUNK..][..piece.len()] != **piece || *i == last && written < p.proof_bytes.len());
                let pieces: Vec<Call> =
                    missing.map(|(i, piece)| Call::new(vec![ix(own(), [&[wire::OP_WRITE_STAGE][..], &((i * CHUNK) as u32).to_le_bytes(), piece].concat())], WRITE_UNITS)).collect();
                Ok(if pieces.is_empty() { vec![Call::new(vec![ix(vec![AccountMeta::new(payer, true), ro(key), rw(at)], vec![wire::OP_FREEZE_STAGE])], HEAVY_UNITS)] } else { pieces })
            }
            _ => {
                if self.heads.is_none() {
                    let payload = proof_key(p.vk_digest)?.0;
                    self.heads = Some(counted_cranks(payload, p, COUNTED.into()).map_err(|e| format!("a proof that does not check: {e}"))?);
                }
                let heads = self.heads.as_ref().expect("just made");
                // Where it is not among them, the next call says.
                let left = heads.iter().rposition(|x| **x == h[wire::STAGE_TIER..wire::STAGE_STATE_OFF]).map_or(1, |n| heads.len() - 1 - n);
                let crank = || ix(vec![ro(key), rw(at)], [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &COUNTED.to_le_bytes()].concat());
                // Each asks for other units than any other of this account, or L1 would take two for one transaction.
                self.asked += left as u32;
                let asked = self.asked;
                Ok((0..left as u32).map(|i| Call::new(vec![crank()], HEAVY_UNITS - (asked - i) % 20_000)).collect())
            }
        }
    }
}

/// Have the proofs checked, from wherever their accounts are: whether they are, and where. What can go out together does, of each and of all of them: the pieces, which the program takes in any order, and
/// then the calls that check, of which each goes on from the one before and it is known here how many it takes. So any number of proofs take some blocks, and not some for each of them, nor one for each
/// of its hundred transactions, while every later batch waits.
fn checked<R: L1Rpc>(by: &mut (impl By<R> + Sync), all: &[SlabCheck]) -> Result<Option<Vec<Pubkey>>, String> {
    let mut all = all.iter().map(|c| Ok(One { c, key: by.l1().circuit_of(c)?, at: by.l1().stage(c)?, heads: None, asked: 0 })).collect::<Result<Vec<_>, String>>()?;
    for _ in 0..MOST_CALLS {
        // Each reads its account, and one of them is reckoned with here before its check. None waits for another's answer.
        let (seen, mut calls) = (&*by, vec![]);
        let next: Vec<Result<Vec<Call>, String>> = std::thread::scope(|s| {
            let work: Vec<_> = all.iter_mut().map(|one| s.spawn(move || one.next(seen))).collect();
            work.into_iter().map(|w| w.join().unwrap_or_else(|_| Err("a thread that looked after a proof panicked".into()))).collect()
        });
        for some in next {
            calls.extend(some?);
        }
        if calls.is_empty() {
            return Ok(Some(all.iter().map(|one| one.at).collect()));
        }
        if !by.send_all(&calls)? {
            return Ok(None);
        }
    }
    Err(format!("proofs whose check does not end after {MOST_CALLS} turns"))
}

impl<R: L1Rpc> Settling<'_, R> {
    /// The first of `checks`, which nobody has read yet, that go through the program together: their accounts, or `None` where L1 did not take one. One does always, for that much every settler has
    /// ([`MOST_LENT`]), and as many more as this one has the rent of now.
    pub(super) fn checked(&mut self, checks: &[SlabCheck]) -> Result<Option<Vec<Pubkey>>, String> {
        let l1 = self.l1;
        let ats = checks.iter().map(|c| l1.stage(c)).collect::<Result<Vec<_>, _>>()?;
        // What an earlier attempt lent for some of them is there already.
        let lent = l1.rpc.heads(&ats, 0)?.iter().flatten().count() as u64;
        let has = l1.balance(&l1.payer()?.pubkey().to_bytes())?.saturating_sub(SETTLING_FEES);
        let n = lent + has / l1.rpc.rent_exempt_minimum(MOST_OF_NOTES)?.max(1);
        checked(self, &checks[..checks.len().min(n.max(1) as usize)])
    }

    /// Close those of `checks` that are there, which the claims' account has read. An attempt can have stopped before it did, and whoever has no more than every settler has would lack their rent for the
    /// next. What comes of it is seen by those.
    pub(super) fn close(&mut self, checks: &[SlabCheck]) {
        let at: Vec<Pubkey> = checks.iter().filter_map(|c| self.l1.stage(c).ok()).collect();
        let there = if at.is_empty() { vec![] } else { self.l1.rpc.heads(&at, 0).unwrap_or_default() };
        let left: Vec<Instruction> = self.unchecked(checks).unwrap_or_default().into_iter().zip(there).filter(|(_, a)| a.is_some()).map(|(c, _)| c).collect();
        for some in left.chunks(CLOSED_AT_ONCE) {
            let _ = self.sent_all(&[Call::new(some.to_vec(), CALL_UNITS)], false);
        }
    }

    /// The instructions that close the finished checks: their rent goes back to who paid it.
    pub(super) fn unchecked(&self, checks: &[SlabCheck]) -> Result<Vec<Instruction>, String> {
        let payer = self.l1.payer()?;
        let close = |c: &SlabCheck| Ok(Instruction { program_id: Pubkey::new_from_array(c.verifier), accounts: vec![signer(payer), rw(self.l1.stage(c)?)], data: vec![wire::OP_CLOSE_STAGE] });
        checks.iter().map(close).collect()
    }
}
