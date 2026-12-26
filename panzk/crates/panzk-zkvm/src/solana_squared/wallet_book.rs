// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wallets of ML-DSA-65 devices under a book's key (Lean `PanZk.Bushel.PqQuorumWallet`, definition by definition).
//!
//! The account's key is the wallets' book ([`VkDesc::WalletBook`](super::evidence::VkDesc)), the same for all that chose it, and the wallet is in the account's commitment ([`commitment`]): its
//! guardians, posters, recovery and delay, and the devices in force. The machine is [`guarded_wallet`](super::guarded_wallet)'s. An address is of the key and the first commitment, so it is of one first wallet.
//!
//! * [`Shown`] is what a proof of the book is of: a leg, and the wallet's step in it (Lean `Shows`). In a live ledger the committee makes the step itself; out of a frozen vault L1 asks for a finished check of the proof, under
//!   the account's own key ([`Exit`], `dsig_solana_wire::wind_out::PROVED`).
//! * [`InPlace`] takes a wallet that is under the digest of its own keyset to the book's key, at the address it has. [`MoveOver`] takes all that a wallet with guardians holds to a new account, because
//!   nobody who judges a change of key sees which devices such a wallet has (Lean `moves_in_place`, `moves_over`).

use std::sync::OnceLock;

use dsig_field::keccak::shake256;
use dsig_solana_wire::claim_run::book_vk;
use dsig_solana_wire::wind_out::exit_leg;
use pqtr_sched::{Commitment, Release};

use super::guarded_wallet::{Approval, Devices, Formula, Move, Policy, Slot, State, WalletLeg, event};
use super::pq_wallet::{DeviceKeys, Keyset, SigClaim, SignedApproval};
use super::step::claims::{consent_digest, leg_blocks};
use super::step::{Auth, LIMIT, Moves, Root, StepLeg, chain, home_of, narrow, short, wide};
use super::{Digest, LegStatement, NATIVE};
use crate::mldsa_book::{SIG_CELLS, lay};
use crate::sem_vm::{SemExecution, SemOutcome, SemVmProgram, StateAbi};

/// The program that checks a wallet leg, emitted from Lean `WalletBook.walletBook`.
pub fn wallet_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../artifacts/sem_vm/solana_squared_wallet.semstate"))
            .expect("the emitted wallets' book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 0, nouts: 0 }));
        b
    })
}

/// The last block of a commitment (Lean `walletTag`).
const TAG: Root = [22, 0, 0, 0];

/// What a device goes by: the first 32 of the 64 bytes that FIPS 204 hashes its key to, as the ledger names a digest (Lean `deviceName`).
pub fn device_name(pk: &[u8]) -> Digest {
    let mut tr = [0; 64];
    shake256(pk, &mut tr);
    let mut d = [0; 50];
    d[..32].copy_from_slice(&tr[..32]);
    d
}

fn named(d: &Digest) -> Result<Root, String> {
    narrow(d).ok_or_else(|| "a device by another digest than its name".into())
}

/// The blocks of a keyset (Lean `keysetBlocks`).
pub fn keyset_blocks(d: &Devices) -> Result<Vec<Root>, String> {
    let head = [d.need as u64, d.freeze as u64, d.keys.len() as u64, 0];
    std::iter::once(Ok(head)).chain(d.keys.iter().map(named)).collect()
}

fn slot_blocks(x: &Slot) -> Result<(Root, Option<Root>), String> {
    Ok(match &x.request {
        None => ([0, x.count, 0, 0], None),
        Some(r) => ([1, x.count, r.lane, r.posted_at], Some(chain(&keyset_blocks(&r.devices)?))),
    })
}

/// The commitment concatenates only occupied blocks. Memory reserves two blocks per poster.
pub fn slots_blocks(s: &State) -> Result<Vec<Root>, String> {
    let mut b = Vec::with_capacity(s.slots.len());
    for x in &s.slots {
        let (head, extra) = slot_blocks(x)?;
        b.push(head);
        b.extend(extra);
    }
    Ok(b)
}

/// The blocks of a state (Lean `stateBlocks`).
pub fn state_blocks(s: &State) -> Result<[Root; 3], String> {
    let rest = [s.keyset_epoch, s.freeze_epoch, s.frozen as u64, s.slots.len() as u64];
    Ok([chain(&keyset_blocks(&s.devices)?), chain(&slots_blocks(s)?), rest])
}

fn formula_blocks(f: &Formula, out: &mut Vec<Root>) {
    match f {
        Formula::Guardian(i) => out.push([0, *i as u64, 0, 0]),
        Formula::After(t) => out.push([1, *t, 0, 0]),
        Formula::Threshold(k, l) => {
            out.push([2, *k as u64, l.len() as u64, 0]);
            l.iter().for_each(|f| formula_blocks(f, out));
        }
    }
}

/// The guardians', the posters' and the formula's blocks.
pub fn policy_lists(p: &Policy) -> Result<[Vec<Root>; 3], String> {
    let root = |r: &[u8; 32]| std::array::from_fn(|i| u64::from_le_bytes(r[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    let guardians = p.guardians.iter().flat_map(|g| [[g.member as u64, g.chain_id, g.epoch, g.count as u64], root(&g.root)]).collect();
    let mut formula = Vec::new();
    formula_blocks(&p.recovery, &mut formula);
    Ok([guardians, p.posters.iter().map(named).collect::<Result<_, _>>()?, formula])
}

/// The blocks of a policy (Lean `policyBlocks`).
pub fn policy_blocks(p: &Policy) -> Result<[Root; 4], String> {
    let [g, d, f] = policy_lists(p)?.map(|l| chain(&l));
    Ok([g, d, f, [p.guardians.len() as u64, p.posters.len() as u64, p.delay, 0]])
}

/// **The commitment of a wallet's account** (Lean `commit`). It says who the devices are, so it is not one that hides them.
pub fn commitment(p: &Policy, s: &State) -> Result<Root, String> {
    if s.slots.len() != p.posters.len() {
        return Err("a slot for each poster".into());
    }
    let [devices, slots, rest] = state_blocks(s)?;
    Ok(chain(&[chain(&policy_blocks(p)?), devices, slots, rest, TAG]))
}

/// A wallet that nobody but its devices changes (Lean `alone`).
pub fn alone() -> Policy {
    Policy { guardians: vec![], posters: vec![], recovery: Formula::Threshold(1, vec![]), delay: 0 }
}

/// The address of the wallet's account under the book with the key `book`.
pub fn address(book: &[u8; 32], p: &Policy, s: &State, number: u64) -> Result<Root, String> {
    Ok(home_of(&book_vk(book), None, &commitment(p, s)?, number))
}

/// **What a proof of the book is of**: the blocks of a leg, and the step that the wallet makes in it. A prover of the book takes this and the devices' signatures.
#[derive(Clone, Debug)]
pub struct Shown {
    pub leg: [Root; 8],
    pub step: WalletLeg,
}

impl Shown {
    /// Of a leg in a ledger with the name `inst`, of an account under `vk`.
    pub fn live(inst: &Root, vk: &Digest, st: &LegStatement, step: WalletLeg) -> Self {
        Shown { leg: leg_blocks(inst, vk, st), step }
    }

    /// The statement: what L1 compares a finished check with, and what the devices sign ([`wide`]).
    pub fn digest(&self) -> Root {
        chain(&self.leg)
    }

    /// Lean `Shows`. The claims are those that stripped signatures leave.
    pub fn check(&self, keys: &DeviceKeys) -> Result<Vec<SigClaim>, String> {
        self.checked_step(keys).map(|(_, claims)| claims)
    }

    fn checked_step(&self, keys: &DeviceKeys) -> Result<(State, Vec<SigClaim>), String> {
        let [_, _, after, moves, before, _, _, tail] = &self.leg;
        if tail[0] != 1 || tail[3] != 0 || moves[3] != 0 {
            return Err("not a leg".into());
        }
        if commitment(&self.step.policy, &self.step.before)? != *before {
            return Err("not the wallet's state".into());
        }
        let funds = moves[0] != 0 || (moves[1] != NATIVE && moves[2] != 0);
        let (next, claims) = self.step.makes(keys, tail[2], &wide(&self.digest()), funds)?;
        if commitment(&self.step.policy, &next)? != *after {
            return Err("the wallet's state after".into());
        }
        Ok((next, claims))
    }
}

/// A leg out of a frozen vault (Lean `outLeg`). The account has had `legs` since the freeze, and `nonce` counts them on from its record's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exit {
    pub vault: [u8; 32],
    /// The digest of the book's sealed key.
    pub book: [u8; 32],
    pub key: Root,
    pub to: [u8; 32],
    /// None for a leg that changes the wallet alone, as one that ends a recovery does.
    pub lamports: u64,
    pub nonce: u64,
    /// The ledger's slot: its last one, and as many as Solana has had since the last settlement.
    pub slot: u64,
}

impl Exit {
    /// The digest of the leg from the commitment `before` to `after`.
    pub fn digest(&self, before: &Root, after: &Root) -> Root {
        exit_leg(&self.vault, &self.key, &book_vk(&self.book), &self.to, before, after, self.lamports, self.nonce, self.slot)
    }

    fn blocks(&self, before: &Root, after: &Root) -> [Root; 8] {
        let of = |k: &[u8; 32]| short(&super::solana_key(k));
        let (vault, to) = (of(&self.vault), of(&self.to));
        let tx = chain(&[vault, self.key, to, [12, 0, 0, 0]]);
        [tx, self.key, *after, [self.lamports.wrapping_neg(), 0, 0, 0], *before, book_vk(&self.book), vault, [1, self.nonce, self.slot, 0]]
    }

    /// What the book's proof is of, when the wallet makes `step` in this leg. The commitment after is what L1 is told beside the proof.
    pub fn shown(&self, step: WalletLeg) -> Result<Shown, String> {
        if self.lamports >= LIMIT {
            return Err("an amount".into());
        }
        let before = commitment(&step.policy, &step.before)?;
        let after = commitment(&step.policy, &step.before.next(&step.policy, self.slot, &step.action)?)?;
        let shown = Shown { leg: self.blocks(&before, &after), step };
        if shown.digest() != self.digest(&before, &after) {
            return Err("another statement than L1's".into());
        }
        Ok(shown)
    }
}

/// **A wallet of devices goes under the book's key where it is** (Lean `moves_in_place`): a leg that leaves the wallet's commitment, and a change of key. The devices sign both; the address, the balances, the
/// floor and all that names the account stay.
#[derive(Clone, Debug)]
pub struct InPlace {
    pub key: Root,
    pub book: [u8; 32],
    pub policy: Policy,
    pub state: State,
}

impl InPlace {
    /// The wallet of the devices that `keyset` has, whose keys are `pks` in its order. Fewer may freeze it if `freeze` says so.
    pub fn of(key: Root, book: [u8; 32], keyset: &Keyset, pks: &[Vec<u8>], freeze: u8, policy: Policy) -> Result<Self, String> {
        let same = pks.len() == keyset.devices.len() && pks.iter().zip(&keyset.devices).all(|(pk, d)| super::pq_wallet::device_digest(pk) == *d);
        if !same {
            return Err("the keys are not the keyset's, in its order".into());
        }
        let devices = Devices { keys: pks.iter().map(|pk| device_name(pk)).collect(), need: keyset.need, freeze };
        if !devices.well_formed() {
            return Err("a quorum the devices cannot make".into());
        }
        let state = State::new(&policy, devices);
        commitment(&policy, &state)?;
        Ok(InPlace { key, book, policy, state })
    }

    /// The key it goes to, which the ledger has to have registered.
    pub fn next(&self) -> Root {
        book_vk(&self.book)
    }

    /// The first step: the leg, for a transaction that somebody pays for. The devices sign its digest ([`Batch::leg_digest`](super::step::Batch::leg_digest)).
    pub fn leg(&self) -> Result<StepLeg, String> {
        Ok(StepLeg { key: self.key, commitment: commitment(&self.policy, &self.state)?, moves: Moves::default(), auth: Auth::Claimed })
    }

    /// The second: what the devices sign for the change of key ([`Batch::upgrade`](super::step::Batch::upgrade)), when the account has come to `nonce` in the ledger `inst`. Not before the first is in the ledger: a
    /// wallet that got the key with another commitment is nobody's.
    pub fn consent(&self, inst: &Root, nonce: u64) -> Digest {
        consent_digest(inst, &self.key, &self.next(), nonce)
    }
}

/// **All that a wallet holds goes to an account under the book's key** (Lean `moves_over`), in one transaction with a leg of each. The new account is made first, with its first commitment.
#[derive(Clone, Debug)]
pub struct MoveOver {
    pub from: Root,
    pub to: Root,
    pub book: [u8; 32],
    pub policy: Policy,
    pub state: State,
}

impl MoveOver {
    /// From the account `from`, whose wallet is `policy` and `state` under its own policy's key. `name` gives the name of a device or poster that goes by its old digest there; the guardians and the formula
    /// stay. A request that stands is not taken along: its poster asks again.
    pub fn of(from: Root, book: [u8; 32], policy: &Policy, state: &State, name: &dyn Fn(&Digest) -> Option<Digest>, number: u64) -> Result<Self, String> {
        let names = |l: &[Digest]| l.iter().map(|d| name(d).ok_or("a device whose key is not known here")).collect::<Result<Vec<_>, _>>();
        if state.frozen {
            return Err("a frozen wallet spends nothing: unfreeze it first".into());
        }
        let policy = Policy { posters: names(&policy.posters)?, ..policy.clone() };
        let state = State::new(&policy, Devices { keys: names(&state.devices.keys)?, ..state.devices.clone() });
        let to = address(&book, &policy, &state, number)?;
        Ok(MoveOver { from, to, book, policy, state })
    }

    /// The two legs, `held` being what the old account has and `before` its commitment, which stays. A leg moves lamports and one other asset; a wallet with more goes in as many transactions.
    pub fn legs(&self, held: Moves, before: Root) -> Result<[StepLeg; 2], String> {
        let out = |n: i64| if (0..LIMIT as i64).contains(&n) { Ok(-n) } else { Err("an amount") };
        let gone = Moves { lamports: out(held.lamports)?, asset: held.asset, amount: out(held.amount)? };
        Ok([
            StepLeg { key: self.from, commitment: before, moves: gone, auth: Auth::Claimed },
            StepLeg { key: self.to, commitment: commitment(&self.policy, &self.state)?, moves: held, auth: Auth::Claimed },
        ])
    }
}

// --- The book's memory ---

/// Cells of the table of roots and of what is before it (Lean `cRoots`).
const ROOTS: usize = 64;
const FIXED: usize = ROOTS + 128;
/// No run comes near it.
const FUEL: u64 = 1 << 32;

/// The memory of a run, a cell two words. What is put in it begins at a multiple of eight cells.
struct Memory(Vec<u64>);

impl Memory {
    fn room(&mut self, cells: usize) -> usize {
        let at = self.0.len() / 2;
        self.0.resize(2 * (at + cells.next_multiple_of(8)), 0);
        at
    }

    fn put(&mut self, cell: usize, words: &[u64]) {
        self.0[2 * cell..2 * cell + words.len()].copy_from_slice(words);
    }

    fn list(&mut self, l: &[Root]) -> usize {
        let at = self.room(2 * l.len());
        l.iter().enumerate().for_each(|(i, x)| self.put(at + 2 * i, x));
        at
    }

    /// The first words of Keccak-f of a message of one block, laid at `cell`: with the domain's byte after it, of Keccak-256 here.
    fn hash(&mut self, cell: usize, message: &[u8]) -> Root {
        let mut b = [0u8; 200];
        b[..message.len()].copy_from_slice(message);
        b[message.len()] = 1;
        b[135] |= 0x80;
        let mut st = std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")));
        dsig_field::keccak::keccak_f(&mut st);
        self.put(cell, &st[..21]);
        std::array::from_fn(|i| st[i])
    }

    /// Devices as `quorum` reads them, from `at` on, with the signatures of `d` that some of them made.
    fn devices<'a>(&mut self, at: usize, names: &[Digest], signature: impl Fn(usize) -> Option<&'a [u8]>, d: &Root, keys: &DeviceKeys, roots: &[u64; 256]) -> Result<(), String> {
        for (i, name) in names.iter().enumerate() {
            self.put(at + 4 * i, &named(name)?);
            if let Some(s) = signature(i) {
                let laid = lay(&keys.get(name)?.pk.bytes, d, s, roots).ok_or("a signature that the book does not take")?;
                let p = self.room(SIG_CELLS);
                self.put(p, &laid);
                self.put(at + 4 * i + 2, &[1, p as u64]);
            }
        }
        Ok(())
    }

    /// A keyset: its numbers, and then its devices.
    fn keyset(&mut self, k: &Devices, signed: &SignedApproval, d: &Root, keys: &DeviceKeys, roots: &[u64; 256]) -> Result<u64, String> {
        let at = self.room(4 + 4 * k.keys.len());
        self.put(at, &keyset_blocks(k)?[0]);
        let signature = |i| signed.iter().find(|s| s.0 as usize == i).map(|(_, s)| s.as_slice());
        self.devices(at + 4, &k.keys, signature, d, keys, roots)?;
        Ok(at as u64)
    }

    fn slots(&mut self, s: &State) -> Result<u64, String> {
        let at = self.room(4 * s.slots.len());
        for (i, x) in s.slots.iter().enumerate() {
            let (head, extra) = slot_blocks(x)?;
            self.put(at + 4 * i, &head);
            if let Some(root) = extra {
                self.put(at + 4 * i + 2, &root);
            }
        }
        Ok(at as u64)
    }

    /// A release of the event of `lane`, with its hashes (Lean `releaseProg`, `climbProg`).
    fn release(&mut self, g: &Commitment, lane: u64, r: &Release) -> u64 {
        let words = |b: &[u8]| b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect::<Vec<_>>();
        let (at, path) = (self.room(48), self.room(16 * r.path.siblings.len()));
        self.put(at, &words(&r.seed[..]));
        self.put(at + 4, &words(&r.key_hash));
        self.put(at + 6, &[r.path.index as u64, path as u64]);
        let bytes = |x: &Root| x.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let seed = self.hash(at + 16, &r.seed[..]);
        let leaf = [&b"pqtr/v2/slot-leaf"[..], &g.member.to_le_bytes(), &[0], b"pqtr/v1/slot", &g.chain_id.to_le_bytes(), &g.epoch.to_le_bytes(), &lane.to_le_bytes(), &[0; 4], &bytes(&seed), &r.key_hash].concat();
        let mut h = self.hash(at + 32, &leaf);
        let mut i = r.path.index;
        for (level, o) in r.path.siblings.iter().enumerate() {
            let cell = path + 16 * level;
            self.put(cell, &words(&o[..]));
            let (l, r) = if i % 2 == 0 { (bytes(&h), o.to_vec()) } else { (o.to_vec(), bytes(&h)) };
            h = self.hash(cell + 2, &[&b"pqtr/v1/node"[..], &l, &r].concat());
            i /= 2;
        }
        at as u64
    }

    /// The three list digests and the header of a policy.
    fn policy(&mut self, p: &Policy) -> Result<u64, String> {
        Ok(self.list(&policy_blocks(p)?) as u64)
    }
}

impl Shown {
    /// The memory with which the wallets' book runs on [`Self::digest`]. The leg has been checked, and its signatures are in it.
    pub fn memory(&self, keys: &DeviceKeys) -> Result<Vec<u64>, String> {
        let (after, claims) = self.checked_step(keys)?;
        if !claims.is_empty() {
            return Err("a proof of the book is made of the signatures, not of what stands for them".into());
        }
        let (step, d) = (&self.step, self.digest());
        let (policy, before) = (&step.policy, &step.before);
        let (roots, none) = (crate::mldsa_book::roots(), Vec::new());
        let signed = if let Approval::Signed(a) = &step.approval { a } else { &none };
        let mut m = Memory(vec![0; 2 * FIXED]);
        self.leg.iter().enumerate().for_each(|(i, b)| m.put(2 * i, b));
        m.put(16, &chain(&policy_blocks(policy)?));
        for (at, s) in [(18, before), (24, &after)] {
            state_blocks(s)?.iter().enumerate().for_each(|(i, b)| m.put(at + 2 * i, b));
        }
        m.put(ROOTS, &roots);
        let what = m.room(8);
        let slots = m.slots(before)?;
        let region = match &step.action {
            Move::Post(i, devices) => {
                let (new, pol) = (m.keyset(devices, &none, &d, keys, &roots)?, m.policy(policy)?);
                let posters = m.room(4 * policy.posters.len());
                // The approval is of a singleton. Preserve the full poster index in the policy.
                let signature = |j| signed.first().filter(|_| j == *i as usize).map(|(_, s)| s.as_slice());
                m.devices(posters, &policy.posters, signature, &d, keys, &roots)?;
                m.put(what, &[*i as u64, new, pol, posters as u64, slots, before.next_lane(*i).ok_or("no lane left")?, before.slots[*i as usize].count, 0]);
                m.put(what + 4, &chain(&keyset_blocks(devices)?));
                25
            }
            Move::Finish(i, releases) => {
                let r = before.slots.get(*i as usize).and_then(|s| s.request.as_ref()).ok_or("no request there")?;
                let [guardians, _, formula] = policy_lists(policy)?;
                let (pol, form) = (m.policy(policy)?, m.list(&formula) as u64);
                let (list, said) = (m.room(8 * policy.guardians.len()), m.room(policy.guardians.len()));
                for (j, g) in policy.guardians.iter().enumerate() {
                    m.put(list + 8 * j, &guardians[2 * j]);
                    m.put(list + 8 * j + 2, &guardians[2 * j + 1]);
                    if let Some((_, x)) = releases.iter().find(|(k, x)| *k as usize == j && x.verify(g, event(g, r.lane)).is_ok()) {
                        let at = m.release(g, r.lane, x);
                        m.put(list + 8 * j + 4, &[1, at]);
                        m.put(said + j, &[1, 0]);
                    }
                }
                m.put(what, &[*i as u64, slots, pol, list as u64, form, said as u64, r.lane, r.posted_at]);
                26
            }
            by => {
                let (tag, new) = match by {
                    Move::Freeze => (1, 0),
                    Move::Unfreeze => (2, 0),
                    Move::Rotate(k) => (3, m.keyset(k, &none, &d, keys, &roots)?),
                    Move::Cancel => (4, 0),
                    _ => (0, 0),
                };
                let devices = m.keyset(&before.devices, signed, &d, keys, &roots)?;
                m.put(what, &[tag, slots, devices, new]);
                24
            }
        };
        m.put(30, &[region, what as u64]);
        Ok(m.0)
    }

    /// The run of the wallets' book that a proof of this is of.
    pub fn run(&self, book: &SemVmProgram, keys: &DeviceKeys) -> Result<SemExecution, String> {
        let exec = book.execute(0, 0, 0, FUEL, self.digest(), self.memory(keys)?).map_err(|e| format!("{e:?}"))?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err("the book refuses it".into());
        }
        Ok(exec)
    }
}

#[test]
fn slot_memory_keeps_empty_space_out_of_the_commitment() {
    use super::guarded_wallet::Request;
    let devices = Devices { keys: vec![device_name(b"device")], need: 1, freeze: 1 };
    let digest = chain(&keyset_blocks(&devices).unwrap());
    let request = Request { lane: 7, devices: devices.clone(), posted_at: 9 };
    let slots = vec![Slot::default(), Slot { count: 2, request: Some(request) }, Slot { count: 3, request: None }];
    let s = State { devices, slots, keyset_epoch: 0, freeze_epoch: 0, frozen: false };
    let (a, b, c) = ([0; 4], [1, 2, 7, 9], [0, 3, 0, 0]);
    assert_eq!(slots_blocks(&s).unwrap(), [a, b, digest, c]);
    let mut m = Memory(vec![1; 16]);
    assert_eq!(m.slots(&s).unwrap(), 8);
    assert_eq!(m.0[16..], [a, [0; 4], b, digest, c, [0; 4], [0; 4], [0; 4]].concat());
}
