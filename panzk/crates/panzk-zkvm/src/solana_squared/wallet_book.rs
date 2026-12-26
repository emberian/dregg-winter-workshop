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

use dsig_field::keccak::shake256;
use dsig_solana_wire::claim_run::book_vk;
use dsig_solana_wire::wind_out::exit_leg;

use super::guarded_wallet::{Devices, Formula, Policy, State, WalletLeg};
use super::pq_wallet::{DeviceKeys, Keyset, SigClaim};
use super::step::claims::{consent_digest, leg_blocks};
use super::step::{Auth, LIMIT, Moves, Root, StepLeg, chain, home_of, narrow, short, wide};
use super::{Digest, LegStatement, NATIVE};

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

fn keyset_blocks(d: &Devices, out: &mut Vec<Root>) -> Result<(), String> {
    out.push([d.need as u64, d.freeze as u64, d.keys.len() as u64, 0]);
    for k in &d.keys {
        out.push(named(k)?);
    }
    Ok(())
}

/// The blocks of a state (Lean `stateBlocks`).
pub fn state_blocks(s: &State) -> Result<Vec<Root>, String> {
    let mut b = vec![[s.keyset_epoch, s.freeze_epoch, s.frozen as u64, s.slots.len() as u64]];
    keyset_blocks(&s.devices, &mut b)?;
    for x in &s.slots {
        match &x.request {
            None => b.push([0, x.count, 0, 0]),
            Some(r) => {
                b.push([1, x.count, r.lane, r.posted_at]);
                keyset_blocks(&r.devices, &mut b)?;
            }
        }
    }
    Ok(b)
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

/// The blocks of a policy (Lean `policyBlocks`).
pub fn policy_blocks(p: &Policy) -> Result<Vec<Root>, String> {
    let mut b = vec![[p.guardians.len() as u64, p.posters.len() as u64, p.delay, 0]];
    for g in &p.guardians {
        b.push([g.member as u64, g.chain_id, g.epoch, g.count as u64]);
        b.push(std::array::from_fn(|i| u64::from_le_bytes(g.root[8 * i..8 * i + 8].try_into().expect("8 bytes"))));
    }
    for d in &p.posters {
        b.push(named(d)?);
    }
    formula_blocks(&p.recovery, &mut b);
    Ok(b)
}

/// **The commitment of a wallet's account** (Lean `commit`). It says who the devices are, so it is not one that hides them.
pub fn commitment(p: &Policy, s: &State) -> Result<Root, String> {
    if s.slots.len() != p.posters.len() {
        return Err("a slot for each poster".into());
    }
    Ok(chain(&[chain(&policy_blocks(p)?), chain(&state_blocks(s)?), TAG]))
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
        Ok(claims)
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
