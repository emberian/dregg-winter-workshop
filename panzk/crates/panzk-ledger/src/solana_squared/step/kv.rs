// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sparse, caller-owned storage for bound RV64IMC programs.
//!
//! Register the ELF, its `--rvcfg-kv-leg` book and a fixed proof room locally.
//! The user signs a counterleg whose transaction names *every* operation.
//! Its paired contract leg is shown by a proof in Closing lane 18. A caller
//! is an account, so control follows that account's authorization policy.
//! A caller's position is protected by its full key, even on a slot collision.
//! A caller can choose another vacant u32 slot when a slot is occupied.

#[path = "../../../../../../rvlift/guests/src/kv_sdk.rs"]
pub mod kv_sdk;
#[path = "../../../../../../rvlift/guests/src/timelock.rs"]
pub mod timelock;

#[path = "kv/proof.rs"]
mod proof;
pub use proof::{Guest, Program, Registration, Witness};

use crate::solana_squared::step::{
    Auth, Batch, DEPTH, LIMIT, Moves, Root, Signature, StepError, StepLeg, Transaction, ZERO, chain,
    closing::{Place, ProvenLeg},
    h, narrow, sig_ok,
    span::recursive::mosaic::commitment,
    tree::Tree,
    tx_of, wide,
};
use kv_sdk::{ContractCtx, KvStore, ROW, Word256};
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, StepError>;
const _: () = assert!(DEPTH == 32);
const TX: u64 = 0x5353514b56545831;
const LEAF: u64 = 0x5353514b564c4631;
const MAX_PAIRS: usize = 3;
const MAX_SLOTS: usize = 8;

fn leaf(caller: Root, value: Word256) -> Root {
    if value == ZERO { ZERO } else { h(h([LEAF, 0, 0, 0], caller), value) }
}

/// Persistent copy-on-write snapshots. Each change allocates one path.
#[derive(Clone, Default)]
pub struct Store(Tree<(Root, Word256)>);

impl Store {
    pub fn root(&self) -> Root {
        self.0.root()
    }

    pub fn read(&self, caller: Root, slot: u32) -> Result<Word256> {
        match self.0.get(slot.into()) {
            None | Some((_, [0, 0, 0, 0])) => Ok(ZERO),
            Some((owner, value)) if *owner == caller => Ok(*value),
            _ => Err(StepError::Shape("slot belongs to a different caller")),
        }
    }

    /// Populate an initial snapshot or replay a settled write. Zero frees the slot.
    pub fn put(&mut self, caller: Root, slot: u32, value: Word256) -> Result<[Root; DEPTH]> {
        self.read(caller, slot)?;
        Ok(self.0.put(slot.into(), leaf(caller, value), (caller, value)).try_into().expect("tree depth"))
    }
}

/// One contract call and the account taking exactly the opposite movements.
/// The slots are sorted, distinct and part of the signed instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Intent {
    pub caller: Root,
    pub account: Root,
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    pub argument: u64,
    pub slots: Vec<u32>,
}

impl Intent {
    fn params(&self) -> Root {
        [self.asset, self.lamports as u64, self.amount as u64, self.argument]
    }

    fn action(&self) -> Root {
        h(self.params(), commitment(&self.slots.iter().copied().map(u64::from).collect::<Vec<_>>()))
    }

    fn moves(&self, sign: i64) -> Moves {
        Moves { asset: self.asset, amount: sign * self.amount, lamports: sign * self.lamports }
    }
}

/// A single, ordered ledger transaction. Construct once before signing.
/// There is no per-leg salt, implicit fee, write or exit.
pub struct Bundle {
    tag: Root,
    calls: Vec<Intent>,
    salt: Root,
}

impl Bundle {
    pub fn new(tag: Root, calls: Vec<Intent>) -> Result<Self> {
        if !(1..=MAX_PAIRS).contains(&calls.len()) {
            return Err(StepError::Shape("expected one to three pairs"));
        }
        let mut seen = BTreeSet::new();
        let mut salt = chain(&[[TX, calls.len() as u64, 0, 0], tag]);
        for c in &calls {
            if !seen.insert(c.caller)
                || !seen.insert(c.account)
                || !(1..=MAX_SLOTS).contains(&c.slots.len())
                || c.slots.windows(2).any(|p| p[0] >= p[1])
                || (c.asset == 0 && c.amount != 0)
                || c.lamports.unsigned_abs() >= LIMIT
                || c.amount.unsigned_abs() >= LIMIT
            {
                return Err(StepError::Shape("invalid KV intent"));
            }
            salt = h(salt, h(h(c.caller, c.account), c.action()));
        }
        Ok(Self { tag, calls, salt })
    }

    pub fn tx(&self) -> Root {
        tx_of(&self.salt, &[], self.calls.iter().flat_map(|c| [c.caller, c.account]))
    }

    fn manifest(&self, index: usize) -> Vec<u64> {
        let mut words = vec![self.calls.len() as u64, index as u64, 0, 0];
        words.extend(self.tag);
        for call in &self.calls {
            words.extend(call.caller);
            words.extend(call.account);
            words.extend(call.action());
        }
        words.resize(8 + MAX_PAIRS * 12, 0);
        words
    }

    fn call(&self, index: usize) -> Result<&Intent> {
        self.calls.get(index).ok_or(StepError::Shape("KV call index"))
    }

    fn place(&self, batch: &Batch, index: usize) -> Result<Place> {
        let key = self.call(index)?.account;
        let nonce = batch.ledger().get(&key).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?.nonce;
        Ok(Place { key, tx: self.tx(), nonce, slot: batch.ledger().slot, inst: *batch.instance() })
    }

    /// Evaluate the guest function natively to plan the witness. The registered
    /// ELF must still produce these exact bytes. Keep the returned snapshot
    /// speculative until the matching root is settled.
    pub fn prepare(
        &self,
        index: usize,
        batch: &Batch,
        store: &Store,
        apply: impl FnOnce(&ContractCtx, &mut KvStore<'_>) -> std::result::Result<(), kv_sdk::Error>,
    ) -> Result<Prepared> {
        let call = self.call(index)?;
        let place = self.place(batch, index)?;
        let account = batch.ledger().get(&call.account).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
        if account.commitment != wide(&store.root()) {
            return Err(StepError::Refused);
        }
        let mut rows = Vec::<[u64; ROW]>::with_capacity(call.slots.len());
        for &id in &call.slots {
            let [a, b, c, d] = store.read(call.caller, id)?;
            rows.push([id.into(), a, b, c, d]);
        }
        let mut input = rows.as_flattened().to_vec();
        let context = [place.outs().as_slice(), &call.caller, &call.params()].concat();
        input.extend_from_slice(&context);
        let ctx = ContractCtx::decode(context.as_slice().try_into().expect("14 + 4 + 4"));
        let mut db = KvStore::open(&mut rows).map_err(|_| StepError::Refused)?;
        apply(&ctx, &mut db).map_err(|_| StepError::Refused)?;
        let mut after = store.clone();
        let mut paths = Vec::with_capacity((DEPTH + 1) * rows.len());
        for [key, a, b, c, d] in &rows {
            let sibs = after.put(call.caller, *key as u32, [*a, *b, *c, *d])?;
            paths.push(after.root());
            paths.extend(sibs);
        }
        let mut output = rows.as_flattened().to_vec();
        output.extend(ctx.gains());
        Ok(Prepared { before: store.root(), after, input, output, paths, manifest: self.manifest(index), asset: call.asset })
    }

    /// Sign this digest at the returned nonce with the caller's ledger key.
    /// Never sign a second message at the same one-time nonce.
    pub fn signing_request(&self, index: usize, batch: &Batch) -> Result<(u64, Root)> {
        let call = self.call(index)?;
        let a = batch.ledger().get(&call.caller).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
        let com = narrow(&a.commitment).ok_or(StepError::Refused)?;
        let digest = batch.leg_digest(&self.tx(), &call.caller, &com, &call.moves(-1)).ok_or(StepError::Refused)?;
        Ok((a.nonce, digest))
    }

    /// Check every authorization before changing the batch. Closing must
    /// consume each resulting claim with Shown::Bound in the same order.
    pub fn append(&self, batch: &mut Batch, signed: &[(Signature, ProvenLeg)]) -> Result<()> {
        if signed.len() != self.calls.len() {
            return Err(StepError::Refused);
        }
        let mut tx = Transaction { salt: self.salt, ..Transaction::default() };
        for (i, (call, (signature, by))) in self.calls.iter().zip(signed).enumerate() {
            let user = batch.ledger().get(&call.caller).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
            let account = batch.ledger().get(&call.account).and_then(|a| a.as_vk()).ok_or(StepError::NoAccount)?;
            let (nonce, digest) = self.signing_request(i, batch)?;
            let s = &by.proof.statement;
            if !sig_ok(&narrow(&user.vk).ok_or(StepError::Refused)?, nonce, &digest, signature)
                || by.key.asset != call.asset
                || wide(&by.key.bound_vk()) != account.vk
                || !by.key.shapes.contains(&by.shape.digest())
                || s.args != by.key.terms
                || wide(&s.pre_root) != account.commitment
                || s.outs.len() != 17
                || s.outs[..3] != [0, call.lamports as u64, call.amount as u64]
                || s.outs[3..] != self.place(batch, i)?.outs()
                || s.outcome != crate::sem_vm::SemOutcome::Ok
            {
                return Err(StepError::Refused);
            }
            by.proof.verify()?;
            tx.legs.push(StepLeg {
                key: call.caller,
                commitment: narrow(&user.commitment).ok_or(StepError::Refused)?,
                moves: call.moves(-1),
                auth: Auth::Signed(signature.clone()),
            });
            tx.legs.push(StepLeg {
                key: call.account,
                commitment: s.settled_root,
                moves: call.moves(1),
                auth: Auth::Claimed,
            });
        }
        batch.try_append(|b| b.transaction(&tx))
    }
}

/// Private advice for one call. The size of the paths is 33 digests per
/// distinct slot regardless of how many positions the contract maintains.
pub struct Prepared {
    before: Root,
    after: Store,
    input: Vec<u64>,
    output: Vec<u64>,
    paths: Vec<Root>,
    manifest: Vec<u64>,
    asset: u64,
}

impl Prepared {
    pub fn after(&self) -> &Store {
        &self.after
    }
    pub fn input(&self) -> Vec<u8> {
        self.input.iter().flat_map(|x| x.to_le_bytes()).collect()
    }
    pub fn paths(&self) -> &[Root] {
        &self.paths
    }
}

#[cfg(test)]
#[path = "kv/tests.rs"]
mod tests;
