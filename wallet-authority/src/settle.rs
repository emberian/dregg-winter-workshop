// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two ways a turn reaches a chain.
//!
//! * A ledger of SolanaSquared, whose accounts' keys are what a proof is checked under: the wallet is an account whose
//!   key is [`Charter::ledger_key`], and a turn is a [`Leg`] of it, which [`AuthorityBackend`] checks.
//! * A chain that checks one signature. A committee holds a threshold key for the wallet's address there. Each member
//!   checks the turn itself, binds the turn's number to it on disk, and only then gives its share.

use std::marker::PhantomData;
use std::path::PathBuf;

use dregg_belt::{FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65;
use panzk_zkvm::solana_squared::evidence::{home, tx_digest};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven, SigClaim};
use panzk_zkvm::solana_squared::{Asset as LedgerAsset, Backend, Delta, Key, Leg, LegStatement, NATIVE, SvmStatement, solana_key};

use crate::effect::{Asset, Payload, SemanticEffect, effects_digest};
use crate::floor::State;
use crate::policy::{Charter, Keys, Limits};
use crate::quorum::latch;
use crate::turn::{Admission, ColdAct, Envelope, Turn};
use crate::wire::Wire;
use crate::{Digest, Refusal};

// --- A ledger that checks turns ---

/// A wallet whose Solana address is its account on a ledger: `charter` with that address in place of whatever it has, and
/// the first state. `Action::Create` with [`Charter::ledger_key`], no floor, the state's commitment and `number` makes
/// the account there.
pub fn on_ledger(mut charter: Charter, keys: Keys, limits: Limits, clock: u64, number: u64) -> Result<(Charter, State), Refusal> {
    // Neither the key nor the first state has the address in it.
    charter.solana = Some([0; 32]);
    let state = State::genesis(&charter, keys, limits, clock)?;
    let at = home(&charter.ledger_key(), None, &state.commitment(), number);
    charter.solana = Some(at[..32].try_into().expect("32 bytes"));
    Ok((charter, state))
}

/// The proof of a leg: a turn of the wallet, or what the ledger's other accounts use.
#[derive(Clone, Debug)]
pub enum LedgerProof<P> {
    Authority(Box<AuthorityLeg>),
    Other(P),
}

#[derive(Clone, Debug)]
pub struct AuthorityLeg {
    pub charter: Charter,
    pub before: State,
    pub envelope: Envelope,
}

/// The number a ledger knows an asset by, if it has it.
pub type AssetNames<'a> = &'a dyn Fn(&Asset) -> Option<LedgerAsset>;

/// What the wallet's own account loses by `effects`. Nothing but a payment happens to it on a ledger.
pub fn deltas_of(effects: &[SemanticEffect], names: AssetNames<'_>) -> Result<Vec<Delta>, Refusal> {
    let mut out: Vec<Delta> = Vec::new();
    for e in effects {
        let (asset, amount) = match e {
            SemanticEffect::Transfer { asset, amount, .. } | SemanticEffect::Fee { asset, amount } => (asset, *amount),
            _ => return Err(Refusal::Leg("an effect other than a payment")),
        };
        let asset = if *asset == Asset::Sol { Some(NATIVE) } else { names(asset) }.ok_or(Refusal::Leg("an asset the ledger has not"))?;
        let amount = i64::try_from(amount).map_err(|_| Refusal::Overflow)?;
        match out.iter_mut().find(|d| d.asset == asset) {
            Some(d) => d.delta = d.delta.checked_sub(amount).ok_or(Refusal::Overflow)?,
            None => out.push(Delta { asset, delta: -amount }),
        }
    }
    Ok(out)
}

impl AuthorityLeg {
    /// The digest of the ledger's transaction the turn is for. Turns that send nothing go in any transaction.
    fn transaction(&self) -> Result<Option<Digest>, Refusal> {
        let of = |p: &Payload| match p {
            Payload::Solana(message) => Ok(tx_digest(message)),
            _ => Err(Refusal::Leg("a transaction of another chain")),
        };
        match &self.envelope.turn {
            Turn::Spend { payload, .. } | Turn::Cold(ColdAct::Execute(payload)) => of(payload).map(Some),
            Turn::Cold(ColdAct::Exit(l)) | Turn::RunExit(l) => match l.as_slice() {
                [p] => of(p).map(Some),
                _ => Err(Refusal::Leg("an exit of several transactions")),
            },
            Turn::Receive(tx) => Ok(Some(*tx)),
            _ => Ok(None),
        }
    }

    /// Whether the turn is one of the account's that states `st`, but for the claims it returns.
    pub fn check(&self, keys: &DeviceKeys, names: AssetNames<'_>, vk: &Digest, st: &LegStatement) -> Result<Admission, Refusal> {
        if self.charter.ledger_key() != *vk {
            return Err(Refusal::Leg("another wallet's charter"));
        }
        if self.before.commitment() != st.before {
            return Err(Refusal::Leg("not the wallet's state"));
        }
        if self.transaction()?.is_some_and(|tx| tx != st.tx) {
            return Err(Refusal::Leg("another transaction than the one signed for"));
        }
        // The signers sign the turn and not `st`, which names the state before: else whoever may take a turn makes a cold
        // approval stale. What they sign holds the whole charter, the account's address with it, so it is for one account even
        // where others have the same key.
        if self.charter.solana.is_none_or(|a| solana_key(&a) != st.key) {
            return Err(Refusal::Leg("another account than the charter's"));
        }
        let a = self.before.admit(&self.charter, keys, &self.envelope)?;
        let moved = match self.envelope.turn {
            // Whatever comes in, nothing goes out.
            Turn::Receive(_) => st.deltas.iter().all(|d| d.delta > 0),
            _ => deltas_of(a.effects(), names)? == st.deltas,
        };
        if !moved {
            return Err(Refusal::Leg("it moves something else than the turn does"));
        }
        if a.provisional().commitment() != st.after {
            return Err(Refusal::Leg("the wallet's state after"));
        }
        Ok(a)
    }

    pub fn leg<P>(self, key: Key, after: Digest, deltas: Vec<Delta>) -> Leg<LedgerProof<P>> {
        Leg { key, commitment: after, deltas, skip: 0, proof: LedgerProof::Authority(Box::new(self)) }
    }
}

/// The verifiers of a ledger with wallets of this crate among its accounts: `inner` for everything else.
pub struct AuthorityBackend<'a, P, B> {
    inner: &'a B,
    keys: &'a DeviceKeys,
    names: AssetNames<'a>,
    /// What the batch's aggregate was checked for.
    proven: Proven,
    other: PhantomData<fn(P)>,
}

impl<'a, P, B: Backend<P>> AuthorityBackend<'a, P, B> {
    pub fn new(inner: &'a B, keys: &'a DeviceKeys, names: AssetNames<'a>, proven: Proven) -> Self {
        Self { inner, keys, names, proven, other: PhantomData }
    }

    /// What the aggregate must prove for this leg.
    pub fn claims(&self, vk: &Digest, st: &LegStatement, leg: &AuthorityLeg) -> Result<Vec<SigClaim>, Refusal> {
        leg.check(self.keys, self.names, vk, st).map(|a| a.claims().to_vec())
    }
}

impl<P, B: Backend<P>> Backend<LedgerProof<P>> for AuthorityBackend<'_, P, B> {
    fn builtin(&self, st: &SvmStatement, p: &LedgerProof<P>) -> bool {
        matches!(p, LedgerProof::Other(p) if self.inner.builtin(st, p))
    }

    fn bytecode(&self, st: &SvmStatement, p: &LedgerProof<P>) -> bool {
        matches!(p, LedgerProof::Other(p) if self.inner.bytecode(st, p))
    }

    fn leg(&self, vk: &Digest, st: &LegStatement, p: &LedgerProof<P>) -> bool {
        match p {
            LedgerProof::Authority(l) => l.check(self.keys, self.names, vk, st).and_then(|a| a.settle(&self.proven)).is_ok(),
            LedgerProof::Other(p) => self.inner.leg(vk, st, p),
        }
    }

    /// A wallet's key is its charter, and changes as little.
    fn handover(&self, vk: &Digest, tx: &Digest, key: &Key, nonce: u64, next: &Digest, p: &LedgerProof<P>) -> bool {
        matches!(p, LedgerProof::Other(p) if self.inner.handover(vk, tx, key, nonce, next, p))
    }

    fn floor(&self, floor: &Digest, vk: &Digest, p: Option<&LedgerProof<P>>) -> bool {
        match p {
            None => self.inner.floor(floor, vk, None),
            Some(LedgerProof::Other(p)) => self.inner.floor(floor, vk, Some(p)),
            Some(LedgerProof::Authority(_)) => false,
        }
    }
}

// --- A chain that checks one signature ---

/// A threshold signature that verifies as one signature of its chain. The committee's key generation and signing
/// protocol are the scheme's own.
pub trait ThresholdScheme {
    type Share: Clone;
    type Signature;
    /// How many members there are, and how many a signature needs.
    fn members(&self) -> u8;
    fn need(&self) -> u8;
    fn check_share(&self, member: u8, message: &[u8], share: &Self::Share) -> bool;
    fn combine(&self, message: &[u8], shares: &[(u8, Self::Share)]) -> Option<Self::Signature>;
    fn verify(&self, message: &[u8], signature: &Self::Signature) -> bool;
}

/// What the members agree to sign for: one payload of one turn, by its number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lock {
    pub wallet: Digest,
    /// The limits the turn was checked under.
    pub policy: Digest,
    pub effects: Digest,
    pub payload: Digest,
    /// The turn's number, which has one turn.
    pub turn: u64,
    /// The state after the turn, so members who disagree on what came before do not sign together.
    pub after: Digest,
    /// Members give no share later than this on the wallet's clock.
    pub expires: u64,
}

impl Lock {
    pub fn digest(&self) -> Digest {
        let mut w = Wire::default();
        w.raw(&self.wallet).raw(&self.policy).raw(&self.effects).raw(&self.payload).u64(self.turn).raw(&self.after).u64(self.expires);
        w.digest(b"wallet-authority.voucher/v1")
    }
}

/// The payload a turn sends to a chain outside.
pub(crate) fn outside(turn: &Turn) -> Result<&Payload, Refusal> {
    match turn {
        Turn::Spend { payload, .. } | Turn::Cold(ColdAct::Execute(payload)) => Ok(payload),
        Turn::Cold(ColdAct::Exit(l)) | Turn::RunExit(l) if l.len() == 1 => Ok(&l[0]),
        _ => Err(Refusal::Voucher("a turn that sends no one transaction")),
    }
}

/// A member's share, for one lock.
#[derive(Clone, Debug)]
pub struct PartialVoucher<S> {
    pub member: u8,
    pub lock: Digest,
    pub share: S,
}

/// The transaction with the signature its chain checks.
#[derive(Clone, Debug)]
pub struct CombinedVoucher<S> {
    pub lock: Lock,
    pub payload: Payload,
    pub signature: S,
}

/// A turn a member has checked against its own copy of the wallet and will give a share for. Only a member
/// makes one: from a signed turn ([`VoucherMember::check`]) or from a ticket that ran (`check_ticket`).
#[derive(Clone, Debug)]
pub struct Checked {
    pub lock: Lock,
    pub(crate) message: Vec<u8>,
    pub(crate) next: State,
}

/// One member's own copy of a wallet, and the log of the turns it gave a share for.
///
/// A share is out of the member's hands once given, so the turn's number is bound to the lock before: a member that
/// crashes, or is shown a second turn of the same number, never gives shares for two.
pub struct VoucherMember {
    pub index: u8,
    pub(crate) charter: Charter,
    pub(crate) state: State,
    pub(crate) log: FsBeltWal,
    pub(crate) pool_log: Option<FsBeltWal>,
}

impl VoucherMember {
    pub fn create(index: u8, charter: Charter, state: State, path: impl Into<PathBuf>, log_key: [u8; 32]) -> Result<Self, Refusal> {
        let log = FsBeltWal::provision_genesis(path, log_key).map_err(|e| Refusal::Latch(e.to_string()))?;
        Ok(Self { index, charter, state, log, pool_log: None })
    }

    /// The member again after a restart, with whatever state it last kept.
    pub fn open(
        index: u8, charter: Charter, state: State, path: impl Into<PathBuf>, log_key: [u8; 32], floor: LedgerCheckpoint,
    ) -> Result<Self, Refusal> {
        let log = FsBeltWal::open_existing_at_least(path, log_key, floor).map_err(|e| Refusal::Latch(e.to_string()))?;
        Ok(Self { index, charter, state, log, pool_log: None })
    }

    pub fn state(&self) -> &State {
        &self.state
    }

    pub fn checkpoint(&self) -> LedgerCheckpoint {
        self.log.checkpoint()
    }

    /// Check a turn and take its state without a share: of a turn that sends nothing outside, or of one whose lock ran out
    /// when some members had signed. Those cannot take their shares back, so the others count the turn as sent.
    pub fn follow(&mut self, keys: &DeviceKeys, e: &Envelope, proven: &Proven) -> Result<(), Refusal> {
        self.state = self.state.admit(&self.charter, keys, e)?.settle(proven)?;
        Ok(())
    }

    /// Follow a turn this member checked and gave no share for.
    pub fn follow_checked(&mut self, checked: &Checked) -> Result<(), Refusal> {
        if checked.lock.turn != self.state.turns {
            return Err(Refusal::Voucher("checked against another state of the wallet"));
        }
        self.state = checked.next.clone();
        Ok(())
    }

    /// The lock of a turn on this member's state, before anybody signs.
    pub fn lock(&self, keys: &DeviceKeys, e: &Envelope, expires: u64) -> Result<Lock, Refusal> {
        self.lock_of(&self.state.admit(&self.charter, keys, e)?, e, expires)
    }

    pub(crate) fn lock_of(&self, a: &Admission, e: &Envelope, expires: u64) -> Result<Lock, Refusal> {
        Ok(Lock {
            wallet: self.charter.digest(),
            policy: self.state.limits.digest(),
            effects: effects_digest(a.effects()),
            payload: outside(&e.turn)?.digest(),
            turn: self.state.turns,
            after: a.provisional().commitment(),
            expires,
        })
    }

    /// Check a signed turn against this member's copy of the wallet: its lock, what the chain outside signs
    /// over, and the state after it.
    pub fn check(&self, keys: &DeviceKeys, e: &Envelope, proven: &Proven, expires: u64) -> Result<Checked, Refusal> {
        let a = self.state.admit(&self.charter, keys, e)?;
        let lock = self.lock_of(&a, e, expires)?;
        if self.state.clock > expires {
            return Err(Refusal::Voucher("expired"));
        }
        let message = outside(&e.turn)?.signing_bytes(&self.state.limits)?;
        Ok(Checked { lock, message, next: a.settle(proven)? })
    }

    /// Check the turn and that `lock` is its lock; bind its number on disk; then ask `sign` for the share.
    pub fn share<S>(
        &mut self, keys: &DeviceKeys, e: &Envelope, proven: &Proven, lock: &Lock, sign: impl FnOnce(&[u8]) -> S,
    ) -> Result<PartialVoucher<S>, Refusal> {
        let a = self.state.admit(&self.charter, keys, e)?;
        if self.lock_of(&a, e, lock.expires)? != *lock {
            return Err(Refusal::Voucher("not the lock of this turn"));
        }
        if self.state.clock > lock.expires {
            return Err(Refusal::Voucher("expired"));
        }
        let message = outside(&e.turn)?.signing_bytes(&self.state.limits)?;
        let next = a.settle(proven)?;
        let digest = lock.digest();
        latch(&mut self.log, Some(lock.turn), &digest)?;
        self.state = next;
        Ok(PartialVoucher { member: self.index, lock: digest, share: sign(&message) })
    }
}

/// Collects shares for a lock. It can withhold a voucher; it cannot make one.
pub struct Combiner<'a, T: ThresholdScheme> {
    scheme: &'a T,
    lock: Lock,
    digest: Digest,
    payload: Payload,
    message: Vec<u8>,
    shares: Vec<(u8, T::Share)>,
    seen: [u64; 4],
}

impl<'a, T: ThresholdScheme> Combiner<'a, T> {
    /// Two sets of `need` members must have one in common, or two vouchers could have one number.
    pub fn new(scheme: &'a T, lock: Lock, payload: Payload, limits: &crate::Limits) -> Result<Self, Refusal> {
        if scheme.need() > scheme.members() || 2 * scheme.need() as u16 <= scheme.members() as u16 {
            return Err(Refusal::Voucher("two quorums of the committee need not meet"));
        }
        if payload.digest() != lock.payload || limits.digest() != lock.policy {
            return Err(Refusal::Voucher("another payload, or other limits, than the lock's"));
        }
        let message = payload.signing_bytes(limits)?;
        Ok(Self { scheme, digest: lock.digest(), lock, payload, message, shares: Vec::new(), seen: [0; 4] })
    }

    pub fn add(&mut self, p: PartialVoucher<T::Share>) -> Result<(), Refusal> {
        if p.lock != self.digest {
            return Err(Refusal::Voucher("a share for another lock"));
        }
        let word = &mut self.seen[usize::from(p.member / 64)];
        let bit = 1u64 << (p.member % 64);
        if p.member >= self.scheme.members() || *word & bit != 0 {
            return Err(Refusal::Voucher("no such member, or its second share"));
        }
        if !self.scheme.check_share(p.member, &self.message, &p.share) {
            return Err(Refusal::Voucher("a share that does not verify"));
        }
        self.shares.push((p.member, p.share));
        *word |= bit;
        Ok(())
    }

    /// The voucher, once there are enough shares and their combination verifies as the chain verifies it.
    pub fn combine(self) -> Result<CombinedVoucher<T::Signature>, Refusal> {
        if self.shares.len() < self.scheme.need() as usize {
            return Err(Refusal::Voucher("too few shares"));
        }
        let signature = self.scheme.combine(&self.message, &self.shares).ok_or(Refusal::Voucher("the shares do not combine"))?;
        if !self.scheme.verify(&self.message, &signature) {
            return Err(Refusal::Voucher("the combined signature does not verify"));
        }
        Ok(CombinedVoucher { lock: self.lock, payload: self.payload, signature })
    }
}

/// The FIPS 204 context of a committee member's signature.
pub const COMMITTEE_CTX: &[u8] = b"wallet-authority/committee/v1";

/// The plainest scheme: `need` ML-DSA-65 signatures side by side, for a chain or contract that checks a list.
#[derive(Clone, Debug)]
pub struct MlDsaCommittee {
    pub keys: Vec<Vec<u8>>,
    pub need: u8,
}

impl ThresholdScheme for MlDsaCommittee {
    type Share = Vec<u8>;
    type Signature = Vec<(u8, Vec<u8>)>;

    fn members(&self) -> u8 {
        self.keys.len().min(u8::MAX as usize) as u8
    }

    fn need(&self) -> u8 {
        self.need
    }

    fn check_share(&self, member: u8, message: &[u8], share: &Vec<u8>) -> bool {
        self.keys.get(member as usize).is_some_and(|pk| mldsa65::verify(pk, message, COMMITTEE_CTX, share))
    }

    fn combine(&self, _: &[u8], shares: &[(u8, Vec<u8>)]) -> Option<Self::Signature> {
        let mut s = shares.to_vec();
        s.sort_by_key(|s| s.0);
        s.truncate(self.need as usize);
        Some(s)
    }

    fn verify(&self, message: &[u8], signature: &Self::Signature) -> bool {
        self.need > 0
            && signature.len() >= self.need as usize
            && signature.windows(2).all(|w| w[0].0 < w[1].0)
            && signature.iter().all(|(m, s)| self.check_share(*m, message, s))
    }
}
