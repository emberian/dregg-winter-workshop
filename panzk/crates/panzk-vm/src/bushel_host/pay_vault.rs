//! `UserVault` + `PayChannel` settlement on the host's own ledger.
//!
//! The state machine is [`dregg_tab::vault`], the one the Solana program runs. What a settlement
//! layer adds to it, this host supplies as follows:
//! * **custody**: a ledger of balances by 32-byte account id. Units enter it when the meta
//!   class's controller credits an account ([`VaultOp::Credit`]); a vault's deposit is debited
//!   from its owner's balance and a settlement credits the channel's payee.
//! * **authority**: an owner action is tagged by the owner principal under the host's
//!   [`CallAuthenticator`], over [`SignedVaultOp::message`], at that principal's next sequence
//!   number. Settling and closing after the grace carry no tag.
//! * **clock**: the anchor's `now_era`, with a close grace of [`VAULT_CLOSE_GRACE_ERAS`].
//!
//! A vault's id is [`ledger_vault_id`] of the ledger's `settle_dom`, its owner's account and its
//! nonce; a channel's `PayWord` segment is bound to that id and to `settle_dom`, so a tick paid
//! here settles nowhere else. The ledger charges no fee on a settlement.
//!
//! Every accepted operation extends [`VaultLedger::head`], a hash chain over the operations in
//! the order they were taken.

use std::collections::{BTreeMap, BTreeSet};

use dregg_tab::merkle::{MAX_MERKLE_PATH, keccak256_block104};
use dregg_tab::vault::{ChannelTerms, PayChannel, Settlement, UserVault, VaultError, ledger_vault_id};

use super::{BushelHost, CallAuthenticator, Digest50, FloorChecker, META_BUSHEL_ID, PrincipalId, digest50};

/// A 32-byte account of the ledger.
pub type AccountId = [u8; 32];

/// Eras a payee has to settle after the owner requests a channel's close.
pub const VAULT_CLOSE_GRACE_ERAS: u64 = 2;

/// The account of an enrolled principal: its id, little-endian, then zeros.
pub fn principal_account(principal: PrincipalId) -> AccountId {
    let mut out = [0u8; 32];
    out[..8].copy_from_slice(&principal.to_le_bytes());
    out
}

/// One operation on the ledger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VaultOp {
    /// Controller: add `amount` units to `account`.
    Credit { account: AccountId, amount: u64 },
    /// Open the caller's vault `nonce` with `deposit` of the caller's balance.
    OpenVault { nonce: [u8; 32], deposit: u64 },
    /// Move `amount` of the caller's balance into any vault's free balance.
    TopUp { vault_id: AccountId, amount: u64 },
    /// Owner: move `amount` of the vault's free balance back to the owner's balance.
    WithdrawFree { vault_id: AccountId, amount: u64 },
    /// Owner: close a vault with no open channel.
    CloseVault { vault_id: AccountId },
    /// Owner: open a channel, reserving its cap.
    OpenChannel { vault_id: AccountId, terms: ChannelTerms },
    /// Anyone: settle a cumulative tick of a channel, closing it if `release` is given.
    Settle {
        vault_id: AccountId,
        channel_id: [u8; 32],
        tick: u32,
        preimage: [u8; 32],
        release: Option<[u8; 32]>,
        path: Vec<[u8; 32]>,
    },
    /// Owner: start a channel's close grace.
    RequestClose { vault_id: AccountId, channel_id: [u8; 32] },
    /// Anyone: close a channel whose grace has passed.
    CloseChannel { vault_id: AccountId, channel_id: [u8; 32] },
}

/// Cursor over the canonical encodings of this host's ledgers.
pub(super) struct Reader<'a>(pub(super) &'a [u8]);

impl<'a> Reader<'a> {
    pub(super) fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.0.len() < n {
            return None;
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Some(head)
    }

    pub(super) fn arr32(&mut self) -> Option<[u8; 32]> {
        self.take(32)?.try_into().ok()
    }

    pub(super) fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    pub(super) fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    pub(super) fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    pub(super) fn end(self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}

impl VaultOp {
    /// Whether the operation acts for a principal and so needs its tag.
    pub fn needs_authority(&self) -> bool {
        !matches!(self, VaultOp::Settle { .. } | VaultOp::CloseChannel { .. })
    }

    /// Canonical encoding: a kind byte, then the fields in declaration order.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            VaultOp::Credit { account, amount } => {
                out.push(0);
                out.extend_from_slice(account);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            VaultOp::OpenVault { nonce, deposit } => {
                out.push(1);
                out.extend_from_slice(nonce);
                out.extend_from_slice(&deposit.to_le_bytes());
            }
            VaultOp::TopUp { vault_id, amount } => {
                out.push(2);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            VaultOp::WithdrawFree { vault_id, amount } => {
                out.push(3);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(&amount.to_le_bytes());
            }
            VaultOp::CloseVault { vault_id } => {
                out.push(4);
                out.extend_from_slice(vault_id);
            }
            VaultOp::OpenChannel { vault_id, terms } => {
                out.push(5);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(&terms.encode());
            }
            VaultOp::Settle { vault_id, channel_id, tick, preimage, release, path } => {
                out.push(6);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(channel_id);
                out.extend_from_slice(&tick.to_le_bytes());
                out.extend_from_slice(preimage);
                match release {
                    None => out.push(0),
                    Some(release) => {
                        out.push(1);
                        out.extend_from_slice(release);
                    }
                }
                for sibling in path {
                    out.extend_from_slice(sibling);
                }
            }
            VaultOp::RequestClose { vault_id, channel_id } => {
                out.push(7);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(channel_id);
            }
            VaultOp::CloseChannel { vault_id, channel_id } => {
                out.push(8);
                out.extend_from_slice(vault_id);
                out.extend_from_slice(channel_id);
            }
        }
        out
    }

    /// Strict inverse of [`Self::bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let op = match r.u8()? {
            0 => VaultOp::Credit { account: r.arr32()?, amount: r.u64()? },
            1 => VaultOp::OpenVault { nonce: r.arr32()?, deposit: r.u64()? },
            2 => VaultOp::TopUp { vault_id: r.arr32()?, amount: r.u64()? },
            3 => VaultOp::WithdrawFree { vault_id: r.arr32()?, amount: r.u64()? },
            4 => VaultOp::CloseVault { vault_id: r.arr32()? },
            5 => VaultOp::OpenChannel {
                vault_id: r.arr32()?,
                terms: ChannelTerms::decode(r.take(ChannelTerms::LEN)?)?,
            },
            6 => {
                let vault_id = r.arr32()?;
                let channel_id = r.arr32()?;
                let tick = r.u32()?;
                let preimage = r.arr32()?;
                let release = match r.u8()? {
                    0 => None,
                    1 => Some(r.arr32()?),
                    _ => return None,
                };
                if r.0.len() % 32 != 0 || r.0.len() / 32 > MAX_MERKLE_PATH {
                    return None;
                }
                let mut path = Vec::with_capacity(r.0.len() / 32);
                while !r.0.is_empty() {
                    path.push(r.arr32()?);
                }
                VaultOp::Settle { vault_id, channel_id, tick, preimage, release, path }
            }
            7 => VaultOp::RequestClose { vault_id: r.arr32()?, channel_id: r.arr32()? },
            8 => VaultOp::CloseChannel { vault_id: r.arr32()?, channel_id: r.arr32()? },
            _ => return None,
        };
        r.end()?;
        Some(op)
    }
}

/// An operation as it arrives. For one that [`VaultOp::needs_authority`], `principal` is who it
/// acts for, `seq` that principal's next ledger sequence number, and `tag` its tag over
/// [`Self::message`]; for the others all three are ignored.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedVaultOp {
    pub principal: PrincipalId,
    pub seq: u64,
    pub op: VaultOp,
    pub tag: Vec<u8>,
}

impl SignedVaultOp {
    /// An operation that needs no authority.
    pub fn open(op: VaultOp) -> Self {
        Self { principal: 0, seq: 0, op, tag: Vec::new() }
    }

    /// The message `principal` tags to carry out `op` at `seq`.
    pub fn message_of(principal: PrincipalId, seq: u64, op: &VaultOp) -> Digest50 {
        digest50(b"bushel.payvault.op", &[&principal.to_le_bytes(), &seq.to_le_bytes(), &op.bytes()])
    }

    pub fn message(&self) -> Digest50 {
        Self::message_of(self.principal, self.seq, &self.op)
    }

    /// `principal u64 || seq u64 || tag_len u16 || tag || op`.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        let tag_len = u16::try_from(self.tag.len()).ok()?;
        let mut out = Vec::new();
        out.extend_from_slice(&self.principal.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&tag_len.to_le_bytes());
        out.extend_from_slice(&self.tag);
        out.extend_from_slice(&self.op.bytes());
        Some(out)
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let principal = r.u64()?;
        let seq = r.u64()?;
        let tag_len = u16::from_le_bytes(r.take(2)?.try_into().ok()?);
        let tag = r.take(usize::from(tag_len))?.to_vec();
        let op = VaultOp::from_bytes(r.0)?;
        Some(Self { principal, seq, op, tag })
    }
}

/// What an accepted operation did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultOutcome {
    Credited,
    VaultOpened { vault_id: AccountId },
    /// A top-up, a withdrawal, a channel opening or a close request.
    Done,
    Settled(Settlement),
    ChannelClosed { released: u64 },
    VaultClosed { refund: u64 },
}

impl VaultOutcome {
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            VaultOutcome::Credited => out.push(0),
            VaultOutcome::VaultOpened { vault_id } => {
                out.push(1);
                out.extend_from_slice(vault_id);
            }
            VaultOutcome::Done => out.push(2),
            VaultOutcome::Settled(s) => {
                out.push(3);
                out.extend_from_slice(&s.ticks.to_le_bytes());
                for v in [s.paid, s.split.payee, s.split.split, s.split.fee] {
                    out.extend_from_slice(&v.to_le_bytes());
                }
                match s.released {
                    None => out.push(0),
                    Some(released) => {
                        out.push(1);
                        out.extend_from_slice(&released.to_le_bytes());
                    }
                }
            }
            VaultOutcome::ChannelClosed { released } => {
                out.push(4);
                out.extend_from_slice(&released.to_le_bytes());
            }
            VaultOutcome::VaultClosed { refund } => {
                out.push(5);
                out.extend_from_slice(&refund.to_le_bytes());
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let outcome = match r.u8()? {
            0 => VaultOutcome::Credited,
            1 => VaultOutcome::VaultOpened { vault_id: r.arr32()? },
            2 => VaultOutcome::Done,
            3 => {
                let ticks = r.u32()?;
                let paid = r.u64()?;
                let split = dregg_tab::vault::PayoutSplit { payee: r.u64()?, split: r.u64()?, fee: r.u64()? };
                let released = match r.u8()? {
                    0 => None,
                    1 => Some(r.u64()?),
                    _ => return None,
                };
                VaultOutcome::Settled(Settlement { ticks, paid, split, released })
            }
            4 => VaultOutcome::ChannelClosed { released: r.u64()? },
            5 => VaultOutcome::VaultClosed { refund: r.u64()? },
            _ => return None,
        };
        r.end()?;
        Some(outcome)
    }
}

/// Why an operation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultRefusal {
    /// The tag is not the principal's over the operation's message.
    BadTag,
    /// `seq` is not the principal's next sequence number.
    BadSeq,
    NotController,
    NotOwner,
    UnknownVault,
    UnknownChannel,
    VaultExists,
    /// The channel id is open, or was used by a channel of this vault that has closed.
    ChannelIdUsed,
    /// The caller's balance does not cover the deposit.
    InsufficientBalance,
    State(VaultError),
}

impl From<VaultError> for VaultRefusal {
    fn from(e: VaultError) -> Self {
        Self::State(e)
    }
}

/// The balances, vaults and channels of one settlement domain.
#[derive(Clone, Debug)]
pub struct VaultLedger {
    settle_dom: [u8; 32],
    balances: BTreeMap<AccountId, u64>,
    vaults: BTreeMap<AccountId, UserVault>,
    channels: BTreeMap<(AccountId, [u8; 32]), PayChannel>,
    /// Ids of closed channels: a vault never reuses one, so a settled preimage never pays twice.
    retired: BTreeSet<(AccountId, [u8; 32])>,
    nonces: BTreeMap<PrincipalId, u64>,
    head: Digest50,
}

impl VaultLedger {
    /// An empty ledger of `settle_dom`. No vault opens while `settle_dom` is zero.
    pub fn new(settle_dom: [u8; 32]) -> Self {
        Self {
            settle_dom,
            balances: BTreeMap::new(),
            vaults: BTreeMap::new(),
            channels: BTreeMap::new(),
            retired: BTreeSet::new(),
            nonces: BTreeMap::new(),
            head: digest50(b"bushel.payvault.genesis", &[&settle_dom]),
        }
    }

    pub fn settle_dom(&self) -> [u8; 32] {
        self.settle_dom
    }

    /// The id the vault `(owner, nonce)` has on this ledger.
    pub fn vault_id(&self, owner: &AccountId, nonce: &[u8; 32]) -> AccountId {
        ledger_vault_id(&self.settle_dom, owner, nonce, keccak256_block104)
    }

    pub fn balance(&self, account: &AccountId) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    pub fn vault(&self, vault_id: &AccountId) -> Option<&UserVault> {
        self.vaults.get(vault_id)
    }

    pub fn channel(&self, vault_id: &AccountId, channel_id: &[u8; 32]) -> Option<&PayChannel> {
        self.channels.get(&(*vault_id, *channel_id))
    }

    /// The sequence number `principal`'s next tagged operation must carry.
    pub fn nonce(&self, principal: PrincipalId) -> u64 {
        self.nonces.get(&principal).copied().unwrap_or(0)
    }

    /// How many sequence numbers have been used here, by everybody: all that a refused operation may change.
    pub fn numbers_used(&self) -> u128 {
        self.nonces.values().map(|n| u128::from(*n)).sum()
    }

    /// Hash chain over the accepted operations.
    pub fn head(&self) -> Digest50 {
        self.head
    }

    /// Every unit the ledger accounts for: balances, plus the free and reserved parts of vaults.
    pub fn total_units(&self) -> u128 {
        let liquid: u128 = self.balances.values().map(|v| u128::from(*v)).sum();
        let held: u128 = self
            .vaults
            .values()
            .map(|v| u128::from(v.free_balance) + u128::from(v.reserved_balance))
            .sum();
        liquid + held
    }

    fn credited(&self, account: &AccountId, amount: u64) -> Result<u64, VaultRefusal> {
        self.balance(account)
            .checked_add(amount)
            .ok_or(VaultRefusal::State(VaultError::Overflow))
    }

    fn debited(&self, account: &AccountId, amount: u64) -> Result<u64, VaultRefusal> {
        self.balance(account)
            .checked_sub(amount)
            .ok_or(VaultRefusal::InsufficientBalance)
    }

    /// Move `amount` out of `account`'s balance, into the custody of another ledger of this
    /// host.
    pub(super) fn take(&mut self, account: &AccountId, amount: u64) -> Result<(), VaultRefusal> {
        let balance = self.debited(account, amount)?;
        self.balances.insert(*account, balance);
        Ok(())
    }

    /// Move `amount` into `account`'s balance, out of the custody of another ledger of this
    /// host.
    pub(super) fn give(&mut self, account: &AccountId, amount: u64) -> Result<(), VaultRefusal> {
        let balance = self.credited(account, amount)?;
        self.balances.insert(*account, balance);
        Ok(())
    }

    /// Extend the hash chain with one accepted operation of `domain`.
    pub(super) fn extend_head(&mut self, domain: &[u8], parts: &[&[u8]]) {
        let mut chained: Vec<&[u8]> = Vec::with_capacity(1 + parts.len());
        let head = self.head;
        chained.push(&head);
        chained.extend_from_slice(parts);
        self.head = digest50(domain, &chained);
    }

    fn owned_vault(&self, vault_id: &AccountId, actor: &AccountId) -> Result<UserVault, VaultRefusal> {
        let vault = self.vaults.get(vault_id).ok_or(VaultRefusal::UnknownVault)?;
        if &vault.owner != actor {
            return Err(VaultRefusal::NotOwner);
        }
        Ok(*vault)
    }

    /// Carry out `op` for `actor` (the account of the principal whose tag was checked, or zeros
    /// for an operation without authority) at era `now`. A refused operation changes nothing.
    fn step(
        &mut self,
        actor: AccountId,
        is_controller: bool,
        op: &VaultOp,
        now: u64,
    ) -> Result<VaultOutcome, VaultRefusal> {
        match op {
            VaultOp::Credit { account, amount } => {
                if !is_controller {
                    return Err(VaultRefusal::NotController);
                }
                let balance = self.credited(account, *amount)?;
                self.balances.insert(*account, balance);
                Ok(VaultOutcome::Credited)
            }
            VaultOp::OpenVault { nonce, deposit } => {
                let vault_id = self.vault_id(&actor, nonce);
                if self.vaults.contains_key(&vault_id) {
                    return Err(VaultRefusal::VaultExists);
                }
                let balance = self.debited(&actor, *deposit)?;
                let vault = UserVault::opened(actor, *nonce, [0u8; 32], 0, self.settle_dom, *deposit, [0, 0])?;
                self.balances.insert(actor, balance);
                self.vaults.insert(vault_id, vault);
                Ok(VaultOutcome::VaultOpened { vault_id })
            }
            VaultOp::TopUp { vault_id, amount } => {
                let mut vault = *self.vaults.get(vault_id).ok_or(VaultRefusal::UnknownVault)?;
                let balance = self.debited(&actor, *amount)?;
                vault.top_up(*amount)?;
                self.balances.insert(actor, balance);
                self.vaults.insert(*vault_id, vault);
                Ok(VaultOutcome::Done)
            }
            VaultOp::WithdrawFree { vault_id, amount } => {
                let mut vault = self.owned_vault(vault_id, &actor)?;
                vault.withdraw_free(*amount)?;
                let balance = self.credited(&actor, *amount)?;
                self.balances.insert(actor, balance);
                self.vaults.insert(*vault_id, vault);
                Ok(VaultOutcome::Done)
            }
            VaultOp::CloseVault { vault_id } => {
                let vault = self.owned_vault(vault_id, &actor)?;
                let refund = vault.close()?;
                let balance = self.credited(&actor, refund)?;
                self.balances.insert(actor, balance);
                self.vaults.remove(vault_id);
                Ok(VaultOutcome::VaultClosed { refund })
            }
            VaultOp::OpenChannel { vault_id, terms } => {
                let mut vault = self.owned_vault(vault_id, &actor)?;
                let key = (*vault_id, terms.channel_id);
                if self.channels.contains_key(&key) || self.retired.contains(&key) {
                    return Err(VaultRefusal::ChannelIdUsed);
                }
                let channel = vault.open_channel(terms, 0)?;
                self.vaults.insert(*vault_id, vault);
                self.channels.insert(key, channel);
                Ok(VaultOutcome::Done)
            }
            VaultOp::Settle { vault_id, channel_id, tick, preimage, release, path } => {
                let key = (*vault_id, *channel_id);
                let mut vault = *self.vaults.get(vault_id).ok_or(VaultRefusal::UnknownVault)?;
                let mut channel = *self.channels.get(&key).ok_or(VaultRefusal::UnknownChannel)?;
                let settled = vault.settle(
                    vault_id,
                    &mut channel,
                    *tick,
                    preimage,
                    path,
                    release.as_ref(),
                    0,
                    keccak256_block104,
                )?;
                let payee = self.credited(&channel.payee, settled.split.payee)?;
                let split = if channel.split_recipient == channel.payee {
                    payee.checked_add(settled.split.split).ok_or(VaultError::Overflow)?
                } else {
                    self.credited(&channel.split_recipient, settled.split.split)?
                };
                self.balances.insert(channel.payee, payee);
                if settled.split.split > 0 {
                    self.balances.insert(channel.split_recipient, split);
                }
                self.vaults.insert(*vault_id, vault);
                if settled.released.is_some() {
                    self.channels.remove(&key);
                    self.retired.insert(key);
                } else {
                    self.channels.insert(key, channel);
                }
                Ok(VaultOutcome::Settled(settled))
            }
            VaultOp::RequestClose { vault_id, channel_id } => {
                self.owned_vault(vault_id, &actor)?;
                let key = (*vault_id, *channel_id);
                let mut channel = *self.channels.get(&key).ok_or(VaultRefusal::UnknownChannel)?;
                channel.request_close(now)?;
                self.channels.insert(key, channel);
                Ok(VaultOutcome::Done)
            }
            VaultOp::CloseChannel { vault_id, channel_id } => {
                let key = (*vault_id, *channel_id);
                let mut vault = *self.vaults.get(vault_id).ok_or(VaultRefusal::UnknownVault)?;
                let channel = *self.channels.get(&key).ok_or(VaultRefusal::UnknownChannel)?;
                let released = vault.close_channel(&channel, now, VAULT_CLOSE_GRACE_ERAS)?;
                self.vaults.insert(*vault_id, vault);
                self.channels.remove(&key);
                self.retired.insert(key);
                Ok(VaultOutcome::ChannelClosed { released })
            }
        }
    }
}

impl VaultLedger {
    /// Canonical public ledger state for the daemon's `DRGSPNS1` snapshot.
    pub(crate) fn snapshot_bytes(&self) -> Vec<u8> {
        fn count(out: &mut Vec<u8>, n: usize) {
            out.extend_from_slice(&(n as u64).to_le_bytes());
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.settle_dom);
        out.extend_from_slice(&self.head);
        count(&mut out, self.balances.len());
        for (account, balance) in &self.balances {
            out.extend_from_slice(account);
            out.extend_from_slice(&balance.to_le_bytes());
        }
        count(&mut out, self.vaults.len());
        for (id, vault) in &self.vaults {
            out.extend_from_slice(id);
            let mut packed = [0u8; UserVault::LEN];
            vault.pack(&mut packed).expect("UserVault::LEN bytes");
            out.extend_from_slice(&packed);
        }
        count(&mut out, self.channels.len());
        for ((vault_id, channel_id), channel) in &self.channels {
            out.extend_from_slice(vault_id);
            out.extend_from_slice(channel_id);
            let mut packed = [0u8; PayChannel::LEN];
            channel.pack(&mut packed).expect("PayChannel::LEN bytes");
            out.extend_from_slice(&packed);
        }
        count(&mut out, self.retired.len());
        for (vault_id, channel_id) in &self.retired {
            out.extend_from_slice(vault_id);
            out.extend_from_slice(channel_id);
        }
        count(&mut out, self.nonces.len());
        for (principal, nonce) in &self.nonces {
            out.extend_from_slice(&principal.to_le_bytes());
            out.extend_from_slice(&nonce.to_le_bytes());
        }
        out
    }

    /// Strict, allocation-bounded inverse of [`Self::snapshot_bytes`].
    pub(crate) fn from_snapshot_bytes(bytes: &[u8]) -> Option<Self> {
        fn count(r: &mut Reader<'_>, width: usize) -> Option<usize> {
            let n = usize::try_from(r.u64()?).ok()?;
            (n <= r.0.len() / width).then_some(n)
        }
        let mut r = Reader(bytes);
        let settle_dom = r.arr32()?;
        let head: Digest50 = r.take(50)?.try_into().ok()?;
        let mut balances = BTreeMap::new();
        for _ in 0..count(&mut r, 40)? {
            let account = r.arr32()?;
            let balance = r.u64()?;
            if balances.insert(account, balance).is_some() {
                return None;
            }
        }
        let mut vaults = BTreeMap::new();
        for _ in 0..count(&mut r, 32 + UserVault::LEN)? {
            let id = r.arr32()?;
            let vault = UserVault::unpack(r.take(UserVault::LEN)?)?;
            if vault.settle_dom != settle_dom
                || ledger_vault_id(&settle_dom, &vault.owner, &vault.nonce, keccak256_block104)
                    != id
                || vault.total().is_err()
                || vaults.insert(id, vault).is_some()
            {
                return None;
            }
        }
        let mut channels = BTreeMap::new();
        for _ in 0..count(&mut r, 64 + PayChannel::LEN)? {
            let vault_id = r.arr32()?;
            let channel_id = r.arr32()?;
            let channel = PayChannel::unpack(r.take(PayChannel::LEN)?)?;
            if channel.channel_id != channel_id
                || !vaults.contains_key(&vault_id)
                || channel.unsettled().is_err()
                || channels.insert((vault_id, channel_id), channel).is_some()
            {
                return None;
            }
        }
        let mut retired = BTreeSet::new();
        for _ in 0..count(&mut r, 64)? {
            let key = (r.arr32()?, r.arr32()?);
            if channels.contains_key(&key) || !retired.insert(key) {
                return None;
            }
        }
        let mut nonces = BTreeMap::new();
        for _ in 0..count(&mut r, 16)? {
            let principal = r.u64()?;
            let nonce = r.u64()?;
            if nonces.insert(principal, nonce).is_some() {
                return None;
            }
        }
        r.end()?;
        // Cross-check the cached open-channel counts and reservations against the channels.
        for (id, vault) in &vaults {
            let mut open = 0u32;
            let mut reserved = 0u64;
            for ((channel_vault, _), channel) in
                channels.range((*id, [0u8; 32])..=(*id, [0xff; 32]))
            {
                if channel_vault != id {
                    continue;
                }
                open = open.checked_add(1)?;
                reserved = reserved.checked_add(channel.unsettled().ok()?)?;
            }
            if vault.open_channels != open || vault.reserved_balance != reserved {
                return None;
            }
        }
        Some(Self {
            settle_dom,
            balances,
            vaults,
            channels,
            retired,
            nonces,
            head,
        })
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// The host's vault ledger.
    pub fn pay_vaults(&self) -> &VaultLedger {
        &self.pay_vaults
    }

    /// Start the vault ledger of settlement domain `settle_dom`. Only an untouched ledger can be
    /// rebound.
    pub fn bind_pay_vaults(&mut self, settle_dom: [u8; 32]) -> bool {
        let untouched = self.pay_vaults.balances.is_empty() && self.pay_vaults.vaults.is_empty();
        if untouched {
            self.pay_vaults = VaultLedger::new(settle_dom);
        }
        untouched
    }

    /// Take one vault operation. A tagged operation whose tag and sequence number check
    /// consumes that sequence number whether or not the ledger then accepts it, so a refused
    /// operation cannot be replayed later.
    pub fn apply_vault_op(&mut self, signed: &SignedVaultOp) -> Result<VaultOutcome, VaultRefusal> {
        let (actor, is_controller) = if signed.op.needs_authority() {
            let actor = self.ledger_authority(signed.principal, signed.seq, &signed.message(), &signed.tag)?;
            let controller = self.classes.get(&META_BUSHEL_ID).map(|class| class.0.controller);
            (actor, controller == Some(signed.principal))
        } else {
            ([0u8; 32], false)
        };
        let outcome = self.pay_vaults.step(actor, is_controller, &signed.op, self.anchor.now_era)?;
        self.pay_vaults.extend_head(
            b"bushel.payvault.head",
            &[&signed.principal.to_le_bytes(), &signed.op.bytes(), &outcome.bytes()],
        );
        Ok(outcome)
    }

    /// Check that `principal` tagged `message` at its next ledger sequence number, consume that
    /// number, and return the account it acts for.
    pub(super) fn ledger_authority(
        &mut self,
        principal: PrincipalId,
        seq: u64,
        message: &Digest50,
        tag: &[u8],
    ) -> Result<AccountId, VaultRefusal> {
        if seq != self.pay_vaults.nonce(principal) {
            return Err(VaultRefusal::BadSeq);
        }
        if !self.verify_tag(principal, message, tag) {
            return Err(VaultRefusal::BadTag);
        }
        self.pay_vaults.nonces.insert(principal, seq + 1);
        Ok(principal_account(principal))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{AnchorView, MacKeyring, MetaState, OrderingDomain, table_digest};
    use dregg_tab::vault::{channel_payer, channel_verifier, release_commitment};

    struct NoFloors;
    impl FloorChecker for NoFloors {
        fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            false
        }
        fn check_layout(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            false
        }
    }

    const ADMIN: PrincipalId = 1;
    const PAYER: PrincipalId = 2;
    const WORKER: PrincipalId = 3;
    const DOM: [u8; 32] = [0x5D; 32];

    fn host() -> (BushelHost<MacKeyring, NoFloors>, MacKeyring) {
        let mut keys = MacKeyring::new();
        for p in [ADMIN, PAYER, WORKER] {
            keys.enroll(p, [p as u8; 32]);
        }
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [0u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut h = BushelHost::new(keys.clone(), NoFloors, meta, AnchorView { root_era: 1, now_era: 1 });
        assert!(h.bind_pay_vaults(DOM));
        (h, keys)
    }

    fn by(h: &BushelHost<MacKeyring, NoFloors>, keys: &MacKeyring, principal: PrincipalId, op: VaultOp) -> SignedVaultOp {
        let seq = h.pay_vaults().nonce(principal);
        let message = h.signing_message( &SignedVaultOp::message_of(principal, seq, &op));
        let tag = keys.tag(principal, &message).unwrap();
        SignedVaultOp { principal, seq, op, tag }
    }

    #[test]
    fn vault_ops_roundtrip_their_encodings() {
        let terms = ChannelTerms {
            channel_id: [1; 32],
            payee: [2; 32],
            seg_root: [3; 32],
            release_commit: [4; 32],
            split_recipient: [0; 32],
            unit_price: 5,
            cap_ticks: 6,
            split_bps: 0,
            log2_len: 6,
            log2_chains: 4,
        };
        for op in [
            VaultOp::Credit { account: [9; 32], amount: 1 },
            VaultOp::OpenVault { nonce: [8; 32], deposit: 2 },
            VaultOp::TopUp { vault_id: [7; 32], amount: 3 },
            VaultOp::WithdrawFree { vault_id: [7; 32], amount: 4 },
            VaultOp::CloseVault { vault_id: [7; 32] },
            VaultOp::OpenChannel { vault_id: [7; 32], terms },
            VaultOp::Settle {
                vault_id: [7; 32],
                channel_id: [1; 32],
                tick: 9,
                preimage: [6; 32],
                release: Some([5; 32]),
                path: vec![[4; 32]; 3],
            },
            VaultOp::RequestClose { vault_id: [7; 32], channel_id: [1; 32] },
            VaultOp::CloseChannel { vault_id: [7; 32], channel_id: [1; 32] },
        ] {
            let signed = SignedVaultOp { principal: 4, seq: 2, op: op.clone(), tag: vec![1, 2, 3] };
            let bytes = signed.to_bytes().unwrap();
            assert_eq!(SignedVaultOp::from_bytes(&bytes), Some(signed));
            assert_eq!(VaultOp::from_bytes(&[&op.bytes()[..], &[0u8][..]].concat()), None);
        }
    }

    #[test]
    fn a_stream_settles_on_the_ledger_and_conserves_every_unit() {
        let (mut h, keys) = host();
        let (payer, worker) = (principal_account(PAYER), principal_account(WORKER));

        // Only the controller issues units; a tag is good for one sequence number.
        let credit = VaultOp::Credit { account: payer, amount: 10_000 };
        assert_eq!(h.apply_vault_op(&by(&h, &keys, PAYER, credit.clone())), Err(VaultRefusal::NotController));
        let signed = by(&h, &keys, ADMIN, credit);
        assert_eq!(h.apply_vault_op(&signed), Ok(VaultOutcome::Credited));
        assert_eq!(h.apply_vault_op(&signed), Err(VaultRefusal::BadSeq));
        let mut forged = by(&h, &keys, ADMIN, VaultOp::Credit { account: payer, amount: 1 });
        forged.tag[0] ^= 1;
        assert_eq!(h.apply_vault_op(&forged), Err(VaultRefusal::BadTag));
        assert_eq!(h.pay_vaults().total_units(), 10_000);

        let nonce = [0x11; 32];
        let open = by(&h, &keys, PAYER, VaultOp::OpenVault { nonce, deposit: 6_000 });
        let Ok(VaultOutcome::VaultOpened { vault_id }) = h.apply_vault_op(&open) else {
            panic!("vault did not open");
        };
        assert_eq!(vault_id, h.pay_vaults().vault_id(&payer, &nonce));

        let channel_id = [0x22; 32];
        let release = [0x33; 32];
        let (mut tree, seg_root) = channel_payer(&DOM, &vault_id, &channel_id, 6, 4, 1_000, [0x44; 32]).unwrap();
        let terms = ChannelTerms {
            channel_id,
            payee: worker,
            seg_root,
            release_commit: release_commitment(&vault_id, &channel_id, &release, keccak256_block104),
            split_recipient: [0; 32],
            unit_price: 5,
            cap_ticks: 1_000,
            split_bps: 0,
            log2_len: 6,
            log2_chains: 4,
        };
        let open_channel = VaultOp::OpenChannel { vault_id, terms };
        assert_eq!(h.apply_vault_op(&by(&h, &keys, WORKER, open_channel.clone())), Err(VaultRefusal::NotOwner));
        assert_eq!(h.apply_vault_op(&by(&h, &keys, PAYER, open_channel)), Ok(VaultOutcome::Done));
        // The unreserved part is the owner's to take while the channel is open.
        let withdraw = VaultOp::WithdrawFree { vault_id, amount: 1_000 };
        assert_eq!(h.apply_vault_op(&by(&h, &keys, PAYER, withdraw.clone())), Ok(VaultOutcome::Done));
        assert_eq!(
            h.apply_vault_op(&by(&h, &keys, PAYER, withdraw)),
            Err(VaultRefusal::State(VaultError::InsufficientFree))
        );

        // The worker verifies streamed ticks and settles the highest with no authority.
        let channel = *h.pay_vaults().channel(&vault_id, &channel_id).unwrap();
        let mut verifier = channel_verifier(&DOM, &vault_id, &channel).unwrap();
        for tick in [1u32, 2, 3, 250, 251, 777] {
            let t = tree.issue_tick(tick).unwrap();
            verifier.verify_tick_with_path(&t.frame, t.path()).unwrap();
        }
        let voucher = verifier.cold_voucher().unwrap();
        let settle = |release| {
            SignedVaultOp::open(VaultOp::Settle {
                vault_id,
                channel_id,
                tick: voucher.tick,
                preimage: voucher.preimage,
                release,
                path: voucher.path().to_vec(),
            })
        };
        let Ok(VaultOutcome::Settled(s)) = h.apply_vault_op(&settle(Some(release))) else {
            panic!("settlement refused");
        };
        assert_eq!((s.ticks, s.paid, s.released), (777, 3_885, Some(1_115)));
        assert_eq!(h.pay_vaults().balance(&worker), 3_885);
        assert!(h.pay_vaults().channel(&vault_id, &channel_id).is_none());
        assert_eq!(h.apply_vault_op(&settle(None)), Err(VaultRefusal::UnknownChannel));
        // A closed channel's id is never reopened, so its vouchers never pay again.
        let reopen = VaultOp::OpenChannel { vault_id, terms };
        assert_eq!(h.apply_vault_op(&by(&h, &keys, PAYER, reopen)), Err(VaultRefusal::ChannelIdUsed));

        let close = by(&h, &keys, PAYER, VaultOp::CloseVault { vault_id });
        assert_eq!(h.apply_vault_op(&close), Ok(VaultOutcome::VaultClosed { refund: 1_115 }));
        assert_eq!(h.pay_vaults().balance(&payer), 10_000 - 3_885);
        assert_eq!(h.pay_vaults().total_units(), 10_000);
    }

    #[test]
    fn an_owner_close_waits_out_the_grace_in_eras() {
        let (mut h, keys) = host();
        let payer = principal_account(PAYER);
        h.apply_vault_op(&by(&h, &keys, ADMIN, VaultOp::Credit { account: payer, amount: 500 })).unwrap();
        let open = by(&h, &keys, PAYER, VaultOp::OpenVault { nonce: [1; 32], deposit: 500 });
        let Ok(VaultOutcome::VaultOpened { vault_id }) = h.apply_vault_op(&open) else {
            panic!("vault did not open");
        };
        let channel_id = [2; 32];
        let (_, seg_root) = channel_payer(&DOM, &vault_id, &channel_id, 6, 1, 100, [3; 32]).unwrap();
        let terms = ChannelTerms {
            channel_id,
            payee: principal_account(WORKER),
            seg_root,
            release_commit: [4; 32],
            split_recipient: [0; 32],
            unit_price: 5,
            cap_ticks: 100,
            split_bps: 0,
            log2_len: 6,
            log2_chains: 1,
        };
        h.apply_vault_op(&by(&h, &keys, PAYER, VaultOp::OpenChannel { vault_id, terms })).unwrap();
        let close = SignedVaultOp::open(VaultOp::CloseChannel { vault_id, channel_id });
        assert_eq!(h.apply_vault_op(&close), Err(VaultRefusal::State(VaultError::CloseWindow)));
        h.apply_vault_op(&by(&h, &keys, PAYER, VaultOp::RequestClose { vault_id, channel_id })).unwrap();
        h.set_anchor(AnchorView { root_era: 2, now_era: 2 });
        assert_eq!(h.apply_vault_op(&close), Err(VaultRefusal::State(VaultError::CloseWindow)));
        h.set_anchor(AnchorView { root_era: 3, now_era: 3 });
        assert_eq!(h.apply_vault_op(&close), Ok(VaultOutcome::ChannelClosed { released: 500 }));
        assert_eq!(h.pay_vaults().vault(&vault_id).unwrap().free_balance, 500);
    }
}
