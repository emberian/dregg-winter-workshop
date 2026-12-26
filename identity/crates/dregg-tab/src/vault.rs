// SPDX-License-Identifier: AGPL-3.0-or-later
//! `UserVault` + `PayChannel`: one deposit that pays any number of payees, each through its own
//! lazily opened, closeable channel settled by a Merkle-indexed `PayWord` ([`crate::merkle`]).
//!
//! The state machine is pure: it moves numbers between a vault's `free_balance`, its
//! `reserved_balance` and the amounts it tells the caller to pay out. A settlement layer supplies
//! the three things that differ between layers and nothing else:
//! * custody (where the units a vault accounts for actually sit),
//! * who the caller is (an owner action is one the layer has authenticated as the vault's
//!   `owner`; settlement and closing after the grace need no authority), and
//! * a clock (`now`, in whatever unit the layer's `grace` is counted in).
//!
//! ```text
//! seg_id         = Keccak256("DRGPCSEG" || settle_dom || vault_id || channel_id)     (104 B)
//! release_commit = Keccak256("DRGPCREL" || vault_id   || channel_id || release)      (104 B)
//! tick preimages = the Merkle PayWord segment (tab_id = vault_id, seg_id), root = seg_root
//! ```
//!
//! A channel names a payee and nothing about what the payee is paid for. `open_channel` moves
//! `cap_ticks * unit_price` from free to reserved; `settle` pays `(tick - settled_tick) *
//! unit_price` out of the reservation for any tick the payee holds a preimage of, in one
//! verification of at most `2^log2_len + log2_chains` hashes; closing returns what is left of
//! the reservation to `free_balance`, which the owner may withdraw at any time.
//!
//! A channel closes in one of three ways:
//! * the payee settles its last tick together with the `release` preimage it committed to at
//!   open ([`UserVault::settle`]);
//! * a settlement reaches `cap_ticks`;
//! * the owner asks ([`PayChannel::request_close`]) and `grace` passes, during which the payee
//!   settles what it is owed ([`UserVault::close`]).
//!
//! The release preimage is accepted only next to a voucher that advances the channel. A bare
//! release would let anyone who sees the payee's settlement in flight close the channel at its
//! previous tick; the only voucher above the settled tick an observer can pair it with is the
//! payee's own, which pays the payee what it asked for.

use crate::merkle::{merkle_capacity, verify_merkle_step, MerkleSegment};
use crate::{ct_eq_32, Digest32, TabVoucherError, PAYWORD_INPUT_BYTES};

#[cfg(feature = "alloc")]
use crate::merkle::{MerklePaywordPayer, MerklePaywordVerifier};

/// First eight bytes of a serialized [`UserVault`].
pub const USER_VAULT_DISC: [u8; 8] = *b"DRGUVLT1";
/// First eight bytes of a serialized [`PayChannel`].
pub const PAY_CHANNEL_DISC: [u8; 8] = *b"DRGPCHN1";
/// Domain tag of [`channel_seg_id`].
pub const CHANNEL_SEG_TAG: [u8; 8] = *b"DRGPCSEG";
/// Domain tag of [`release_commitment`].
pub const CHANNEL_RELEASE_TAG: [u8; 8] = *b"DRGPCREL";
/// Domain tag of [`ledger_vault_id`].
pub const VAULT_ID_TAG: [u8; 8] = *b"DRGUVLID";
/// Basis-point denominator.
pub const BPS_DENOM: u64 = 10_000;
/// Largest share of a settlement a channel may route to its `split_recipient`.
pub const MAX_SPLIT_BPS: u16 = 2_500;

/// A `104 B` single-block `Keccak-256`: the one hash every check in this module is made of.
pub trait Keccak104: FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32 {}
impl<F: FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32> Keccak104 for F {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultError {
    /// A zero id, amount or price, an unsupported segment shape, or an inconsistent split.
    InvalidTerms,
    /// The amount is more than the vault's `free_balance`.
    InsufficientFree,
    /// A balance or a price product left `u64`.
    Overflow,
    /// The vault still has open channels or a reservation.
    ChannelsOpen,
    /// The voucher does not settle: see the inner error.
    Voucher(TabVoucherError),
    /// The preimage is not the one the channel's `release_commit` commits to.
    BadRelease,
    /// Close was already requested, or was not requested, or its grace has not passed.
    CloseWindow,
    /// The channel id is not above every id this vault has opened a channel with.
    ChannelIdNotFresh,
}

impl From<TabVoucherError> for VaultError {
    #[inline]
    fn from(e: TabVoucherError) -> Self {
        Self::Voucher(e)
    }
}

fn tagged104(tag: &[u8; 8], a: &Digest32, b: &Digest32, c: &Digest32) -> [u8; PAYWORD_INPUT_BYTES] {
    let mut out = [0u8; PAYWORD_INPUT_BYTES];
    out[0..8].copy_from_slice(tag);
    out[8..40].copy_from_slice(a);
    out[40..72].copy_from_slice(b);
    out[72..104].copy_from_slice(c);
    out
}

/// The segment id of channel `channel_id` of vault `vault_id` on settlement layer `settle_dom`:
/// the domain of every `PayWord` step and tree node of the channel, so a preimage of one channel
/// is a preimage of no other, on this layer or another.
pub fn channel_seg_id(
    settle_dom: &Digest32,
    vault_id: &Digest32,
    channel_id: &Digest32,
    mut keccak: impl Keccak104,
) -> Digest32 {
    keccak(&tagged104(&CHANNEL_SEG_TAG, settle_dom, vault_id, channel_id))
}

/// What a payee publishes of its `release` secret for one channel.
pub fn release_commitment(
    vault_id: &Digest32,
    channel_id: &Digest32,
    release: &Digest32,
    mut keccak: impl Keccak104,
) -> Digest32 {
    keccak(&tagged104(&CHANNEL_RELEASE_TAG, vault_id, channel_id, release))
}

/// The id of a vault on a layer that has no address derivation of its own.
pub fn ledger_vault_id(
    settle_dom: &Digest32,
    owner: &Digest32,
    nonce: &Digest32,
    mut keccak: impl Keccak104,
) -> Digest32 {
    keccak(&tagged104(&VAULT_ID_TAG, settle_dom, owner, nonce))
}

/// How one settlement's payout divides. `payee + split + fee` is the amount settled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayoutSplit {
    pub payee: u64,
    /// The channel's `split_bps` share, to its `split_recipient`.
    pub split: u64,
    /// The layer's fee on what is left after the split.
    pub fee: u64,
}

/// Divide `total`: `split_bps` of it first, then `fee_bps` of the rest, the remainder to the
/// payee. `None` if either share is over `100%`.
pub const fn split_payout(total: u64, split_bps: u16, fee_bps: u16) -> Option<PayoutSplit> {
    if split_bps as u64 > BPS_DENOM || fee_bps as u64 > BPS_DENOM {
        return None;
    }
    let split = ((total as u128) * (split_bps as u128) / (BPS_DENOM as u128)) as u64;
    let net = total - split;
    let fee = ((net as u128) * (fee_bps as u128) / (BPS_DENOM as u128)) as u64;
    Some(PayoutSplit { payee: net - fee, split, fee })
}

/// The terms a channel is opened with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelTerms {
    /// Above every id this vault has opened a channel with, as a big-endian integer
    /// ([`UserVault::next_channel_id`]).
    pub channel_id: Digest32,
    /// Who settlements pay, in the layer's own naming of accounts.
    pub payee: Digest32,
    /// Root of the channel's Merkle `PayWord` segment.
    pub seg_root: Digest32,
    /// [`release_commitment`] of the payee's release secret.
    pub release_commit: Digest32,
    /// Optional second recipient of `split_bps` of every settlement; zero for none.
    pub split_recipient: Digest32,
    pub unit_price: u64,
    pub cap_ticks: u32,
    pub split_bps: u16,
    pub log2_len: u8,
    pub log2_chains: u8,
}

impl ChannelTerms {
    /// Bytes of [`Self::encode`].
    pub const LEN: usize = 32 * 5 + 8 + 4 + 2 + 2;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.channel_id);
        out[32..64].copy_from_slice(&self.payee);
        out[64..96].copy_from_slice(&self.seg_root);
        out[96..128].copy_from_slice(&self.release_commit);
        out[128..160].copy_from_slice(&self.split_recipient);
        out[160..168].copy_from_slice(&self.unit_price.to_le_bytes());
        out[168..172].copy_from_slice(&self.cap_ticks.to_le_bytes());
        out[172..174].copy_from_slice(&self.split_bps.to_le_bytes());
        out[174] = self.log2_len;
        out[175] = self.log2_chains;
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            channel_id: arr32(src, 0),
            payee: arr32(src, 32),
            seg_root: arr32(src, 64),
            release_commit: arr32(src, 96),
            split_recipient: arr32(src, 128),
            unit_price: u64_at(src, 160),
            cap_ticks: u32_at(src, 168),
            split_bps: u16::from_le_bytes([src[172], src[173]]),
            log2_len: src[174],
            log2_chains: src[175],
        })
    }

    /// The whole reservation, `cap_ticks * unit_price`, if the terms are well formed.
    pub fn reservation(&self) -> Result<u64, VaultError> {
        const ZERO: Digest32 = [0u8; 32];
        let shape_ok = matches!(
            merkle_capacity(self.log2_len, self.log2_chains),
            Some(capacity) if self.cap_ticks != 0 && self.cap_ticks <= capacity
        );
        if !shape_ok
            || self.channel_id == ZERO
            || self.payee == ZERO
            || self.seg_root == ZERO
            || self.release_commit == ZERO
            || self.unit_price == 0
            || self.split_bps > MAX_SPLIT_BPS
            || (self.split_bps == 0) != (self.split_recipient == ZERO)
        {
            return Err(VaultError::InvalidTerms);
        }
        u64::from(self.cap_ticks)
            .checked_mul(self.unit_price)
            .ok_or(VaultError::Overflow)
    }
}

/// A deposit and the part of it reserved for open channels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UserVault {
    /// Whose actions open channels and withdraw, in the layer's own naming of accounts.
    pub owner: Digest32,
    /// Distinguishes the vaults of one owner.
    pub nonce: Digest32,
    /// The unit the balances count, in the layer's own naming (zero for its native unit).
    pub asset: Digest32,
    /// The settlement layer this vault lives on.
    pub settle_dom: Digest32,
    /// The highest channel id opened so far (zero before the first). Ids only go up, so a
    /// closed channel's id, and with it its segment id, is never live again.
    pub last_channel_id: Digest32,
    /// Withdrawable by the owner at any time.
    pub free_balance: u64,
    /// Sum over open channels of what each may still pay.
    pub reserved_balance: u64,
    pub open_channels: u32,
    pub asset_decimals: u8,
    /// Two bytes the layer keeps for itself (address bumps on Solana; zero elsewhere).
    pub layer: [u8; 2],
}

impl UserVault {
    pub const LEN: usize = 8 + 32 * 5 + 8 + 8 + 4 + 1 + 2 + 1;

    /// A new vault holding `deposit`, all of it free.
    pub fn opened(
        owner: Digest32,
        nonce: Digest32,
        asset: Digest32,
        asset_decimals: u8,
        settle_dom: Digest32,
        deposit: u64,
        layer: [u8; 2],
    ) -> Result<Self, VaultError> {
        if owner == [0u8; 32] || settle_dom == [0u8; 32] {
            return Err(VaultError::InvalidTerms);
        }
        Ok(Self {
            owner,
            nonce,
            asset,
            settle_dom,
            last_channel_id: [0u8; 32],
            free_balance: deposit,
            reserved_balance: 0,
            open_channels: 0,
            asset_decimals,
            layer,
        })
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&USER_VAULT_DISC);
        dst[8..40].copy_from_slice(&self.owner);
        dst[40..72].copy_from_slice(&self.nonce);
        dst[72..104].copy_from_slice(&self.asset);
        dst[104..136].copy_from_slice(&self.settle_dom);
        dst[136..168].copy_from_slice(&self.last_channel_id);
        dst[168..176].copy_from_slice(&self.free_balance.to_le_bytes());
        dst[176..184].copy_from_slice(&self.reserved_balance.to_le_bytes());
        dst[184..188].copy_from_slice(&self.open_channels.to_le_bytes());
        dst[188] = self.asset_decimals;
        dst[189..191].copy_from_slice(&self.layer);
        dst[191] = 0;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[0..8] != USER_VAULT_DISC {
            return None;
        }
        Some(Self {
            owner: arr32(src, 8),
            nonce: arr32(src, 40),
            asset: arr32(src, 72),
            settle_dom: arr32(src, 104),
            last_channel_id: arr32(src, 136),
            free_balance: u64_at(src, 168),
            reserved_balance: u64_at(src, 176),
            open_channels: u32_at(src, 184),
            asset_decimals: src[188],
            layer: [src[189], src[190]],
        })
    }

    /// Everything the vault accounts for.
    pub fn total(&self) -> Result<u64, VaultError> {
        self.free_balance
            .checked_add(self.reserved_balance)
            .ok_or(VaultError::Overflow)
    }

    /// Credit a deposit of `amount`. Needs no authority.
    pub fn top_up(&mut self, amount: u64) -> Result<(), VaultError> {
        if amount == 0 {
            return Err(VaultError::InvalidTerms);
        }
        let free = self.free_balance.checked_add(amount).ok_or(VaultError::Overflow)?;
        free.checked_add(self.reserved_balance).ok_or(VaultError::Overflow)?;
        self.free_balance = free;
        Ok(())
    }

    /// Owner action: take `amount` of the free balance out, at any time.
    pub fn withdraw_free(&mut self, amount: u64) -> Result<(), VaultError> {
        if amount == 0 {
            return Err(VaultError::InvalidTerms);
        }
        self.free_balance = self
            .free_balance
            .checked_sub(amount)
            .ok_or(VaultError::InsufficientFree)?;
        Ok(())
    }

    /// Owner action: the balance to return when the vault itself is closed. Refused while any
    /// channel is open.
    pub fn close(&self) -> Result<u64, VaultError> {
        if self.open_channels != 0 || self.reserved_balance != 0 {
            return Err(VaultError::ChannelsOpen);
        }
        Ok(self.free_balance)
    }

    /// An id [`Self::open_channel`] accepts next: the leading eight bytes count one past those
    /// of the last id opened, the other `24` are the caller's `entropy`.
    pub fn next_channel_id(&self, entropy: &[u8; 24]) -> Result<Digest32, VaultError> {
        let mut seq = [0u8; 8];
        seq.copy_from_slice(&self.last_channel_id[..8]);
        let next = u64::from_be_bytes(seq).checked_add(1).ok_or(VaultError::Overflow)?;
        let mut id = [0u8; 32];
        id[..8].copy_from_slice(&next.to_be_bytes());
        id[8..].copy_from_slice(entropy);
        Ok(id)
    }

    /// Owner action: open a channel on `terms`, reserving its whole cap out of the free balance.
    /// `terms.channel_id` must be above every id opened before it, as a big-endian integer.
    pub fn open_channel(&mut self, terms: &ChannelTerms, layer: u8) -> Result<PayChannel, VaultError> {
        let reservation = terms.reservation()?;
        if terms.payee == self.owner {
            return Err(VaultError::InvalidTerms);
        }
        // Byte arrays order lexicographically, which for equal lengths is big-endian order.
        if terms.channel_id <= self.last_channel_id {
            return Err(VaultError::ChannelIdNotFresh);
        }
        let free = self
            .free_balance
            .checked_sub(reservation)
            .ok_or(VaultError::InsufficientFree)?;
        let reserved = self
            .reserved_balance
            .checked_add(reservation)
            .ok_or(VaultError::Overflow)?;
        let open_channels = self.open_channels.checked_add(1).ok_or(VaultError::Overflow)?;
        self.free_balance = free;
        self.reserved_balance = reserved;
        self.open_channels = open_channels;
        self.last_channel_id = terms.channel_id;
        Ok(PayChannel {
            channel_id: terms.channel_id,
            payee: terms.payee,
            seg_root: terms.seg_root,
            release_commit: terms.release_commit,
            split_recipient: terms.split_recipient,
            unit_price: terms.unit_price,
            close_requested_at: 0,
            cap_ticks: terms.cap_ticks,
            settled_tick: 0,
            split_bps: terms.split_bps,
            log2_len: terms.log2_len,
            log2_chains: terms.log2_chains,
            close_requested: false,
            layer,
        })
    }

    /// Settle cumulative `tick` of `channel` (a channel of this vault, whose id on its layer is
    /// `vault_id`) from `preimage` and the `path` of its chain. Needs no authority: the payout
    /// goes to the channel's recorded payee.
    ///
    /// With `release`, or when `tick` is the channel's cap, the channel closes: the rest of its
    /// reservation returns to the free balance and the caller removes the channel.
    #[allow(clippy::too_many_arguments)]
    pub fn settle(
        &mut self,
        vault_id: &Digest32,
        channel: &mut PayChannel,
        tick: u32,
        preimage: &Digest32,
        path: &[Digest32],
        release: Option<&Digest32>,
        fee_bps: u16,
        mut keccak: impl Keccak104,
    ) -> Result<Settlement, VaultError> {
        if path.is_empty() {
            return Err(VaultError::Voucher(TabVoucherError::MerklePathRequired));
        }
        if let Some(release) = release {
            let commit = release_commitment(vault_id, &channel.channel_id, release, &mut keccak);
            if !ct_eq_32(&commit, &channel.release_commit) {
                return Err(VaultError::BadRelease);
            }
        }
        let segment = channel.segment(vault_id, &self.settle_dom, &mut keccak);
        let ticks = verify_merkle_step(
            &segment,
            channel.settled_tick,
            &[0u8; 32],
            tick,
            preimage,
            path,
            &mut keccak,
        )?;
        let paid = u64::from(ticks)
            .checked_mul(channel.unit_price)
            .ok_or(VaultError::Overflow)?;
        let split = split_payout(paid, channel.split_bps, fee_bps).ok_or(VaultError::InvalidTerms)?;
        let mut reserved = self
            .reserved_balance
            .checked_sub(paid)
            .ok_or(VaultError::Overflow)?;
        let released = if release.is_some() || tick == channel.cap_ticks {
            let rest = PayChannel { settled_tick: tick, ..*channel }.unsettled()?;
            reserved = reserved.checked_sub(rest).ok_or(VaultError::Overflow)?;
            let free = self.free_balance.checked_add(rest).ok_or(VaultError::Overflow)?;
            let open = self.open_channels.checked_sub(1).ok_or(VaultError::Overflow)?;
            self.free_balance = free;
            self.open_channels = open;
            Some(rest)
        } else {
            None
        };
        channel.settled_tick = tick;
        self.reserved_balance = reserved;
        Ok(Settlement { ticks, paid, split, released })
    }

    /// Close `channel` once its requested close has waited `grace`. Needs no authority. Returns
    /// what went back to the free balance; the caller removes the channel.
    pub fn close_channel(&mut self, channel: &PayChannel, now: u64, grace: u64) -> Result<u64, VaultError> {
        let due = channel
            .close_requested_at
            .checked_add(grace)
            .ok_or(VaultError::Overflow)?;
        if !channel.close_requested || now < due {
            return Err(VaultError::CloseWindow);
        }
        let rest = channel.unsettled()?;
        let reserved = self.reserved_balance.checked_sub(rest).ok_or(VaultError::Overflow)?;
        let free = self.free_balance.checked_add(rest).ok_or(VaultError::Overflow)?;
        let open_channels = self.open_channels.checked_sub(1).ok_or(VaultError::Overflow)?;
        self.reserved_balance = reserved;
        self.free_balance = free;
        self.open_channels = open_channels;
        Ok(rest)
    }
}

/// What one accepted settlement did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settlement {
    /// Ticks newly settled.
    pub ticks: u32,
    /// `ticks * unit_price`, leaving the vault.
    pub paid: u64,
    /// How `paid` divides.
    pub split: PayoutSplit,
    /// `Some(amount returned to the free balance)` when the settlement closed the channel.
    pub released: Option<u64>,
}

/// One payee's draw on a vault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayChannel {
    pub channel_id: Digest32,
    pub payee: Digest32,
    pub seg_root: Digest32,
    pub release_commit: Digest32,
    pub split_recipient: Digest32,
    pub unit_price: u64,
    /// The layer's clock when close was requested; meaningful only with `close_requested`.
    pub close_requested_at: u64,
    pub cap_ticks: u32,
    pub settled_tick: u32,
    pub split_bps: u16,
    pub log2_len: u8,
    pub log2_chains: u8,
    pub close_requested: bool,
    /// One byte the layer keeps for itself (the address bump on Solana; zero elsewhere).
    pub layer: u8,
}

impl PayChannel {
    pub const LEN: usize = 8 + 32 * 5 + 8 + 8 + 4 + 4 + 2 + 1 + 1 + 1 + 1 + 2;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&PAY_CHANNEL_DISC);
        dst[8..40].copy_from_slice(&self.channel_id);
        dst[40..72].copy_from_slice(&self.payee);
        dst[72..104].copy_from_slice(&self.seg_root);
        dst[104..136].copy_from_slice(&self.release_commit);
        dst[136..168].copy_from_slice(&self.split_recipient);
        dst[168..176].copy_from_slice(&self.unit_price.to_le_bytes());
        dst[176..184].copy_from_slice(&self.close_requested_at.to_le_bytes());
        dst[184..188].copy_from_slice(&self.cap_ticks.to_le_bytes());
        dst[188..192].copy_from_slice(&self.settled_tick.to_le_bytes());
        dst[192..194].copy_from_slice(&self.split_bps.to_le_bytes());
        dst[194] = self.log2_len;
        dst[195] = self.log2_chains;
        dst[196] = u8::from(self.close_requested);
        dst[197] = self.layer;
        dst[198] = 0;
        dst[199] = 0;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[0..8] != PAY_CHANNEL_DISC || src[196] > 1 {
            return None;
        }
        Some(Self {
            channel_id: arr32(src, 8),
            payee: arr32(src, 40),
            seg_root: arr32(src, 72),
            release_commit: arr32(src, 104),
            split_recipient: arr32(src, 136),
            unit_price: u64_at(src, 168),
            close_requested_at: u64_at(src, 176),
            cap_ticks: u32_at(src, 184),
            settled_tick: u32_at(src, 188),
            split_bps: u16::from_le_bytes([src[192], src[193]]),
            log2_len: src[194],
            log2_chains: src[195],
            close_requested: src[196] == 1,
            layer: src[197],
        })
    }

    /// The Merkle `PayWord` segment this channel settles against.
    pub fn segment(&self, vault_id: &Digest32, settle_dom: &Digest32, keccak: impl Keccak104) -> MerkleSegment {
        MerkleSegment {
            tab_id: *vault_id,
            seg_id: channel_seg_id(settle_dom, vault_id, &self.channel_id, keccak),
            seg_root: self.seg_root,
            log2_len: self.log2_len,
            log2_chains: self.log2_chains,
            cap_ticks: self.cap_ticks,
        }
    }

    /// What the channel may still pay: `(cap_ticks - settled_tick) * unit_price`.
    pub fn unsettled(&self) -> Result<u64, VaultError> {
        self.cap_ticks
            .checked_sub(self.settled_tick)
            .and_then(|ticks| u64::from(ticks).checked_mul(self.unit_price))
            .ok_or(VaultError::Overflow)
    }

    /// Owner action: start the close clock at `now`.
    pub fn request_close(&mut self, now: u64) -> Result<(), VaultError> {
        if self.close_requested {
            return Err(VaultError::CloseWindow);
        }
        self.close_requested = true;
        self.close_requested_at = now;
        Ok(())
    }
}

/// The payer of a channel about to be opened: builds the segment the terms commit to. Returns
/// the payer (whose emitted frames carry `channel_id` as their `allowance_id`) and `seg_root`.
#[cfg(feature = "alloc")]
#[allow(clippy::too_many_arguments)]
pub fn channel_payer(
    settle_dom: &Digest32,
    vault_id: &Digest32,
    channel_id: &Digest32,
    log2_len: u8,
    log2_chains: u8,
    cap_ticks: u32,
    seed: Digest32,
) -> Result<(MerklePaywordPayer, Digest32), VaultError> {
    let seg_id = channel_seg_id(settle_dom, vault_id, channel_id, crate::merkle::keccak256_block104);
    Ok(MerklePaywordPayer::new(*vault_id, *channel_id, seg_id, log2_len, log2_chains, cap_ticks, seed, 0)?)
}

/// The payee's streaming verifier of an open channel, from tick 0: the account keeps no preimage of
/// its settled tick to resume from. A channel that has settled takes its next frame with a path, and
/// what the payee is newly owed is `highest_tick - settled_tick` ticks, not `accrued_payout`.
#[cfg(feature = "alloc")]
pub fn channel_verifier(
    settle_dom: &Digest32,
    vault_id: &Digest32,
    channel: &PayChannel,
) -> Result<MerklePaywordVerifier, VaultError> {
    let segment = channel.segment(vault_id, settle_dom, crate::merkle::keccak256_block104);
    Ok(MerklePaywordVerifier::new(segment, channel.channel_id, channel.unit_price)?)
}

fn arr32(src: &[u8], at: usize) -> Digest32 {
    let mut out = [0u8; 32];
    out.copy_from_slice(&src[at..at + 32]);
    out
}

fn u64_at(src: &[u8], at: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&src[at..at + 8]);
    u64::from_le_bytes(w)
}

fn u32_at(src: &[u8], at: usize) -> u32 {
    let mut w = [0u8; 4];
    w.copy_from_slice(&src[at..at + 4]);
    u32::from_le_bytes(w)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::merkle::keccak256_block104 as k;

    const DOM: Digest32 = [0xD0; 32];
    const OWNER: Digest32 = [0x01; 32];
    const PAYEE: Digest32 = [0x02; 32];
    const CHANNEL: Digest32 = [0x03; 32];
    const RELEASE: Digest32 = [0x04; 32];
    const GRACE: u64 = 150;

    fn vault(deposit: u64) -> (UserVault, Digest32) {
        let nonce = [0x09; 32];
        let v = UserVault::opened(OWNER, nonce, [0u8; 32], 9, DOM, deposit, [0, 0]).unwrap();
        (v, ledger_vault_id(&DOM, &OWNER, &nonce, k))
    }

    fn terms(vault_id: &Digest32, channel_id: Digest32, cap_ticks: u32) -> (ChannelTerms, MerklePaywordPayer) {
        let (payer, seg_root) = channel_payer(&DOM, vault_id, &channel_id, 6, 4, cap_ticks, [0x77; 32]).unwrap();
        let terms = ChannelTerms {
            channel_id,
            payee: PAYEE,
            seg_root,
            release_commit: release_commitment(vault_id, &channel_id, &RELEASE, k),
            split_recipient: [0u8; 32],
            unit_price: 5,
            cap_ticks,
            split_bps: 0,
            log2_len: 6,
            log2_chains: 4,
        };
        (terms, payer)
    }

    #[test]
    fn layouts_roundtrip() {
        let (mut v, id) = vault(10_000);
        let (t, _) = terms(&id, CHANNEL, 1000);
        assert_eq!(ChannelTerms::decode(&t.encode()), Some(t));
        let mut ch = v.open_channel(&t, 254).unwrap();
        ch.request_close(77).unwrap();
        let mut buf = [0u8; PayChannel::LEN];
        ch.pack(&mut buf).unwrap();
        assert_eq!(PayChannel::LEN, 200);
        assert_eq!(PayChannel::unpack(&buf), Some(ch));
        let mut vbuf = [0u8; UserVault::LEN];
        v.pack(&mut vbuf).unwrap();
        assert_eq!(UserVault::LEN, 192);
        assert_eq!(v.last_channel_id, CHANNEL);
        assert_eq!(UserVault::unpack(&vbuf), Some(v));
        assert_eq!(UserVault::unpack(&buf), None);
    }

    #[test]
    fn failed_release_preserves_the_vault_and_channel() {
        let (mut v, id) = vault(10_000);
        let (t, mut payer) = terms(&id, CHANNEL, 1000);
        let ch = v.open_channel(&t, 0).unwrap();
        let tick = payer.issue_tick(10).unwrap();
        // Pay 50, then refund 4,950. Fail each balance check in turn.
        for mut broken in [
            UserVault { reserved_balance: 49, ..v },
            UserVault { reserved_balance: 4_999, ..v },
            UserVault { free_balance: u64::MAX, ..v },
            UserVault { open_channels: 0, ..v },
        ] {
            let before = broken;
            let mut channel = ch;
            assert_eq!(
                broken.settle(&id, &mut channel, 10, &tick.frame.preimage, tick.path(), Some(&RELEASE), 0, k),
                Err(VaultError::Overflow)
            );
            assert_eq!((broken, channel), (before, ch));
        }
    }

    #[test]
    fn any_tick_settles_once_and_release_closes_with_the_exact_refund() {
        let (mut v, id) = vault(10_000);
        let (t, mut payer) = terms(&id, CHANNEL, 1000);
        let mut ch = v.open_channel(&t, 0).unwrap();
        assert_eq!((v.free_balance, v.reserved_balance, v.open_channels), (5_000, 5_000, 1));
        // The free part stays withdrawable while the channel is open; the reservation does not.
        v.withdraw_free(4_000).unwrap();
        assert_eq!(v.withdraw_free(1_001), Err(VaultError::InsufficientFree));
        assert_eq!(v.close(), Err(VaultError::ChannelsOpen));

        // The payee streams with the unchanged tick frame and settles tick 300 from nothing.
        let mut payee = channel_verifier(&DOM, &id, &ch).unwrap();
        let first = payer.next_tick().unwrap();
        payee.verify_tick_with_path(&first.frame, first.path()).unwrap();
        let far = payer.issue_tick(300).unwrap();
        payee.verify_tick_with_path(&far.frame, far.path()).unwrap();
        let cold = payee.cold_voucher().unwrap();
        let mut hashes = 0u32;
        let counted = |input: &[u8; PAYWORD_INPUT_BYTES]| {
            hashes += 1;
            k(input)
        };
        let s = v.settle(&id, &mut ch, cold.tick, &cold.preimage, cold.path(), None, 1_500, counted).unwrap();
        assert!(hashes <= 64 + 4 + 1, "seg id + chain walk + path, got {hashes}");
        assert_eq!((s.ticks, s.paid, s.released), (300, 1_500, None));
        assert_eq!(s.split, PayoutSplit { payee: 1_275, split: 0, fee: 225 });
        assert_eq!((v.free_balance, v.reserved_balance), (1_000, 3_500));
        // Replays and lower ticks are stale.
        assert_eq!(
            v.settle(&id, &mut ch, cold.tick, &cold.preimage, cold.path(), None, 0, k),
            Err(VaultError::Voucher(TabVoucherError::StaleOrReplayTick))
        );

        // A release without an advancing voucher closes nothing.
        assert_eq!(
            v.settle(&id, &mut ch, cold.tick, &cold.preimage, cold.path(), Some(&RELEASE), 0, k),
            Err(VaultError::Voucher(TabVoucherError::StaleOrReplayTick))
        );
        let last = payer.issue_tick(420).unwrap();
        payee.verify_tick_with_path(&last.frame, last.path()).unwrap();
        let fin = payee.cold_voucher().unwrap();
        assert_eq!(
            v.settle(&id, &mut ch, fin.tick, &fin.preimage, fin.path(), Some(&[0x05; 32]), 0, k),
            Err(VaultError::BadRelease)
        );
        assert_eq!(ch.settled_tick, 300);
        let s = v.settle(&id, &mut ch, fin.tick, &fin.preimage, fin.path(), Some(&RELEASE), 0, k).unwrap();
        assert_eq!((s.ticks, s.paid, s.released), (120, 600, Some(2_900)));
        assert_eq!((v.free_balance, v.reserved_balance, v.open_channels), (3_900, 0, 0));
        // Deposit 10_000 = withdrawn 4_000 + paid 2_100 + free 3_900.
        assert_eq!(v.close(), Ok(3_900));
    }

    #[test]
    fn a_voucher_is_bound_to_its_channel_vault_and_layer() {
        let (mut v, id) = vault(100_000);
        let (t, mut payer) = terms(&id, CHANNEL, 1000);
        let mut ch = v.open_channel(&t, 0).unwrap();
        let tick = payer.issue_tick(10).unwrap();

        let (t2, _) = terms(&id, [0x33; 32], 1000);
        let mut other = v.open_channel(&t2, 0).unwrap();
        let wrong = Err(VaultError::Voucher(TabVoucherError::InvalidPaywordPreimage));
        // The same root under another channel id is another segment.
        other.seg_root = ch.seg_root;
        assert_eq!(v.settle(&id, &mut other, 10, &tick.frame.preimage, tick.path(), None, 0, k), wrong);
        // Another vault id, and another settlement layer.
        assert_eq!(v.settle(&[0xEE; 32], &mut ch, 10, &tick.frame.preimage, tick.path(), None, 0, k), wrong);
        let mut elsewhere = UserVault { settle_dom: [0xD1; 32], ..v };
        assert_eq!(elsewhere.settle(&id, &mut ch, 10, &tick.frame.preimage, tick.path(), None, 0, k), wrong);
        assert_eq!(
            v.settle(&id, &mut ch, 10, &tick.frame.preimage, &[], None, 0, k),
            Err(VaultError::Voucher(TabVoucherError::MerklePathRequired))
        );
        assert_eq!(ch.settled_tick, 0);
        v.settle(&id, &mut ch, 10, &tick.frame.preimage, tick.path(), None, 0, k).unwrap();
    }

    #[test]
    fn owner_close_waits_out_the_grace_and_the_cap_closes_at_once() {
        let (mut v, id) = vault(10_000);
        let (t, mut payer) = terms(&id, CHANNEL, 100);
        let mut ch = v.open_channel(&t, 0).unwrap();
        assert_eq!(v.close_channel(&ch, 1_000, GRACE), Err(VaultError::CloseWindow));
        ch.request_close(1_000).unwrap();
        assert_eq!(ch.request_close(1_001), Err(VaultError::CloseWindow));
        // The payee settles inside the grace.
        let tick = payer.issue_tick(40).unwrap();
        v.settle(&id, &mut ch, 40, &tick.frame.preimage, tick.path(), None, 0, k).unwrap();
        assert_eq!(v.close_channel(&ch, 1_149, GRACE), Err(VaultError::CloseWindow));
        assert_eq!(v.close_channel(&ch, 1_150, GRACE), Ok(300));
        assert_eq!((v.free_balance, v.reserved_balance, v.open_channels), (9_800, 0, 0));

        let (t, mut payer) = terms(&id, [0x44; 32], 100);
        let mut ch = v.open_channel(&t, 0).unwrap();
        let tick = payer.issue_tick(100).unwrap();
        let s = v.settle(&id, &mut ch, 100, &tick.frame.preimage, tick.path(), None, 0, k).unwrap();
        assert_eq!((s.paid, s.released), (500, Some(0)));
        assert_eq!(v.open_channels, 0);
    }

    #[test]
    fn a_channel_id_is_opened_at_most_once() {
        let (mut v, id) = vault(100_000);
        let (t, mut payer) = terms(&id, CHANNEL, 100);
        let mut ch = v.open_channel(&t, 0).unwrap();
        // The payee settles tick 40 in public, and the owner closes the channel early.
        let tick = payer.issue_tick(40).unwrap();
        v.settle(&id, &mut ch, 40, &tick.frame.preimage, tick.path(), None, 0, k).unwrap();
        ch.request_close(1_000).unwrap();
        v.close_channel(&ch, 1_000 + GRACE, GRACE).unwrap();
        assert_eq!((v.open_channels, v.reserved_balance), (0, 0));

        // The same id on the same seed would be the same segment, whose preimages up to tick 40
        // are public: it does not open again, open or closed, and neither does a lower id.
        let before = v;
        assert_eq!(v.open_channel(&t, 0), Err(VaultError::ChannelIdNotFresh));
        let (lower, _) = terms(&id, [0x02; 32], 100);
        assert_eq!(v.open_channel(&lower, 0), Err(VaultError::ChannelIdNotFresh));
        let mut just_below = CHANNEL;
        just_below[31] -= 1;
        let (below, _) = terms(&id, just_below, 100);
        assert_eq!(v.open_channel(&below, 0), Err(VaultError::ChannelIdNotFresh));
        assert_eq!(v, before);

        // A higher id opens, on a segment the old preimages are no part of.
        let mut just_above = CHANNEL;
        just_above[31] += 1;
        let (above, _) = terms(&id, just_above, 100);
        let mut reopened = v.open_channel(&above, 0).unwrap();
        assert_eq!(v.last_channel_id, just_above);
        assert_eq!(
            v.settle(&id, &mut reopened, 40, &tick.frame.preimage, tick.path(), None, 0, k),
            Err(VaultError::Voucher(TabVoucherError::InvalidPaywordPreimage))
        );
        assert_eq!(v.open_channel(&t, 0), Err(VaultError::ChannelIdNotFresh));
    }

    #[test]
    fn next_channel_id_is_always_accepted() {
        let (mut v, id) = vault(100_000);
        let first = v.next_channel_id(&[0xFF; 24]).unwrap();
        assert_eq!(first[..8], 1u64.to_be_bytes());
        v.open_channel(&terms(&id, first, 10).0, 0).unwrap();
        // Lower entropy under a higher count is still a higher id.
        let second = v.next_channel_id(&[0x00; 24]).unwrap();
        assert_eq!(second[..8], 2u64.to_be_bytes());
        v.open_channel(&terms(&id, second, 10).0, 0).unwrap();
        v.last_channel_id = [0xFF; 32];
        assert_eq!(v.next_channel_id(&[0; 24]), Err(VaultError::Overflow));
    }

    #[test]
    fn terms_are_checked_and_splits_conserve() {
        let (mut v, id) = vault(1_000);
        let (t, _) = terms(&id, CHANNEL, 1000);
        assert_eq!(v.open_channel(&t, 0), Err(VaultError::InsufficientFree));
        for bad in [
            ChannelTerms { channel_id: [0; 32], ..t },
            ChannelTerms { unit_price: 0, ..t },
            ChannelTerms { cap_ticks: 0, ..t },
            ChannelTerms { cap_ticks: 1025, ..t },
            ChannelTerms { log2_chains: 0, ..t },
            ChannelTerms { split_bps: 100, ..t },
            ChannelTerms { split_recipient: [9; 32], ..t },
            ChannelTerms { split_bps: MAX_SPLIT_BPS + 1, split_recipient: [9; 32], ..t },
            ChannelTerms { payee: OWNER, ..t },
        ] {
            assert_eq!(v.open_channel(&bad, 0), Err(VaultError::InvalidTerms));
        }
        assert_eq!(v, vault(1_000).0);
        for (total, split_bps, fee_bps) in [(0, 0, 0), (1, 2_500, 1_500), (999_999, 333, 1_500), (u64::MAX, 2_500, 10_000)] {
            let s = split_payout(total, split_bps, fee_bps).unwrap();
            assert_eq!(s.payee as u128 + s.split as u128 + s.fee as u128, total as u128);
        }
        assert_eq!(split_payout(1, 10_001, 0), None);
        assert_eq!(v.top_up(0), Err(VaultError::InvalidTerms));
        assert_eq!(v.top_up(u64::MAX), Err(VaultError::Overflow));
    }
}
