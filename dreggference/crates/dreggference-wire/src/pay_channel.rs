// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `UserVault` + `PayChannel` on Solana: the addresses, opcodes, account lists and instruction
//! bodies around the settlement state machine of [`dregg_tab::vault`], which this module
//! re-exports and which every other settlement layer runs unchanged.
//!
//! ```text
//! vault       = PDA [b"uvault", owner, nonce]              192 B, one per (owner, nonce)
//! vault_token = PDA [b"uvault_tok", vault]                 SPL / Token-2022 vaults only
//! channel     = PDA [b"pchan", vault, channel_id]          200 B, created per payee on demand
//! ```
//!
//! A vault's channel ids only go up ([`UserVault::next_channel_id`]), so the address and the
//! `PayWord` segment of a closed channel are never live again.
//!
//! A vault holds SOL in its own account above rent, or tokens in `vault_token`. Its
//! `settle_dom` is the program id and its id in every `PayWord` hash is its address. Every
//! account an instruction locks is keyed by the vault or the channel it acts on, so vaults,
//! and channels of different vaults, settle in parallel.
//!
//! | opcode | instruction             | authority                         |
//! |--------|-------------------------|-----------------------------------|
//! | `64`   | `OPEN_VAULT`            | owner signs                       |
//! | `65`   | `TOP_UP_VAULT`          | anyone funding it                 |
//! | `66`   | `WITHDRAW_VAULT_FREE`   | owner signs; any time             |
//! | `67`   | `CLOSE_VAULT`           | owner signs; no open channel      |
//! | `68`   | `OPEN_PAY_CHANNEL`      | owner signs                       |
//! | `69`   | `SETTLE_PAY_CHANNEL`    | none; payee signs with a release  |
//! | `70`   | `REQUEST_CHANNEL_CLOSE` | owner signs                       |
//! | `71`   | `CLOSE_PAY_CHANNEL`     | none: after the grace             |
//!
//! A settlement that closes its channel (a release preimage, or the last tick of the cap) and
//! `CLOSE_PAY_CHANNEL` both close the channel account and return its rent to the owner.

pub use dregg_tab::merkle::MAX_MERKLE_PATH;
pub use dregg_tab::vault::*;

use dregg_tab::Digest32;

pub const SEED_USER_VAULT: &[u8] = b"uvault";
pub const SEED_VAULT_TOKEN: &[u8] = b"uvault_tok";
pub const SEED_PAY_CHANNEL: &[u8] = b"pchan";

/// Slots a payee has to settle after the owner requests a channel's close (`~29 min` at
/// `400 ms/slot`): long enough to outlast a restart, an RPC outage, or a leader withholding the
/// payee's settlement, the same span the `Dispute58` court gives each turn.
pub const CHANNEL_CLOSE_GRACE_SLOTS: u64 = 4_320;

pub mod ix {
    pub const OPEN_VAULT: u8 = 64;
    pub const TOP_UP_VAULT: u8 = 65;
    pub const WITHDRAW_VAULT_FREE: u8 = 66;
    pub const CLOSE_VAULT: u8 = 67;
    pub const OPEN_PAY_CHANNEL: u8 = 68;
    pub const SETTLE_PAY_CHANNEL: u8 = 69;
    pub const REQUEST_CHANNEL_CLOSE: u8 = 70;
    pub const CLOSE_PAY_CHANNEL: u8 = 71;
}

/// Account lists. A SOL vault uses the `*_SOL_LEN` prefix of each list; a token vault the whole
/// list.
pub mod accounts {
    /// `OPEN_VAULT`: `[owner (signer, w), vault (w), system]`, then
    /// `[mint, owner_token (w), vault_token (w), token_program]`.
    pub const OPEN_VAULT_SOL_LEN: usize = 3;
    pub const OPEN_VAULT_SPL_LEN: usize = 7;
    pub const OPEN_VAULT_SYSTEM: usize = 2;

    /// `TOP_UP_VAULT`, SOL: `[funder (signer, w), vault (w), system]`; tokens:
    /// `[funder (signer), vault (w), mint, funder_token (w), vault_token (w), token_program]`.
    pub const TOP_UP_SOL_LEN: usize = 3;
    pub const TOP_UP_SPL_LEN: usize = 6;

    /// `WITHDRAW_VAULT_FREE` and `CLOSE_VAULT`: `[owner (signer, w), vault (w)]`, then
    /// `[mint, owner_token (w), vault_token (w), token_program]`.
    pub const OWNER_SOL_LEN: usize = 2;
    pub const OWNER_SPL_LEN: usize = 6;

    /// The token accounts of the lists above, counted from the first of them.
    pub const TOKEN_MINT: usize = 0;
    pub const TOKEN_USER: usize = 1;
    pub const TOKEN_VAULT: usize = 2;
    pub const TOKEN_PROGRAM: usize = 3;

    /// `OPEN_PAY_CHANNEL`: `[owner (signer, w), vault (w), channel (w), system]`.
    pub const OPEN_CHANNEL_LEN: usize = 4;
    pub const OPEN_CHANNEL_SYSTEM: usize = 3;

    /// `SETTLE_PAY_CHANNEL`:
    /// `[vault (w), channel (w), config, owner (w), payee (w), treasury (w), split (w)]`, then
    /// `[mint, vault_token (w), token_program]`. For a token vault `payee`, `treasury` and
    /// `split` are token accounts. `split` is the channel's `split_recipient`, or any writable
    /// account when the channel has none.
    ///
    /// A settlement carrying the release secret appends `payee_authority (signer)`, the channel's
    /// payee wallet. The owner generated the `PayWord` chain and holds every tick's preimage, so
    /// a release it saw in flight would otherwise let it settle-and-close at `settled + 1`
    /// ahead of the payee's own settlement.
    pub const SETTLE_SOL_LEN: usize = 7;
    pub const SETTLE_SPL_LEN: usize = 10;
    pub const SETTLE_RELEASE_SOL_LEN: usize = SETTLE_SOL_LEN + 1;
    pub const SETTLE_RELEASE_SPL_LEN: usize = SETTLE_SPL_LEN + 1;
    pub const SETTLE_VAULT: usize = 0;
    pub const SETTLE_CHANNEL: usize = 1;
    pub const SETTLE_CONFIG: usize = 2;
    pub const SETTLE_OWNER: usize = 3;
    pub const SETTLE_PAYEE: usize = 4;
    pub const SETTLE_TREASURY: usize = 5;
    pub const SETTLE_SPLIT: usize = 6;
    pub const SETTLE_MINT: usize = 7;
    pub const SETTLE_VAULT_TOKEN: usize = 8;
    pub const SETTLE_TOKEN_PROGRAM: usize = 9;

    /// `REQUEST_CHANNEL_CLOSE`: `[owner (signer), vault, channel (w)]`.
    pub const REQUEST_CLOSE_LEN: usize = 3;
    /// `CLOSE_PAY_CHANNEL`: `[vault (w), channel (w), owner (w)]`.
    pub const CLOSE_CHANNEL_LEN: usize = 3;
}

/// Body of `OPEN_VAULT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenVaultArgs {
    pub nonce: Digest32,
    /// Initial deposit; may be zero.
    pub deposit: u64,
    /// Decimals of the mint (ignored for SOL).
    pub decimals: u8,
}

impl OpenVaultArgs {
    pub const LEN: usize = 32 + 8 + 1;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.nonce);
        out[32..40].copy_from_slice(&self.deposit.to_le_bytes());
        out[40] = self.decimals;
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        let mut nonce = [0u8; 32];
        nonce.copy_from_slice(&src[0..32]);
        let mut deposit = [0u8; 8];
        deposit.copy_from_slice(&src[32..40]);
        Some(Self { nonce, deposit: u64::from_le_bytes(deposit), decimals: src[40] })
    }
}

/// Body of `SETTLE_PAY_CHANNEL`:
/// `tick u32 LE || preimage 32 || has_release u8 || [release 32] || path (n x 32)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettleChannelArgs {
    /// Cumulative tick to settle.
    pub tick: u32,
    pub preimage: Digest32,
    /// The payee's release secret: closes the channel with this settlement.
    pub release: Option<Digest32>,
    pub path_len: u8,
    /// The chain's siblings, leaf level first; entries past `path_len` are zero.
    pub path: [Digest32; MAX_MERKLE_PATH],
}

impl SettleChannelArgs {
    pub const MAX_LEN: usize = 4 + 32 + 1 + 32 + 32 * MAX_MERKLE_PATH;

    /// `None` if `path` is longer than [`MAX_MERKLE_PATH`].
    pub fn new(tick: u32, preimage: Digest32, release: Option<Digest32>, path: &[Digest32]) -> Option<Self> {
        if path.len() > MAX_MERKLE_PATH {
            return None;
        }
        let mut held = [[0u8; 32]; MAX_MERKLE_PATH];
        held[..path.len()].copy_from_slice(path);
        Some(Self { tick, preimage, release, path_len: path.len() as u8, path: held })
    }

    pub fn path(&self) -> &[Digest32] {
        &self.path[..usize::from(self.path_len).min(MAX_MERKLE_PATH)]
    }

    /// The body and its length.
    pub fn encode(&self) -> ([u8; Self::MAX_LEN], usize) {
        let mut out = [0u8; Self::MAX_LEN];
        out[0..4].copy_from_slice(&self.tick.to_le_bytes());
        out[4..36].copy_from_slice(&self.preimage);
        let mut at = 37;
        if let Some(release) = &self.release {
            out[36] = 1;
            out[at..at + 32].copy_from_slice(release);
            at += 32;
        }
        for sibling in self.path() {
            out[at..at + 32].copy_from_slice(sibling);
            at += 32;
        }
        (out, at)
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() < 37 || src[36] > 1 {
            return None;
        }
        let mut preimage = [0u8; 32];
        preimage.copy_from_slice(&src[4..36]);
        let mut rest = &src[37..];
        let release = if src[36] == 1 {
            if rest.len() < 32 {
                return None;
            }
            let mut release = [0u8; 32];
            release.copy_from_slice(&rest[..32]);
            rest = &rest[32..];
            Some(release)
        } else {
            None
        };
        if rest.len() % 32 != 0 || rest.len() / 32 > MAX_MERKLE_PATH {
            return None;
        }
        let mut path = [[0u8; 32]; MAX_MERKLE_PATH];
        for (dst, chunk) in path.iter_mut().zip(rest.chunks_exact(32)) {
            dst.copy_from_slice(chunk);
        }
        Some(Self {
            tick: u32::from_le_bytes([src[0], src[1], src[2], src[3]]),
            preimage,
            release,
            path_len: (rest.len() / 32) as u8,
            path,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bodies_roundtrip_and_reject_ragged_input() {
        let open = OpenVaultArgs { nonce: [7; 32], deposit: 9_000, decimals: 6 };
        assert_eq!(OpenVaultArgs::decode(&open.encode()), Some(open));
        assert_eq!(OpenVaultArgs::decode(&open.encode()[..40]), None);

        let path = [[1u8; 32], [2u8; 32], [3u8; 32]];
        for release in [None, Some([9u8; 32])] {
            let args = SettleChannelArgs::new(77, [5; 32], release, &path).unwrap();
            let (bytes, len) = args.encode();
            assert_eq!(len, 37 + 32 * usize::from(release.is_some()) + 96);
            assert_eq!(SettleChannelArgs::decode(&bytes[..len]), Some(args));
            assert_eq!(SettleChannelArgs::decode(&bytes[..len - 1]), None);
        }
        assert!(SettleChannelArgs::new(1, [0; 32], None, &[[0u8; 32]; MAX_MERKLE_PATH + 1]).is_none());
        let mut bad_flag = [0u8; 37];
        bad_flag[36] = 2;
        assert_eq!(SettleChannelArgs::decode(&bad_flag), None);
    }
}
