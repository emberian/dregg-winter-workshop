// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bridged SPL / Token-2022 tokens out of a frozen vault (Lean `SolanaLift.Shown.EscapeBridged`).
//!
//! Each instruction opens the bridged mint against the frozen state's registry (`resolveBridgedMint`)
//! and emits an `EscapeStatementV3` receipt with nonzero `(mint, decimals)` for `OP_ESCAPE_FROZEN`.
//! Keyed accounts reuse the exact same `consentFor` message as SOL so one-time keys never sign twice.

#[cfg(feature = "std")]
use alloc::vec::Vec;

use crate::bridge_vault::EscapeStatementV3;
use crate::claim_run::bytes;
use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::Dg;
#[cfg(feature = "std")]
use crate::wind_out::Unmade;

#[cfg(feature = "std")]
use super::{Account, Down};

/// Whole bridged-token balance of an account of the vault's ledger (plain, unmade or keyed).
pub const ACCOUNT_TOKEN: u8 = 32;
/// Whole bridged-token balance of an account 1..=3 child ledgers below the vault's ledger.
pub const BELOW_TOKEN: u8 = 33;
/// Open a run for a bridged-token private note (`kNote = 1`) or cleared Flow goods leg (`kLeg = 2`).
pub const OPEN_TOKEN_NOTE: u8 = 34;

/// Replay id of a bridged-token account escape on the vault's own ledger (disjoint from SOL `SSQEACCT`).
pub fn account_token_id(h: &impl Keccak256Oracle, key: &Dg, mint: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[b"SSQEACCK", bytes(key), mint])
}

/// Replay id of a bridged-token account escape in child ledger `name` (disjoint from SOL `SSQEBELO`).
pub fn below_token_id(h: &impl Keccak256Oracle, name: &[u8; 32], key: &Dg, mint: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[b"SSQEBELK", name, bytes(key), mint])
}

/// Per-asset holding counter name (`SSQECNT0` seed) for `(holding_ledger_name, mint)`.
pub fn asset_count_name(h: &impl Keccak256Oracle, name: &[u8; 32], mint: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[b"SSQECNTK", name, mint])
}

/// Replay id of the goods leg of a cleared Flow escrow (disjoint from money leg `SSQEPNDM`).
pub fn goods_leg_id(h: &impl Keccak256Oracle, escrow: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[b"SSQEPNDG", escrow])
}

/// Receipt statement for `amount` base units of `mint` (`decimals`) paid to `to` under `id`.
pub fn statement_asset(
    vault: &[u8; 32],
    root: &[u8; 32],
    id: Digest,
    mint: &[u8; 32],
    to: &[u8; 32],
    decimals: u8,
    amount: u64,
) -> EscapeStatementV3 {
    EscapeStatementV3 {
        instance_id: *vault,
        frozen_state_root: *root,
        escape_item_id: id,
        mint: *mint,
        recipient: *to,
        decimals: u64::from(decimals),
        amount,
    }
}

#[cfg(feature = "std")]
fn brought_arg(all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
    match all {
        Ok(b) => [&[0][..], b].concat(),
        Err((at, n)) => [&[1][..], &at.to_le_bytes(), &n.to_le_bytes()].concat(),
    }
}

#[cfg(feature = "std")]
impl Account<'_> {
    /// Payload read by [`ACCOUNT_TOKEN`] via `Crossing.brought`:
    /// `made(1) || account_opening || unmade?(105) || bridge_opening || shows`.
    pub fn token_payload(&self, bridge_opening: &[u8], shows: &[u8]) -> Vec<u8> {
        let made_of = self.unmade.map(Unmade::bytes);
        [
            &[made_of.is_some() as u8][..],
            self.opening,
            made_of.as_ref().map_or(&[][..], |b| &b[..]),
            bridge_opening,
            shows,
        ]
        .concat()
    }

    /// Instruction data for [`ACCOUNT_TOKEN`], with `all` inline or in the `SSQEBYTS` buffer account.
    pub fn token_data(&self, salt: u64, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        let there = brought_arg(all);
        [
            &[ACCOUNT_TOKEN][..],
            &salt.to_le_bytes(),
            &[self.by],
            self.vault,
            self.root,
            &self.inbox.to_le_bytes(),
            self.pins,
            self.to,
            &there,
        ]
        .concat()
    }

    /// Payload read by [`BELOW_TOKEN`] via `Crossing.brought`.
    pub fn below_token_payload(&self, way: &[Down<'_>], bridge_opening: &[u8], shows: &[u8]) -> Vec<u8> {
        let mut all: Vec<u8> = way
            .iter()
            .flat_map(|d| [d.opening, bytes(&d.program), bytes(&d.tree), &d.inbox.to_le_bytes()].concat())
            .collect();
        all.extend(self.token_payload(bridge_opening, shows));
        all
    }

    /// Instruction data for [`BELOW_TOKEN`], `deep` child ledgers down.
    pub fn below_token_data(&self, salt: u64, deep: u8, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        let there = brought_arg(all);
        [
            &[BELOW_TOKEN][..],
            &salt.to_le_bytes(),
            &[self.by],
            self.vault,
            self.root,
            &self.inbox.to_le_bytes(),
            self.pins,
            self.to,
            &[deep],
            &there,
        ]
        .concat()
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::escape_item::{PINS, account_id, below_id};
    use crate::keccak::HostKeccak256;

    #[test]
    fn bridged_replay_ids_are_domain_separated_from_sol_and_across_mints() {
        let k: Dg = [1, 2, 3, 4];
        let scope = [0xAA; 32];
        let mint_a = [0x5C; 32];
        let mint_b = [0x22; 32];
        let sol = account_id(&HostKeccak256, &k);
        let tok_a = account_token_id(&HostKeccak256, &k, &mint_a);
        let tok_b = account_token_id(&HostKeccak256, &k, &mint_b);
        assert_ne!(sol, tok_a);
        assert_ne!(tok_a, tok_b);

        let b_sol = below_id(&HostKeccak256, &scope, &k);
        let b_tok_a = below_token_id(&HostKeccak256, &scope, &k, &mint_a);
        assert_ne!(b_sol, b_tok_a);
        assert_ne!(tok_a, b_tok_a);

        let cnt_a = asset_count_name(&HostKeccak256, &scope, &mint_a);
        let cnt_b = asset_count_name(&HostKeccak256, &scope, &mint_b);
        assert_ne!(cnt_a, scope);
        assert_ne!(cnt_a, cnt_b);

        let escrow = [0x77; 32];
        let money = HostKeccak256.keccak256_slices(&[b"SSQEPNDM", &escrow]);
        let goods = goods_leg_id(&HostKeccak256, &escrow);
        assert_ne!(money, goods);
    }

    #[test]
    fn token_payload_and_data_encode_inline_and_buffered_headers() {
        let vault = [1; 32];
        let root = [2; 32];
        let pins = [3; PINS];
        let to = [4; 32];
        let opening = [0xAA; 40];
        let bridge_open = [0xBB; 33];
        let a = Account { by: 2, vault: &vault, root: &root, inbox: 9, pins: &pins, to: &to, opening: &opening, unmade: None };
        let payload = a.token_payload(&bridge_open, &[0]);
        assert_eq!(payload.len(), 1 + 40 + 33 + 1);
        assert_eq!(payload[0], 0);
        let inline = a.token_data(77, Ok(&payload));
        assert_eq!(inline[0], ACCOUNT_TOKEN);
        assert_eq!(&inline[1..9], &77u64.to_le_bytes());
        assert_eq!(inline[1 + 8 + 1 + 32 + 32 + 8 + PINS + 32], 0);
        let buffered = a.token_data(77, Err((40, payload.len() as u32)));
        assert_eq!(buffered[0], ACCOUNT_TOKEN);
        assert_eq!(buffered[1 + 8 + 1 + 32 + 32 + 8 + PINS + 32], 1);
        assert_eq!(buffered.len(), 1 + 8 + 1 + 32 + 32 + 8 + PINS + 32 + 9);
    }
}
