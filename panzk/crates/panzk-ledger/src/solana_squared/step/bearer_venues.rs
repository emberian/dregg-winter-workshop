// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transferable positions use separate verifier keys. In particular the
//! owner of an old named bin cannot bypass a sale by signing a tap-out,
//! and a cover with fixed beneficiaries cannot be cashed as a receipt.
//! Both the kernel and the step receiver check the same economic deltas.

use super::{LIMIT, Root, home_of, short, wide};
use super::super::dark_ladder::{DarkLadderKey, DarkLadderLeg, DarkLadderMove, DarkLadderVault, EntrySide,
    bin_sub_asset_kind, vault_commitment};
use super::super::evidence::{PolytopeEscrow, home};
use super::super::scoring_dealer::derive_drg_right_sub_asset;
use super::super::{Balances, Digest, Key, LegStatement, NATIVE, net};
use crate::bushel_host::digest50;

/// One whole collateral receipt, including both its claim and its refund.
pub const COVER_KIND: u64 = 0;

fn exact(st: &LegStatement, moved: Balances) -> Result<(), String> {
    let got: Balances = st.deltas.iter().map(|d| (d.asset, i128::from(d.delta))).collect();
    if got.iter().chain(&moved).any(|(a, _)| net(&got, *a) != net(&moved, *a)) {
        return Err("the bearer position and collateral did not move together".into());
    }
    Ok(())
}

impl PolytopeEscrow {
    /// A whole, transferable cover. Unlike a split settlement the same
    /// holder owns both sides, whose sum is always the amount posted.
    pub fn bearer_vk(&self) -> Digest {
        digest50(b"solana-squared.vk.bearer-cover/v1", &[])
    }

    pub fn bearer_home(&self, step: bool) -> Key {
        if step {
            wide(&home_of(&short(&self.bearer_vk()), None, &self.commitment(), 0))
        } else {
            home(&self.bearer_vk(), None, &wide(&self.commitment()), 0)
        }
    }

    pub fn bearer_state(&self, nonce: u64) -> Result<Root, String> {
        match nonce {
            0 => Ok(self.commitment()),
            1 | 2 => Ok(super::chain(&[self.commitment(), [nonce, 0, 0, 0]])),
            _ => Err("cover already redeemed".into()),
        }
    }

    pub(in crate::solana_squared) fn check_bearer(&self, st: &LegStatement, step: bool) -> Result<(), String> {
        if self.posted == 0 || self.posted >= LIMIT || st.key != self.bearer_home(step) || st.nonce > 1
            || st.before != wide(&self.bearer_state(st.nonce)?) || st.after != wide(&self.bearer_state(st.nonce + 1)?) {
            return Err("not the funding or release of this bearer cover".into());
        }
        let sign = if st.nonce == 0 { 1 } else { -1 };
        exact(st, vec![(NATIVE, sign * i128::from(self.posted)), (derive_drg_right_sub_asset(&st.key, COVER_KIND), -sign)])
    }
}

impl DarkLadderKey {
    pub fn bearer_vk(&self) -> Digest {
        digest50(b"solana-squared.vk.bearer-ladder/v1", &[&self.digest()])
    }

    pub fn bearer_home(&self, step: bool) -> Key {
        let first = vault_commitment(&DarkLadderVault::new(vec![], 0).expect("empty ladder"));
        if step {
            wide(&home_of(&short(&self.bearer_vk()), None, &short(&first), 0))
        } else {
            home(&self.bearer_vk(), None, &first, 0)
        }
    }
}

impl DarkLadderLeg {
    pub fn bin_label(kind: u64) -> [u8; 32] {
        let mut label = [0; 32];
        label[..8].copy_from_slice(&kind.to_le_bytes());
        label
    }

    /// One indivisible receipt per post. Under this distinct key, the
    /// owner field is a stable public label for the position. The right to
    /// remove it follows the receipt, including across a cursor sweep.
    pub fn bearer_step(&self) -> Result<(DarkLadderVault, i128, i128, Option<(u64, i64)>), String> {
        let (after, cash, tokens, _) = self.step()?;
        let receipt = match &self.action {
            DarkLadderMove::PostBin { owner, .. } => {
                let side = if tokens != 0 { EntrySide::Base } else { EntrySide::Quote };
                let kind = bin_sub_asset_kind(after.last_bin_id, side);
                if *owner != Self::bin_label(kind) { return Err("wrong label for the new bin".into()); }
                Some((kind, 1))
            }
            DarkLadderMove::TapOut { owner, price: None } => {
                let lot = self.before.book.iter().find(|l| l.owner == *owner).ok_or("empty position")?;
                let side = if owner[0] & 1 == 0 { EntrySide::Base } else { EntrySide::Quote };
                let kind = bin_sub_asset_kind(lot.bin_id, side);
                if *owner != Self::bin_label(kind) || after.book.iter().any(|l| l.bin_id == lot.bin_id) {
                    return Err("a bearer bin leaves as a whole".into());
                }
                Some((kind, -1))
            }
            DarkLadderMove::TapOut { .. } => return Err("a bearer bin leaves as a whole".into()),
            DarkLadderMove::Sweep { .. } | DarkLadderMove::ClearFlow { .. } => None,
        };
        Ok((after, cash, tokens, receipt))
    }

    pub(in crate::solana_squared) fn check_bearer(&self, st: &LegStatement, step: bool) -> Result<(), String> {
        let name = |d| if step { wide(&short(&d)) } else { d };
        let (after, cash, tokens, receipt) = self.bearer_step()?;
        if st.key != self.key.bearer_home(step) || st.before != name(vault_commitment(&self.before))
            || st.after != name(vault_commitment(&after)) {
            return Err("another bearer ladder or transition".into());
        }
        let mut moved = vec![(NATIVE, cash), (self.key.asset, tokens)];
        if let Some((kind, units)) = receipt {
            let right = derive_drg_right_sub_asset(&st.key, kind);
            if right == self.key.asset { return Err("a bin cannot be its own reserve".into()); }
            moved.push((right, -i128::from(units)));
        }
        exact(st, moved)
    }
}
