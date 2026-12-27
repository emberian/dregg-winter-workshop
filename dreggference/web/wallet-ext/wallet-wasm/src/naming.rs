// SPDX-License-Identifier: AGPL-3.0-or-later
//! Taking a name, changing what it says, and the links that others leave for it.
//!
//! The wallet reads the request and shows it; the proof is `names-wasm`'s, of the [`Job`] that is left when the user has approved. Each name has an owner secret of its own.
//! So nobody can tell by the directory that two names are one wallet's, though what each pays to may say so to whoever looks both up.

use dsig_field::keccak::digest50_framed as digest50;

use crate::engine::{Digest, solana_key, step};
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num};
use crate::keys::{Account, Keys};
use crate::solana::{account, base58};

#[path = "../../../../crates/oblivious-naming/src/job.rs"]
pub mod job;
#[path = "../../../../crates/oblivious-naming/src/mail.rs"]
#[allow(dead_code)]
pub mod mail;

use job::Job;

record! {
    /// A name for this wallet's account.
    #[derive(Clone, Debug)]
    pub struct Name {
        pub name: String,
        /// The number of the record that this one takes the place of; none for a new name.
        pub replaces: Option<Num>,
        /// The account it pays to: the wallet's own, under its one-time keys or at its Solana address.
        pub account: Hex<32>,
    }
}

record! {
    /// A payment link that somebody left for this wallet.
    #[derive(Debug)]
    pub struct Left {
        pub number: Num,
        pub seed: Hex<32>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub told struct Letter {
        pub number: Num,
        pub envelope: Bytes,
    }
}

/// As `oblivious_naming::validate_canonical_name`.
fn well_formed(name: &str) -> bool {
    let b = name.as_bytes();
    (3..=63).contains(&b.len()) && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'-') && b[0] != b'-' && b[b.len() - 1] != b'-'
}

/// As `solana_squared_node::names::Names::scope`.
fn scope(instance: &[u8; 32]) -> [u8; 32] {
    digest50(b"solana-squared.names/v1", &[&solana_key(instance)])[..32].try_into().expect("32 bytes")
}

impl Name {
    pub fn shown(&self, pins: &Pins) -> Digest {
        let of = pins.instance.map_or([0; 32], |i| i.0);
        let replaces = self.replaces.map_or(0, |n| n.0 + 1).to_le_bytes();
        digest50(b"solana2-wallet.name/v1", &[&of, self.name.as_bytes(), &replaces, &self.account.0])
    }

    /// What it does. Whether the account is the wallet's own is [`Self::job`]'s to check, which has the keys.
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(&'static str, Vec<Effect>), String> {
        pinned(pins.instance, "instance name")?;
        if !well_formed(&self.name) {
            return Err("a name has 3 to 63 of a to z, 0 to 9 and -, and no - at either end".into());
        }
        if self.replaces.is_some_and(|n| n.0 == u64::MAX) {
            return Err("a record with no number after it".into());
        }
        let effects = vec![
            info("Name", format!("@{}", self.name)),
            info("Pays to", account(&solana_key(&self.account.0), &me.public_key.0)),
            info("On Solana", base58(&me.public_key.0)),
            warn("Who can see it", "whoever looks the name up gets these addresses. The ledger does not show the name, but a guess of it can be tested"),
        ];
        Ok((if self.replaces.is_some() { "Change what a name pays to" } else { "Take a name" }, effects))
    }

    /// What it is proved from.
    pub fn job(&self, pins: &Pins, keys: &Keys, random: &[u8; 32]) -> Result<Job, String> {
        let (instance, me) = (pinned(pins.instance, "instance name")?.0, keys.account().public_key.0);
        if self.account.0 != me && self.account.0 != step::account_at(&keys.one_time(pins.vault.as_ref().map(|v| &v.0))?.vk()) {
            return Err("The account is not this wallet's. Nothing was signed.".into());
        }
        let parts: [&[u8]; 2] = [&instance, self.name.as_bytes()];
        let nonce = u64::from_le_bytes(keys.notes().secret(b"name-address", &parts)[..8].try_into().expect("8 bytes"));
        Ok(Job {
            secret: keys.notes().secret(b"name-owner", &parts),
            random: keys.notes().secret(b"name-proof", &[random, &self.shown(pins)]),
            scope: scope(&instance),
            guardians: [0; 32],
            replaces: self.replaces.map(|n| n.0),
            account: self.account.0,
            solana: me,
            payment: keys.notes().at(nonce).0,
            name: self.name.clone(),
        })
    }
}

/// The links among `letters` that are for this wallet.
pub fn open(keys: &Keys, letters: &[Letter]) -> Vec<Left> {
    let mine = |l: &Letter| Some(Left { number: l.number, seed: Hex(*keys.notes().opens(&l.envelope.0)?) });
    letters.iter().filter_map(mine).collect()
}
