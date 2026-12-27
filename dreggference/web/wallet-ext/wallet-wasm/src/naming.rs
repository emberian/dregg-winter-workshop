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
        /// Directory v2 mode (`scoped_public`, `scoped_secret`, `global_handle`, `web_attested`); omitted for v1.
        pub mode: Option<String>,
        /// Web origin domain when `mode` is `web_attested`.
        pub origin: Option<String>,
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

fn seg(b: &[u8], min: usize, max: usize) -> bool {
    (min..=max).contains(&b.len())
        && b[0] != b'-' && b[b.len() - 1] != b'-'
        && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'-')
}

/// As `oblivious_naming` (`validate_canonical_name`, `validate_canonical_path`, `validate_web_handle`, `validate_web_domain`).
fn well_formed(mode: Option<&str>, origin: Option<&str>, name: &str) -> Result<&'static str, &'static str> {
    let b = name.as_bytes();
    if origin.is_some() && mode != Some("web_attested") {
        return Err("origin is only for web handles");
    }
    match mode {
        None | Some("global_handle") => {
            if !seg(b, 3, 63) {
                return Err("a name has 3 to 63 of a to z, 0 to 9 and -, and no - at either end");
            }
            Ok(if mode.is_some() { "Global handle" } else { "Name" })
        }
        Some("scoped_public" | "scoped_secret") => {
            if b.is_empty() || b.len() > 255 || !name.split('/').all(|s| seg(s.as_bytes(), 1, 63)) {
                return Err("a scoped path has 1 to 255 bytes of /-separated lowercase labels");
            }
            Ok(if mode == Some("scoped_public") { "Scoped path" } else { "Secret path" })
        }
        Some("web_attested") => {
            let ok = (1..=127).contains(&b.len())
                && !matches!(b[0], b'-' | b'.' | b'_')
                && !matches!(b[b.len() - 1], b'-' | b'.' | b'_')
                && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(*c, b'-' | b'.' | b'_'));
            if !ok {
                return Err("a web handle has 1 to 127 of a to z, 0 to 9, ., _ and -");
            }
            if let Some(o) = origin {
                let ob = o.as_bytes();
                if !(4..=253).contains(&ob.len()) || !ob.contains(&b'.') || !o.split('.').all(|l| seg(l.as_bytes(), 1, 63)) {
                    return Err("a web origin must be a lowercase domain");
                }
            }
            Ok("Web handle")
        }
        Some(_) => Err("unknown directory mode"),
    }
}

/// As `solana_squared_node::names::Names::scope`.
fn scope(instance: &[u8; 32]) -> [u8; 32] {
    digest50(b"solana-squared.names/v1", &[&solana_key(instance)])[..32].try_into().expect("32 bytes")
}

impl Name {
    pub fn shown(&self, pins: &Pins) -> Digest {
        let of = pins.instance.map_or([0; 32], |i| i.0);
        let replaces = self.replaces.map_or(0, |n| n.0 + 1).to_le_bytes();
        match self.mode.as_deref() {
            None => digest50(b"solana2-wallet.name/v1", &[&of, self.name.as_bytes(), &replaces, &self.account.0]),
            Some(mode) => digest50(
                b"solana2-wallet.name/v2",
                &[&of, mode.as_bytes(), self.origin.as_deref().unwrap_or("").as_bytes(), self.name.as_bytes(), &replaces, &self.account.0],
            ),
        }
    }

    /// What it does. Whether the account is the wallet's own is [`Self::job`]'s to check, which has the keys.
    pub fn read(&self, pins: &Pins, me: &Account) -> Result<(&'static str, Vec<Effect>), String> {
        pinned(pins.instance, "instance name")?;
        let label = well_formed(self.mode.as_deref(), self.origin.as_deref(), &self.name)?;
        if self.replaces.is_some_and(|n| n.0 == u64::MAX) {
            return Err("a record with no number after it".into());
        }
        let display = match (self.mode.as_deref(), self.origin.as_deref()) {
            (None | Some("global_handle"), _) => format!("@{}", self.name),
            (Some("web_attested"), Some(o)) => format!("{o}/{}", self.name),
            _ => self.name.clone(),
        };
        let effects = vec![
            info(label, display),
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
