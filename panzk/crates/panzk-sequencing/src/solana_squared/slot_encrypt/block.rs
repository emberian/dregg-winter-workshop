// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a batch carries of its orders' opening, the void rule, and who pays for a void.
//!
//! For each order of the batch the key part carries one of two
//! things. *Opened*: the ciphertext's tape, from which every verifier
//! rebuilds the whole ciphertext, every member's wrap included, and reads
//! the plaintext, with no key ([`Committee::reopen`]). *Void*: a mark. A key
//! part with any void also carries, once, the batch's key set: exactly t
//! valid releases for it, which every verifier checks against the
//! committee and with which it confirms that each voided ciphertext fails
//! to open. A void the key set does not confirm makes the key part invalid,
//! so a builder cannot pass a good ciphertext off as bad; a key set without
//! a void is refused too, so the bytes of a key set are always some voided
//! order's.
//!
//! The verdict is a function of the ciphertext ([`Combined::open`](super::Combined::open)),
//! so the key set the builder chose decides nothing: every set of t valid
//! keys gives the same verdicts. One key set serves every order of the
//! batch, so the bytes a void forces are bounded per batch, whatever the
//! number of orders spoiled.
//!
//! Who pays ([`settle`]). Every order reserves, beside its own fee, the fee
//! of one key set at the price of a published byte. When the batch settles,
//! the key set's fee is taken from the reservations of the voided orders in
//! equal parts (the remainder one unit each to the lowest voided tickets) and
//! every other reservation is returned. A sender whose ciphertext opens pays
//! nothing for the key set, whatever others did; the spoilers together pay
//! exactly what the key set costs. Lean
//! `SlotEncryption.void_settle_honest_free_and_spoilers_cover_exact_cost`.
use super::{Committee, Error, Hash, Release};
use std::collections::BTreeMap;

/// The plaintexts a key part opens, in ticket order: None for a void.
pub type Opened = Vec<(u32, Option<Vec<u8>>)>;

/// What the key part says of one order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Opened { ticket: u32, tape: Vec<u8> },
    Void { ticket: u32 },
}

impl Entry {
    pub fn ticket(&self) -> u32 {
        match self {
            Self::Opened { ticket, .. } | Self::Void { ticket } => *ticket,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyPart {
    /// One entry per order, in ticket order.
    pub entries: Vec<Entry>,
    /// Exactly t releases for the batch, present exactly when an entry is
    /// void.
    pub keys: Option<Vec<Release>>,
}

/// Why a verifier refuses a key part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Invalid {
    /// The entries are not the batch's tickets in ticket order.
    Tickets,
    /// This ticket's tape does not rebuild its ciphertext.
    Opened(u32),
    /// A void with no key set.
    VoidWithoutKeys,
    /// A key set with no void.
    KeysWithoutVoid,
    /// The key set does not hold exactly t releases.
    KeyCount,
    /// The key set is not t distinct valid releases for the batch.
    Keys(Error),
    /// The key set opens this voided ciphertext.
    NotVoid(u32),
}

/// Bytes of one release in a key set: member (2 bytes) and the 4-bit-packed key.
pub fn release_len(c: &Committee) -> usize {
    c.setup.release_entry_len()
}

impl KeyPart {
    /// ticket:u32 || 0 || tape, or ticket:u32 || 1, per entry; then the key
    /// set as count:u16 || (member:u16 || key) per release.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = (self.entries.len() as u32).to_le_bytes().to_vec();
        for e in &self.entries {
            out.extend(e.ticket().to_le_bytes());
            match e {
                Entry::Opened { tape, .. } => {
                    out.push(0);
                    out.extend(tape);
                }
                Entry::Void { .. } => out.push(1),
            }
        }
        let keys = self.keys.as_deref().unwrap_or(&[]);
        out.extend((keys.len() as u16).to_le_bytes());
        for r in keys {
            out.extend((r.member as u16).to_le_bytes());
            out.extend(&r.bytes);
        }
        out
    }

    /// Bytes of the key set alone.
    pub fn key_set_len(&self) -> usize {
        self.keys
            .as_deref()
            .map_or(0, |k| k.iter().map(|r| 2 + r.bytes.len()).sum())
    }
}

impl Committee<'_> {
    /// The builder's key part for the orders `cts` (ticket order) of the batch
    /// `id`, from whatever releases it holds: at least t valid ones.
    pub fn key_part(
        &self,
        id: &Hash,
        cts: &[(u32, &[u8])],
        releases: &[Release],
    ) -> Result<KeyPart, Error> {
        let mut seen = vec![false; self.setup.n];
        let mut chosen = Vec::with_capacity(self.t);
        let mut keys = Vec::with_capacity(self.t);

        for r in releases {
            if r.member >= seen.len() || seen[r.member] {
                continue;
            }

            let Ok(z) = self.checked(id, r) else {
                continue;
            };

            seen[r.member] = true;
            keys.push((r.member, z));
            chosen.push(r);

            if keys.len() == self.t {
                break;
            }
        }

        if keys.len() < self.t {
            return Err(Error::TooFew);
        }

        let public = self.all_public_keys(id);
        let ctx = super::cipher::BlockCtx::new(
            self.setup, self.slot, self.t, self.mode, *id, &public,
        );

        let entries: Vec<Entry> = cts.iter()
            .map(|&(ticket, ct)| match ctx.open(&keys, ct) {
                Ok((tape, _)) => Entry::Opened { ticket, tape },
                Err(_) => Entry::Void { ticket },
            })
            .collect();
        let void = entries.iter().any(|e| matches!(e, Entry::Void { .. }));
        Ok(KeyPart {
            entries,
            keys: void.then(|| chosen.into_iter().cloned().collect()),
        })
    }

    /// The verifier's check of a key part: the plaintexts it opens, in
    /// ticket order, None for a void.
    pub fn check_key_part(
        &self,
        id: &Hash,
        cts: &[(u32, &[u8])],
        part: &KeyPart,
    ) -> Result<Opened, Invalid> {
        if part.entries.len() != cts.len()
            || part
                .entries
                .iter()
                .zip(cts)
                .any(|(e, (t, _))| e.ticket() != *t)
        {
            return Err(Invalid::Tickets);
        }
        let void = part.entries.iter().any(|e| matches!(e, Entry::Void { .. }));
        let key = match (&part.keys, void) {
            (None, true) => return Err(Invalid::VoidWithoutKeys),
            (Some(_), false) => return Err(Invalid::KeysWithoutVoid),
            (None, false) => None,
            (Some(keys), true) => {
                if keys.len() != self.t {
                    return Err(Invalid::KeyCount);
                }
                Some(self.combine(id, keys).map_err(Invalid::Keys)?)
            }
        };
        let mut out = Vec::with_capacity(cts.len());
        for (e, &(ticket, ct)) in part.entries.iter().zip(cts) {
            match e {
                Entry::Opened { tape, .. } => {
                    let tx = self
                        .reopen(id, ct, tape)
                        .map_err(|_| Invalid::Opened(ticket))?;
                    out.push((ticket, Some(tx)));
                }
                Entry::Void { .. } => {
                    let key = key.as_ref().expect("a void has a key set");
                    if key.open(ct).is_ok() {
                        return Err(Invalid::NotVoid(ticket));
                    }
                    out.push((ticket, None));
                }
            }
        }
        Ok(out)
    }

    /// What every order reserves for a key set: its bytes at the price of a
    /// published byte.
    pub fn key_set_reservation(&self, per_byte: u64) -> u64 {
        ((2 + self.t * release_len(self)) as u64).saturating_mul(per_byte)
    }
}

/// What one order's key-set reservation comes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settled {
    pub charged: u64,
    pub refunded: u64,
}

/// Settle every order's key-set reservation (`reserved` each) for a checked
/// key part whose key set cost `cost`, which is no more than `reserved`.
/// Lean `SlotEncryption.settle`: the i-th void entry pays `cost / v`, and one
/// more while `i < cost % v`.
pub fn settle(part: &KeyPart, reserved: u64, cost: u64) -> BTreeMap<u32, Settled> {
    settle_entries(&part.entries, reserved, cost)
}

/// Apply the same rounding to the verified entries whose fee legs succeeded.
/// Callers preserve ticket order so the first remainder tickets are canonical.
pub fn settle_entries(entries: &[Entry], reserved: u64, cost: u64) -> BTreeMap<u32, Settled> {
    let void = |e: &Entry| matches!(e, Entry::Void { .. });
    let (each, rest) = match entries.iter().filter(|e| void(e)).count() as u64 {
        0 => (0, 0),
        v => (cost / v, cost % v),
    };
    let mut before = 0;
    entries
        .iter()
        .map(|e| {
            let charged = match void(e) {
                true => {
                    before += 1;
                    (each + u64::from(before <= rest)).min(reserved)
                }
                false => 0,
            };
            (
                e.ticket(),
                Settled {
                    charged,
                    refunded: reserved - charged,
                },
            )
        })
        .collect()
}
