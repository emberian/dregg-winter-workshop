// SPDX-License-Identifier: AGPL-3.0-or-later
//! Showing something about one's notes to one reader.
//!
//! Of each note the reader learns its commitment and place in the pool. Beside that, as the user chooses:
//!
//! * **innocence**: paths that show the deposit in a publisher's clean set and outside the sorted gaps of its bad set, under roots
//!   the reader named (`Pool5AssociationRoots`; the leaves are those `pool5AssociationProofCircuit` opens). It says nothing of
//!   the amount, the asset or the owner. It does say which deposit it is about: unlike the pool's own association proof, this
//!   is not in zero knowledge;
//! * **opening**: the note itself, whose commitment the reader computes again.
//!
//! The statement names the reader, its challenge and the last second it is good for, and the wallet's device signs it under a context
//! of its own, so it is no approval of anything.

use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_joinsplit::{pool5_assoc_clean_leaf, pool5_assoc_gap_leaf};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_realcrypto::mldsa65;

use crate::intent::{Effect, Review, info, warn};
use crate::json::{Bytes, Hex, Num};

/// The FIPS 204 context of a disclosure.
pub const CTX: &[u8] = b"dregg/pq-disclosure/v1";

record! {
    #[derive(Clone, Debug)]
    pub struct PathStep {
        position: u8,
        siblings: [Hex<32>; 3],
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Innocence {
        clean_path: Vec<PathStep>,
        /// The gap of the bad set that the deposit's key, its place and one, is inside.
        gap: [Num; 2],
        gap_path: Vec<PathStep>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Opening {
        asset: Hex<32>,
        amount: Num,
        owner_root: Hex<32>,
        salt: Hex<24>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Item {
        commitment: Hex<32>,
        leaf_index: Num,
        innocence: Option<Innocence>,
        opening: Option<Opening>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Request {
        /// The reader's origin, as the browser names it.
        audience: String,
        challenge: Hex<32>,
        /// Unix seconds.
        expires: Num,
        scope: Hex<32>,
        clean_root: Hex<32>,
        bad_gap_root: Hex<32>,
        items: Vec<Item>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Disclosure {
        pub statement: Request,
        pub public_key: Bytes,
        pub signature: Bytes,
    }
}

/// The root over `leaf`. One form for each path: a position is below four.
fn root(leaf: &[u8; 32], path: &[PathStep]) -> Option<[u8; 32]> {
    if !(1..=12).contains(&path.len()) || path.iter().any(|s| s.position > 3) {
        return None;
    }
    let path: Vec<_> = path.iter().map(|s| QuadStep { position: s.position, siblings: s.siblings.map(|x| x.0) }).collect();
    Some(quad_path_root(leaf, &path))
}

impl Item {
    fn check(&self, r: &Request) -> Result<(), String> {
        if let Some(i) = &self.innocence {
            if root(&pool5_assoc_clean_leaf(self.leaf_index.0, &self.commitment.0), &i.clean_path) != Some(r.clean_root.0) {
                return Err("The deposit is not in the clean set.".into());
            }
            let key = self.leaf_index.0.checked_add(1).ok_or("a place in the pool")?;
            let outside = i.gap[0].0 < key && key < i.gap[1].0;
            if !outside || root(&pool5_assoc_gap_leaf(i.gap[0].0, i.gap[1].0), &i.gap_path) != Some(r.bad_gap_root.0) {
                return Err("The deposit is not shown to be outside the bad set.".into());
            }
        }
        if let Some(o) = &self.opening {
            if DrgPool5Note::standard(o.asset.0, o.amount.0, o.owner_root.0, o.salt.0).commitment() != self.commitment.0 {
                return Err("The opening is of another note.".into());
            }
        }
        Ok(())
    }

    fn bytes(&self) -> Vec<u8> {
        let mut b = [&self.commitment.0[..], &self.leaf_index.0.to_le_bytes()].concat();
        let path = |b: &mut Vec<u8>, p: &[PathStep]| {
            b.push(p.len() as u8);
            p.iter().for_each(|s| {
                b.push(s.position);
                s.siblings.iter().for_each(|x| b.extend(x.0));
            });
        };
        b.push(self.innocence.is_some() as u8);
        if let Some(i) = &self.innocence {
            path(&mut b, &i.clean_path);
            i.gap.iter().for_each(|n| b.extend(n.0.to_le_bytes()));
            path(&mut b, &i.gap_path);
        }
        b.push(self.opening.is_some() as u8);
        if let Some(o) = &self.opening {
            b.extend([&o.asset.0[..], &o.amount.0.to_le_bytes(), &o.owner_root.0, &o.salt.0].concat());
        }
        b
    }
}

impl Request {
    fn digest(&self) -> [u8; 50] {
        let items: Vec<Vec<u8>> = self.items.iter().map(Item::bytes).collect();
        let head = [&self.challenge.0[..], &self.expires.0.to_le_bytes(), &self.scope.0, &self.clean_root.0, &self.bad_gap_root.0].concat();
        let mut parts: Vec<&[u8]> = vec![self.audience.as_bytes(), &head];
        parts.extend(items.iter().map(Vec::as_slice));
        digest50(b"solana2-wallet.disclosure/v1", &parts)
    }

    /// What the reader learns. An item that does not hold is refused: the wallet vouches for nothing it did not check.
    pub fn review(&self) -> Result<Review, String> {
        if self.items.is_empty() || self.items.len() > 64 {
            return Err("Choose between one note and 64.".into());
        }
        let mut effects: Vec<Effect> = vec![info("Reader", self.audience.clone()), info("Good until", format!("{} (Unix time)", self.expires.0))];
        for x in &self.items {
            x.check(self)?;
            let note = format!("note {} at place {}", crate::json::hex(&x.commitment.0[..8]), x.leaf_index.0);
            effects.push(warn("Learns that you hold", note.clone()));
            if x.innocence.is_some() {
                effects.push(info("Learns", format!("{note} is a deposit of the clean set and not of the bad set. Not its amount, asset or owner")));
            }
            if let Some(o) = &x.opening {
                let asset = if o.asset.0 == [0; 32] { "SOL (lamports)".into() } else { crate::solana::base58(&o.asset.0) };
                effects.push(warn("Learns the whole of", format!("{note}: {} of {asset}, and its owner root", o.amount.0)));
            }
        }
        Ok(Review { title: "Show something about your notes".into(), effects, shown: Hex(self.digest()), refused: None })
    }
}

impl Disclosure {
    /// The reader's check, but for its own challenge, name and clock. How many notes it is told of.
    pub fn verify(&self) -> Result<usize, String> {
        let digest = self.statement.review()?.shown.0;
        if !mldsa65::verify(&self.public_key.0, &digest, CTX, &self.signature.0) {
            return Err("The signature is not of this disclosure.".into());
        }
        Ok(self.statement.items.len())
    }
}
