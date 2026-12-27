// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who signs for an account with one-time keys, by one secret.
//!
//! An account stays at the address of the first key its secret makes, and has one key after another ([`panzk_zkvm::solana_squared::step::Keys`]). Whoever signs reads from the ledger
//! which it has now, and when three quarters of that one's are used sends the change to the next with what it signs, in one action ([`MempoolAction::ChangeKey`]). So nobody has to
//! think of it, and no account comes to its last one-time key.
//!
//! A one-time key signs one message ([`crate::honest_cores::holder_plan`]). In each network the secret makes other keys, and what they signed for is kept: beside the secret's file, in `<file>.signed`, a line for each nonce with the
//! network before it, written before the signature is given to anybody. Whoever makes the account in a network notes that there ([`Holder::opened`]): before that nothing was signed. Where neither is in
//! the file, or the account has gone past it, the secret was somewhere else too, and the account changes its key before anything else.

use std::fs::{File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dsig_field::keccak::digest50_framed;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_solana_wire::ledger_run::next_first;
use panzk_zkvm::solana_squared::shielded_amm::{NoteRecord, note_asset, shield_salt};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::{CHOICES, Keys, Moves, Root, home_of, narrow, tx_of, wide};
use panzk_zkvm::solana_squared::{NATIVE, VkAccount};

use crate::book::PLAIN;
use crate::cli::fresh_secret;
use crate::config::load_secret_32;
use crate::wire::{MempoolAction, PaidNote, ShieldedRecordWire};

/// Keep the retry message recognized by existing wallets when a proposed change cannot be used.
pub const TAKEN: &str = "another has the place of this key or of the change to it: sign the change to your next choice";

/// In place of a nonce: the account was made in that network by whoever has the file.
const OPENED: &str = "opened";

/// The nonces that were signed for, in the ledger of one network.
#[derive(Clone)]
enum Signed {
    /// Of a secret that nobody else has.
    Here(Arc<Mutex<Vec<u64>>>),
    File(PathBuf),
}

impl Signed {
    /// Let `f` choose the next, by those there are, and keep them. It gets none where nobody knows whether something was signed.
    fn next<T>(&self, inst: &Root, f: impl FnOnce(Option<&[u64]>) -> Result<(Vec<u64>, T), String>) -> Result<T, String> {
        self.keep(inst, |had| f(had).map(|(more, t)| (more.iter().map(u64::to_string).collect(), t)))
    }

    /// Add the words that `f` makes of the nonces there are.
    fn keep<T>(&self, inst: &Root, f: impl FnOnce(Option<&[u64]>) -> Result<(Vec<String>, T), String>) -> Result<T, String> {
        match self {
            Signed::Here(l) => {
                let mut l = l.lock().unwrap_or_else(|e| e.into_inner());
                let (more, t) = f(Some(&l))?;
                l.extend(more.iter().filter_map(|n| n.parse::<u64>().ok()));
                Ok(t)
            }
            Signed::File(path) => {
                let why = |e: std::io::Error| format!("{}: {e}", path.display());
                let new = !path.exists();
                let mut file = OpenOptions::new().read(true).append(true).create(true).open(path).map_err(why)?;
                // Another process may sign with the same secret. The lock goes with the file.
                file.lock().map_err(why)?;
                let (mut text, name) = (String::new(), hex::encode(&wide(inst)[..32]));
                file.read_to_string(&mut text).map_err(why)?;
                let mut had: Option<Vec<u64>> = None;
                for line in text.lines() {
                    let (of, n) = line.split_once(' ').ok_or_else(|| format!("{}: not a line of it: {line}", path.display()))?;
                    if of == name {
                        let had = had.get_or_insert_default();
                        if n != OPENED {
                            had.push(n.parse().map_err(|_| format!("{}: not a nonce: {n}", path.display()))?);
                        }
                    }
                }
                let (more, t) = f(had.as_deref())?;
                file.write_all(more.iter().map(|n| format!("{name} {n}\n")).collect::<String>().as_bytes()).map_err(why)?;
                file.sync_all().map_err(why)?;
                if new && let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
                    File::open(dir).and_then(|d| d.sync_all()).map_err(why)?;
                }
                Ok(t)
            }
        }
    }
}

/// What the keys of `secret` in the ledger `inst` are made of. In each ledger they are others.
pub fn seed_of(secret: &[u8; 32], inst: &Root) -> [u8; 32] {
    digest50_framed(b"solana-squared.holder/v1", &[secret, &wide(inst)])[..32].try_into().expect("32 bytes")
}

#[derive(Clone)]
pub struct Holder {
    seed: [u8; 32],
    inst: Root,
    signed: Signed,
    /// The key the account was made under.
    pub first: Root,
    pub account: Root,
}

/// What a holder signs with, one message: the account's key, or the next, to which it goes over first.
pub struct Turn {
    keys: Keys,
    pub nonce: u64,
    /// The account's own number when what this signs comes to it, after the change of key if one is due. It is less than [`Self::nonce`] where a signature before this one was lost.
    count: u64,
    /// What the account's balances are hidden by, as it is.
    before: Option<Root>,
    account: Root,
    change: Option<String>,
}

impl Holder {
    /// Of a secret that signs in the ledger `inst`, and that nobody else has.
    pub fn new(secret: [u8; 32], inst: &Root) -> Self {
        Self::with(secret, inst, Signed::Here(Arc::default()))
    }

    /// Of the secret in a file.
    pub fn load(path: &Path, inst: &Root) -> Result<Self, String> {
        let mut signed = path.as_os_str().to_owned();
        signed.push(".signed");
        Ok(Self::with(load_secret_32(path)?, inst, Signed::File(signed.into())))
    }

    fn with(secret: [u8; 32], inst: &Root, signed: Signed) -> Self {
        let seed = seed_of(&secret, inst);
        let first = Keys::new(seed).vk();
        Holder { seed, inst: *inst, signed, first, account: home_of(&first, None, &PLAIN, 0) }
    }

    /// Note that this holder has made the account, which was not there: so nothing was signed for it.
    pub fn opened(&self) -> Result<(), String> {
        self.signed.keep(&self.inst, |had| Ok((if had.is_none() { vec![OPENED.into()] } else { vec![] }, ())))
    }

    /// The keys that the account has as the ledger says it is.
    pub fn keys(&self, v: &VkAccount) -> Result<Keys, String> {
        narrow(&v.vk).and_then(|vk| Keys::held(self.seed, &vk, v.nonce)).ok_or_else(|| "the account is not under a key of this secret".into())
    }

    /// Whether the account as it is goes over to its next key before it signs anything: when most of this one's are used, and when somebody else may have signed with it.
    pub fn due(&self, v: &VkAccount) -> Result<bool, String> {
        self.signed.next(&self.inst, |had| {
            Ok((
                vec![],
                crate::honest_cores::holder_plan(v.nonce, had, 0, 0)
                    .ok_or("the account has no one-time key left that signs this")?
                    .change
                    .is_some(),
            ))
        })
    }

    /// What signs one message next for the account as it is, where a key is due the `choice`th there is. Its nonces are used by this, signed or not.
    pub fn turn(&self, v: &VkAccount, choice: u32) -> Result<Turn, String> {
        let (now, account, before) = (self.keys(v)?, self.account, narrow(&v.commitment));
        let draw = u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes"));
        self.signed.next(&self.inst, |had| {
            let p = crate::honest_cores::holder_plan(v.nonce, had, choice, draw)
                .ok_or("the account has no one-time key left that signs this")?;
            let Some(at) = p.change else {
                return Ok((vec![p.leg], Turn { keys: now, nonce: p.leg, count: v.nonce, before, account, change: None }));
            };
            let (keys, count) = now.next(v.nonce, choice).zip(next_first(at)).ok_or("an account that has counted to its end")?;
            let by = now.changes(&account, &keys.vk(), at, &self.inst).ok_or("the account has only the one-time key left by which its lamports leave a frozen vault")?;
            Ok((vec![at, p.leg], Turn { keys, nonce: p.leg, count, before, account, change: Some(hex::encode(by.to_bytes())) }))
        })
    }

    /// The two last things that this holder signs: the leg that `leg` makes for a nonce and the account's key, and the change of that key to `next`, which is none of its own. Each time it is asked it
    /// takes two nonces that nothing was signed for.
    pub fn gives_up(&self, v: &VkAccount, next: &Root, leg: impl FnOnce(u64, Root) -> Claim) -> Result<(String, String), String> {
        let keys = self.keys(v)?;
        let n = self.signed.next(&self.inst, |had| {
            let had = had.ok_or("nobody noted here that this account was made with this secret, so it may have signed somewhere else")?;
            let n = had.iter().max().map_or(0, |m| m + 1).max(v.nonce);
            Ok((vec![n, n + 1], n))
        })?;
        let leg = leg(n, keys.vk()).digest(&self.inst).ok_or("a leg")?;
        let none = "the account has no one-time key left that signs this";
        let (leg, change) = (keys.sign(n, &leg).ok_or(none)?, keys.changes(&self.account, next, n + 1, &self.inst).ok_or(none)?);
        Ok((hex::encode(leg.to_bytes()), hex::encode(change.to_bytes())))
    }

    /// Send what `send` makes of a turn, trying another key if the ledger refuses the proposed change.
    pub fn send<T>(&self, mut send: impl FnMut(u32) -> Result<T, String>) -> Result<T, String> {
        let mut last = Err(TAKEN.to_string());
        for choice in 0..CHOICES {
            last = send(choice);
            if !matches!(&last, Err(e) if e.contains(TAKEN)) {
                break;
            }
        }
        last
    }
}

impl Turn {
    pub fn vk(&self) -> Root {
        self.keys.vk()
    }

    /// The signature of the leg with this digest, for [`Self::nonce`]. A turn signs one.
    pub fn sign(&self, leg: &Root) -> Result<String, String> {
        Ok(hex::encode(self.keys.sign(self.nonce, leg).ok_or("a nonce of another key")?.to_bytes()))
    }

    /// The same for a leg whose digest names `last`, the last slot it is good in, and not the slot of one batch: whichever batch up to that slot takes the action, this one-time key was enough.
    pub fn sign_until(&self, leg: &Root, last: u64) -> Result<String, String> {
        Ok(hex::encode(self.keys.sign(self.nonce, leg).ok_or("a nonce of another key")?.to_bytes_until(last)))
    }

    /// The next key, and the signature of the change to it, if one is due.
    pub fn change(&self) -> Option<(Root, &str)> {
        self.change.as_deref().map(|auth| (self.keys.vk(), auth))
    }

    /// The payment of `note` and of `fee` out of the account into the shielded account `pool`, good in every batch up to the slot `slot`. The salt of its transaction has the account's number in it, and
    /// not the signature's: the ledger makes it from the account that it has.
    pub fn shields(self, inst: &Root, pool: Root, (note, record): (&DrgPool5Note, &NoteRecord), fee: u64, slot: u64) -> Result<MempoolAction, String> {
        if note.asset_id != note_asset(NATIVE) {
            return Err("a note of another asset than lamports".into());
        }
        let gone = note.amount.checked_add(fee).and_then(|n| i64::try_from(n).ok()).ok_or("an amount")?;
        let leg = Claim::Leg {
            tx: tx_of(&shield_salt(&[*note], self.count), &[], [self.account, pool].into_iter()),
            key: self.account,
            commitment: PLAIN,
            moves: Moves::lamports(-gone),
            before: self.before.ok_or("a commitment")?,
            vk: self.vk(),
            nonce: self.nonce,
            slot,
        };
        let auth_hex = self.sign_until(&leg.digest(inst).ok_or("a payment into a note")?, slot)?;
        let action = MempoolAction::Shield {
            from: self.account,
            from_new_commitment: PLAIN,
            notes: vec![PaidNote { asset: NATIVE, amount: note.amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
            records: vec![ShieldedRecordWire {
                commitment_hex: hex::encode(record.cm),
                leaf_index: 0,
                ciphertext_hex: hex::encode(&record.kem[..]),
                body_hex: hex::encode(record.body),
                sealed_hex: None,
            }],
            fee,
            auth_hex,
            signer_pubkey_hex: None,
        };
        Ok(self.then(action))
    }

    /// `action`, which this turn signed, and before it the change of key if one is due.
    pub fn then(self, action: MempoolAction) -> MempoolAction {
        match self.change {
            Some(auth_hex) => MempoolAction::ChangeKey { account: self.account, next: self.keys.vk(), auth_hex, then: Some(Box::new(action)) },
            None => action,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::Account;
    use panzk_zkvm::solana_squared::step::{Auth, Batch, Ledger, Signature, StepLeg, Transaction};

    /// What a turn signs, put into a batch: the ledger after it.
    fn taken(h: &Holder, ledger: &Ledger, choice: u32, salt: u64) -> Result<(Ledger, Turn), String> {
        let (turn, mut b) = (h.turn(ledger.get(&h.account).unwrap().as_vk().unwrap(), choice)?, Batch::new(h.inst, ledger));
        if let Some(c) = &turn.change {
            let by = Signature::from_bytes(&hex::decode(c).unwrap()).unwrap();
            if !b.may_change(&h.account, &turn.vk(), by.nonce) {
                return Err(TAKEN.into());
            }
            b.change_key(h.account, turn.vk(), by).unwrap();
        }
        let tx = tx_of(&[salt; 4], &[], std::iter::once(h.account));
        let auth = turn.sign(&b.leg_digest_for(&tx, &h.account, &PLAIN, &Moves::lamports(0), turn.nonce).unwrap())?;
        let leg = StepLeg { key: h.account, commitment: PLAIN, moves: Moves::lamports(0), auth: Auth::Signed(Signature::from_bytes(&hex::decode(auth).unwrap()).unwrap()) };
        b.transaction(&Transaction { salt: [salt; 4], legs: vec![leg], ..Transaction::default() }).map_err(|e| format!("{e:?}"))?;
        b.proving_tape().run().unwrap();
        assert!(b.claims().is_empty());
        Ok((b.ledger().clone(), turn))
    }

    fn at(h: &Holder, nonce: u64, registered: &[Root]) -> Ledger {
        let v = VkAccount { vk: wide(&h.first), floor: None, commitment: wide(&PLAIN), port: vec![(NATIVE, 0)], nonce };
        Ledger::genesis(vec![(h.account, Account::Vk(v))], registered).unwrap()
    }

    fn nonce(l: &Ledger, h: &Holder) -> u64 {
        l.get(&h.account).unwrap().as_vk().unwrap().nonce
    }

    /// A holder whose nonce is at three quarters of its key's sends the change with what it signs, even if the registry holds a key with the same first word.
    #[test]
    fn a_holder_changes_keys_by_itself() {
        let inst = [7; 4];
        let h = Holder::new([9; 32], &inst);
        *match &h.signed { Signed::Here(l) => l, _ => unreachable!() }.lock().unwrap() = vec![766];
        assert_eq!(taken(&h, &at(&h, 767, &[]), 0, 1).unwrap().1.change, None);
        // A shared first word no longer forces a second choice.
        let first = h.keys(at(&h, 768, &[]).get(&h.account).unwrap().as_vk().unwrap()).unwrap().next(768, 0).unwrap().vk();
        let neighbour = [first[0], first[1], first[2], first[3] ^ 1];
        let ledger = at(&h, 768, &[neighbour]);
        let mut tried = vec![];
        let (after, turn) = h
            .send(|choice| {
                tried.push(choice);
                taken(&h, &ledger, choice, 2)
            })
            .unwrap();
        assert_eq!(tried, vec![0]);
        assert_eq!(turn.vk(), first);
        assert!(after.is_registered(&first) && after.is_registered(&neighbour));
        // The retry protocol still handles an explicit refusal.
        assert_eq!(h.send(|choice| if choice == 0 { Err(TAKEN.into()) } else { Ok(choice) }).unwrap(), 1);
        assert!((1_024..1_024 + 257).contains(&turn.nonce) && nonce(&after, &h) == turn.nonce + 1);
        // Whoever has the file and the record has the keys, whichever choice it was.
        assert_eq!(h.keys(after.get(&h.account).unwrap().as_vk().unwrap()).unwrap().vk(), turn.vk());
        assert!(matches!(turn.then(MempoolAction::Name { tx_hex: String::new() }), MempoolAction::ChangeKey { then: Some(a), .. } if matches!(*a, MempoolAction::Name { .. })));
        assert_ne!(Holder::new([9; 32], &[8; 4]).first, h.first, "other keys in each network");
    }

    /// **A payment that misses its batch is signed with the next one-time key, as often as it takes, and the account goes on.** The file knows it after a restart. Without the file the account has another
    /// key first, also when no payment of it ever reached the ledger: the one that was lost was signed with the first key.
    #[test]
    fn what_was_signed_is_not_signed_again() {
        let (dir, inst) = (tempfile::tempdir().unwrap(), [7; 4]);
        let path = dir.path().join("user.key");
        crate::config::write_secret_0600(&path, &[9; 32]).unwrap();
        let h = Holder::load(&path, &inst).unwrap();
        let ledger = at(&h, 0, &[]);
        h.opened().unwrap();
        let lost: Vec<u64> = (0..5).map(|_| h.turn(ledger.get(&h.account).unwrap().as_vk().unwrap(), 0).unwrap().nonce).collect();
        assert_eq!(lost, [0, 1, 2, 3, 4]);
        let again = Holder::load(&path, &inst).unwrap();
        let (ledger, turn) = taken(&again, &ledger, 0, 3).unwrap();
        assert_eq!((turn.nonce, nonce(&ledger, &h), turn.change.is_none()), (5, 6, true));
        std::fs::remove_file(dir.path().join("user.key.signed")).unwrap();
        let (after, turn) = taken(&again, &ledger, 0, 4).unwrap();
        assert!(turn.change.is_some() && nonce(&after, &h) > 1_024);
        // Another device, with the secret and no list, before the ledger has had anything; and what that one noted says nothing of another network.
        let elsewhere = dir.path().join("copy.key");
        crate::config::write_secret_0600(&elsewhere, &[9; 32]).unwrap();
        let copy = Holder::load(&elsewhere, &inst).unwrap();
        let (after, turn) = taken(&copy, &at(&copy, 0, &[]), 0, 5).unwrap();
        assert!(turn.change.is_some() && nonce(&after, &copy) > 1_024);
        let other = Holder::load(&elsewhere, &[8; 4]).unwrap();
        assert!(other.turn(at(&other, 0, &[]).get(&other.account).unwrap().as_vk().unwrap(), 0).unwrap().change.is_some());
    }
}
