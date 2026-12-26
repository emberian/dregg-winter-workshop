// SPDX-License-Identifier: AGPL-3.0-or-later
//! A committee whose word a proof carries to the vault: a key of several of the ledger's own one-time keys (Lean `quorumKey`).
//!
//! The vault of a custody network holds 32 bytes for its committee, and the program that a batch is proved by reads the committee's word itself: so many of its places signed the
//! settlement ([`settlement_word`](panzk_zkvm::solana_squared::step::approval::settlement_word)), each with its one-time key of one number. Here are the places ([`Quorum`]), the number
//! that a settlement is signed with ([`nonce_of`]), and a member's secret with what it signed ([`SeatKeys`]).
//!
//! **The number is the batch's.** All that sign one settlement sign with the same number, so no member can choose its own next one, as the holder of an account does
//! ([`crate::holder`]). A generation of keys is one epoch of the vault. Its first three quarters are dealt to the epoch's batches in equal shares, one number for each attempt at a batch:
//! whoever proposes a settlement names the attempt, and can use up nothing of another batch's.
//!
//! **A one-time key signs one message.** `<file>.signed` has a line for each number with the instance before it and the message after it, durable before the signature is given to anybody. A
//! second message for a number is refused by the compiled `hc_holder_record_decide`, and the same one is signed again. The file is made with the secret. A member whose record is gone does
//! not know what it signed, and signs nothing until its next generation.

use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

use dsig_solana_wire::claim_run::{bytes, dg};
use panzk_zkvm::solana_squared::step::closed::key_of_several;
use panzk_zkvm::solana_squared::step::{CHANGE_FROM, Keys, Root, Signature};

use crate::config::{load_secret_32, write_private, write_secret_0600};
use crate::holder::seed_of;
use crate::honest_cores::{HonestDecision, holder_record_decide};
use crate::terms::Shares;

/// One-time keys of a generation (`ledger_run::GENERATION`).
const GENERATION: u64 = dsig_solana_wire::ledger_run::GENERATION;
/// The most batches that an epoch of a custody network has: each has a number at least once before a generation's last quarter.
pub const MOST_BATCHES: u64 = CHANGE_FROM;
/// The most places that a committee has. The program checks a signature for each that signs.
pub const MOST_PLACES: u64 = 64;

/// In place of a number and a message: the record is of all that the secret signed.
const WHOLE: &str = "whole";

/// How many attempts each batch of an epoch of `batches` has.
pub fn attempts(batches: u64) -> u64 {
    CHANGE_FROM / batches.max(1)
}

/// The number of the one-time keys that sign the settlement of batch `seq` at the attempt `attempt`: `None` for more attempts than it has. The generation is the epoch.
pub fn nonce_of(shares: &Shares, seq: u64, attempt: u64) -> Option<u64> {
    let epoch = shares.epoch_of(seq);
    let of = shares.numbers(epoch);
    let each = attempts(of.end - of.start);
    (attempt < each).then_some(())?;
    epoch.checked_mul(GENERATION)?.checked_add((seq - of.start) * each + attempt)
}

/// The members' keys of one generation, how many places each has, and how many places have to sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quorum {
    pub threshold: u64,
    /// Each member's key and places, in the order of the roster.
    pub members: Vec<(Root, u64)>,
}

impl Quorum {
    /// Members that count alike, of whom `quorum` sign.
    pub fn each(keys: Vec<Root>, quorum: u64) -> Result<Self, String> {
        Self::checked(Quorum { threshold: quorum, members: keys.into_iter().map(|k| (k, 1)).collect() })
    }

    /// Members that count by their stakes, of which more than two thirds sign.
    pub fn by_stake(keys: Vec<Root>, stakes: &[u64]) -> Result<Self, String> {
        if keys.len() != stakes.len() {
            return Err("as many stakes as members".into());
        }
        let one = stakes.iter().copied().fold(0, gcd).max(1);
        let all: u128 = stakes.iter().map(|s| u128::from(s / one)).sum();
        if all > u128::from(MOST_PLACES) {
            return Err(format!("stakes that are to each other as {all} places divided: a committee whose word is proved has at most {MOST_PLACES}"));
        }
        Self::checked(Quorum { threshold: 2 * all as u64 / 3 + 1, members: keys.into_iter().zip(stakes.iter().map(|s| s / one)).collect() })
    }

    fn checked(self) -> Result<Self, String> {
        let mut keys: Vec<_> = self.members.iter().map(|m| m.0).collect();
        keys.sort_unstable();
        let places = self.members.iter().map(|m| m.1).sum::<u64>();
        if keys.windows(2).any(|k| k[0] == k[1]) || self.members.iter().any(|m| m.1 == 0) || places > MOST_PLACES || !(1..=places).contains(&self.threshold) {
            return Err("a key twice, a member without a place, or a threshold that no such committee reaches".into());
        }
        Ok(self)
    }

    fn places(&self) -> impl Iterator<Item = (usize, Root)> + '_ {
        self.members.iter().enumerate().flat_map(|(i, (k, n))| (0..*n).map(move |_| (i, *k)))
    }

    /// The committee's 32 bytes in the vault (Lean `quorumKey`).
    pub fn root(&self) -> [u8; 32] {
        let k = key_of_several(self.threshold, &self.places().map(|p| p.1).collect::<Vec<_>>()).expect("a threshold that the places reach");
        *bytes(&k)
    }

    /// What the program reads of the members' signatures `by`, each good for the word: as many places as have to sign and no more, since each costs the proof a signature. `None`: too few.
    pub fn approval(&self, by: &BTreeMap<u32, Signature>, nonce: u64) -> Option<panzk_zkvm::solana_squared::step::approval::Approval> {
        let mut left = self.threshold;
        let members = self
            .places()
            .map(|(i, k)| {
                let s = by.get(&(i as u32)).filter(|_| left > 0).cloned();
                left -= u64::from(s.is_some());
                (k, s)
            })
            .collect();
        (left == 0).then_some(panzk_zkvm::solana_squared::step::approval::Approval { threshold: self.threshold, members, nonce })
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn record_of(path: &Path) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(".signed");
    p.into()
}

fn hex_of(r: &Root) -> String {
    hex::encode(bytes(r))
}

/// A member's one-time keys in the ledger `inst`, and what they signed.
pub struct SeatKeys {
    seed: [u8; 32],
    inst: Root,
    path: PathBuf,
    /// The record, held by this process alone.
    file: File,
    said: Vec<(Root, u64, Root)>,
    /// A write failed. What the disk has is known when it is opened again.
    unsure: bool,
    keys: BTreeMap<u64, Keys>,
}

impl SeatKeys {
    /// Write the secret of a new member to `path`, and beside it the record of what it signed, which is nothing.
    pub fn create(path: &Path, secret: &[u8; 32], inst: &Root) -> Result<Self, String> {
        if path.exists() || record_of(path).exists() {
            return Err(format!("{}: a secret that is there is not written over", path.display()));
        }
        write_private(&record_of(path), format!("{WHOLE}\n").as_bytes())?;
        write_secret_0600(path, secret)?;
        Self::open(path, inst)
    }

    /// The member's whose secret is in `path`.
    pub fn open(path: &Path, inst: &Root) -> Result<Self, String> {
        let (seed, path) = (seed_of(&load_secret_32(path)?, inst), record_of(path));
        let why = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut file = OpenOptions::new().read(true).write(true).open(&path).map_err(|e| {
            format!("{}: {e}: without the record of what this member's one-time keys signed it signs no settlement. The record is made with the key, and goes with it", path.display())
        })?;
        file.try_lock().map_err(|e| format!("{}: another process signs with this secret: {e}", path.display()))?;
        let mut text = String::new();
        file.read_to_string(&mut text).map_err(why)?;
        // What a stop left of the last line was never durable, and its signature was given to nobody.
        let whole = text.rfind('\n').map_or(0, |n| n + 1);
        file.set_len(whole as u64).and_then(|()| file.seek(SeekFrom::End(0))).and_then(|_| file.sync_all()).map_err(why)?;
        let mut lines = text[..whole].lines();
        if lines.next() != Some(WHOLE) {
            return Err(format!("{}: not a record of all that a secret signed", path.display()));
        }
        let read = |line: &str| -> Option<(Root, u64, Root)> {
            let mut l = line.split(' ');
            let root = |s: &str| Some(dg(&<[u8; 32]>::try_from(hex::decode(s).ok()?).ok()?));
            let all = (root(l.next()?)?, l.next()?.parse().ok()?, root(l.next()?)?);
            l.next().is_none().then_some(all)
        };
        let said = lines.map(|l| read(l).ok_or_else(|| format!("{}: not a line of it: {l}", path.display()))).collect::<Result<_, _>>()?;
        Ok(SeatKeys { seed, inst: *inst, path, file, said, unsure: false, keys: BTreeMap::new() })
    }

    fn of(&mut self, generation: u64) -> &Keys {
        self.keys.entry(generation).or_insert_with(|| Keys::of_generation(self.seed, generation, 0))
    }

    /// The member's key in the epoch `generation` of the vault.
    pub fn vk(&mut self, generation: u64) -> Root {
        self.of(generation).vk()
    }

    /// Forget the trees of the epochs before `generation`.
    pub fn forget(&mut self, generation: u64) {
        self.keys = self.keys.split_off(&generation);
    }

    /// Sign `word` with the one-time key number `nonce`: once it is durable that this one signed it, and never another word.
    pub fn sign(&mut self, nonce: u64, word: &Root) -> Result<Signature, String> {
        if self.unsure {
            return Err(format!("{}: a write failed, and what is there is known when it is opened again", self.path.display()));
        }
        // A number that signs nothing is not noted.
        if nonce % GENERATION >= CHANGE_FROM {
            return Err(format!("number {nonce} signs no settlement"));
        }
        match holder_record_decide(&self.inst, nonce, word, &self.said) {
            HonestDecision::Refuse => return Err(format!("the one-time key number {nonce} has signed another settlement")),
            HonestDecision::Replay => {}
            HonestDecision::WriteThenSign => {
                self.unsure = true;
                let line = format!("{} {nonce} {}\n", hex_of(&self.inst), hex_of(word));
                self.file.write_all(line.as_bytes()).and_then(|()| self.file.sync_all()).map_err(|e| format!("{}: {e}", self.path.display()))?;
                self.said.push((self.inst, nonce, *word));
                self.unsure = false;
            }
        }
        self.of(nonce / GENERATION).sign(nonce, word).ok_or_else(|| "a number of another generation".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::sig_ok;

    const INST: Root = [7; 4];

    fn seat(dir: &Path, i: u8) -> SeatKeys {
        SeatKeys::create(&dir.join(format!("committee-{i}.step.key")), &[i; 32], &INST).unwrap()
    }

    /// No two attempts of any two batches have a number in common, none is in a generation's last quarter, and the generation is the epoch.
    #[test]
    fn a_number_is_of_one_batch() {
        for (first, each) in [(256, 256), (5, 768), (1, 1), (700, 100)] {
            let shares = Shares { first, each };
            let mut had = std::collections::BTreeSet::new();
            for seq in 0..first + 2 * each {
                assert!(nonce_of(&shares, seq, 0).is_some());
                for n in (0..).map_while(|a| nonce_of(&shares, seq, a)) {
                    assert!(had.insert(n) && n / GENERATION == shares.epoch_of(seq) && n % GENERATION < CHANGE_FROM);
                }
            }
        }
        assert_eq!(nonce_of(&Shares { first: 256, each: 256 }, 257, 2), Some(GENERATION + 5));
        assert_eq!(nonce_of(&Shares { first: MOST_BATCHES + 1, each: 1 }, 0, 0), None);
    }

    /// A one-time key signs one word, also after a restart in the middle of a line, and the same one again.
    #[test]
    fn a_number_signs_one_word_across_restarts() {
        let dir = tempfile::tempdir().unwrap();
        let (path, a, b) = (dir.path().join("committee-1.step.key"), [1; 4], [2; 4]);
        let mut k = seat(dir.path(), 1);
        let (vk, s) = (k.vk(0), k.sign(3, &a).unwrap());
        assert!(sig_ok(&vk, 3, &a, &s));
        assert!(k.sign(3, &b).unwrap_err().contains("another settlement"));
        assert!(SeatKeys::open(&path, &INST).err().unwrap().contains("another process"));
        drop(k);
        // The machine stopped in the line of number 4.
        let record = record_of(&path);
        let was = std::fs::read(&record).unwrap();
        std::fs::write(&record, [&was[..], format!("{} 4 aa", hex_of(&INST)).as_bytes()].concat()).unwrap();
        let mut k = SeatKeys::open(&path, &INST).unwrap();
        assert_eq!(std::fs::read(&record).unwrap(), was);
        assert_eq!(k.sign(3, &a).unwrap(), s);
        assert!(k.sign(3, &b).is_err());
        k.sign(4, &b).unwrap();
        assert!(k.sign(CHANGE_FROM, &a).is_err());
        drop(k);
        assert!(SeatKeys::open(&path, &INST).unwrap().sign(4, &a).is_err());
        // A secret without its record signs nothing, and neither is written over.
        std::fs::remove_file(&record).unwrap();
        assert!(SeatKeys::open(&path, &INST).err().unwrap().contains("goes with it"));
        assert!(SeatKeys::create(&path, &[1; 32], &INST).is_err());
    }

    /// The root is the key of several of the places, and what is gathered is an approval that says so: of enough members, of the word they signed, and in the next generation of other keys.
    #[test]
    fn a_quorum_approves() {
        let dir = tempfile::tempdir().unwrap();
        let mut seats: Vec<_> = (0..4).map(|i| seat(dir.path(), i)).collect();
        let mut keys = |g| seats.iter_mut().map(|s| s.vk(g)).collect::<Vec<_>>();
        let (now, next) = (Quorum::each(keys(0), 3).unwrap(), Quorum::each(keys(1), 3).unwrap());
        assert_ne!(now.root(), next.root());
        assert_eq!(now.root(), *bytes(&key_of_several(3, &keys(0)).unwrap()));
        let word = [9; 4];
        let mut by = BTreeMap::new();
        for i in [3u32, 0] {
            by.insert(i, seats[i as usize].sign(5, &word).unwrap());
        }
        assert!(now.approval(&by, 5).is_none());
        by.insert(1, seats[1].sign(5, &word).unwrap());
        let a = now.approval(&by, 5).unwrap();
        a.check(&now.root(), &word).unwrap();
        assert!(a.check(&next.root(), &word).is_err() && a.check(&now.root(), &[8; 4]).is_err());
        // One more signature than has to be there is left out.
        by.insert(2, seats[2].sign(5, &word).unwrap());
        assert_eq!(now.approval(&by, 5).unwrap().members.iter().filter(|m| m.1.is_some()).count(), 3);
    }

    /// Stakes are places by their common measure, and more than two thirds of them sign.
    #[test]
    fn stakes_are_places() {
        let keys: Vec<Root> = (1..=5).map(|i| [i; 4]).collect();
        let q = Quorum::by_stake(keys.clone(), &[40, 25, 20, 10, 5]).unwrap();
        assert_eq!((q.threshold, q.members.iter().map(|m| m.1).collect::<Vec<_>>()), (14, vec![8, 5, 4, 2, 1]));
        assert_eq!(Quorum::by_stake(keys[..3].to_vec(), &[1, 1, 1]).unwrap().threshold, 3);
        assert!(Quorum::by_stake(keys.clone(), &[101, 25, 20, 10, 5]).is_err());
        assert!(Quorum::by_stake(keys.clone(), &[40, 25, 20, 10, 0]).is_err());
        assert!(Quorum::each(vec![keys[0]; 2], 1).is_err() && Quorum::each(keys.clone(), 6).is_err() && Quorum::each(keys, 0).is_err());
    }
}
