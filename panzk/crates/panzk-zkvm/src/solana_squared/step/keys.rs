// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one-time keys of an account of a step ledger. The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) signs by this file too.
//!
//! A one-time key is the digest of the ends of [`SIG_CHAINS`] hash chains of three steps. A signature shows one value of each chain: the
//! one as many steps from the chain's start as a base-four digit of the message, which is the digest signed hashed with a salt the signer
//! looks for until the digits add up to [`SIG_SUM`] (Lean `SigOk`).
//!
//! **One message a key.** Anybody can walk a value on towards its chain's end and nobody back. The digits of every signed message add up
//! to one number, so another message has a smaller digit on some chain, and only the key's holder has the value there (Lean `sig_once`).
//! The key of a nonce that signs a second message shows those values, and with a few more others sign in its name. So whoever signs keeps to one rule (Lean `Signs`,
//! `one_message_a_key`): **what is signed in an instance is for a later nonce than all that was signed there, or is the same message again**, and each instance has keys of its own.
//! A signature says which nonce it is for ([`Signature::nonce`]), and the ledger takes any from the one the account has come to: those left out are void. So a payment that missed
//! its batch is signed again with the next one-time key, under the same salt, and is done once whichever of the two arrives.
//!
//! **An account never runs out of them.** A key has [`GENERATION`] one-time keys and is of one generation: that of the nonces it signs for, which its one-time keys have in what
//! they are the digests of (Lean `one_nonce`). A change of key ([`super::Batch::upgrade`]) goes on to the first nonce of the next. One secret makes the keys of every
//! generation ([`Keys::of_generation`], [`Keys::held`]), and whoever signs changes keys when [`due`] says so, long before the ledger takes nothing else of the account. The last
//! two one-time keys of a generation are for no leg: [`Keys::sign_change`] has one, and the last signs where the account's lamports go when its ledger ends ([`Keys::sign_last`]).

use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_solana_wire::ledger_run::{CHANGE_KEYS, GENERATION, LAST_KEY, LEG_KEYS, SIG_CHAINS, SIG_SUM, change_of, digit_sum, chain_from, next_first, open_chain, place_of, salted, start_of, walk};

use super::{KEY_DEPTH, Root, h};

/// The place from which on a holder changes keys: with a quarter of the generation left, so that one who is away for a while, or whose change waits, still pays.
pub const CHANGE_FROM: u64 = GENERATION / 4 * 3;

/// Whether the holder of an account with this nonce should change its key with the next thing it does.
pub fn due(nonce: u64) -> bool {
    place_of(nonce) >= CHANGE_FROM
}

/// How many keys of one generation a holder has to choose from. A key has a place in the registry and its change one among what is done, by 32 bits of a digest each: where
/// another has it, the next will do.
pub const CHOICES: u32 = 16;

/// The first place of a generation that a holder signs no leg with: the last [`CHOICES`] before the way out are for its change of key.
pub const CHANGE_PLACES: u64 = LEG_KEYS + 1 - CHOICES as u64;
/// How far into a new key a holder begins, at most.
pub const JUMP: u64 = 256;

/// The nonces that a holder signs for next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// A change of key goes before the leg, for this nonce.
    pub change: Option<u64>,
    pub leg: u64,
}

/// What a holder signs next, whose account is at the nonce `now` (Lean `planned`): so that no one-time key signs two messages (`Signs`, `planned_leg_is_new`). `signed` are the nonces that were signed for, by a holder who has the list since the
/// account was made; without a list (`None`) it does not know, also where the ledger has seen nothing yet. `None` comes back where the generation has none left for this.
///
/// * A leg has a nonce of its own, though it be the same payment again: nobody took the last one, and the ledger takes this.
/// * A change of key is one message for each `choice` of the next key, for a nonce that signs nothing else. So it may be signed again and again, by whoever has the secret.
/// * Whoever has no list, or finds that the account has gone past it, is not alone with the secret: it was on another device, say, which may have signed what nobody took. Then the key changes, and nothing
///   that was signed before counts. Two who do that at once begin at places of the new key that they draw (`draw`).
pub fn plan(now: u64, signed: Option<&[u64]>, choice: u32, draw: u64) -> Option<Plan> {
    let (of, whole) = (now / GENERATION, signed.is_some());
    let signed = signed.unwrap_or_default();
    let after = |g: u64| signed.iter().copied().filter(|n| n / GENERATION == g && place_of(*n) < CHANGE_PLACES).max().map(|n| n + 1);
    let next = after(of).map_or(now, |n| n.max(now));
    let known = whole && now <= signed.iter().max().map_or(0, |n| n + 1);
    let changing = signed.iter().any(|n| *n >= now && n / GENERATION == of && place_of(*n) >= CHANGE_PLACES);
    if known && !changing && !due(next) {
        return Some(Plan { change: None, leg: next });
    }
    let change = of * GENERATION + LEG_KEYS.checked_sub(choice as u64)?;
    let first = next_first(now)?;
    let leg = after(first / GENERATION).unwrap_or(first + draw % JUMP);
    (choice < CHOICES && now <= change && leg / GENERATION == first / GENERATION && place_of(leg) < CHANGE_PLACES).then_some(Plan { change: Some(change), leg })
}

/// The same for an account whose secret is shared, as a payment link's is: whoever takes from it does not know who else tries. Who has signed for it goes on after that, and who has not begins at a place
/// that it draws, past those of whoever made it.
pub fn plan_shared(now: u64, signed: &[u64], draw: u64) -> u64 {
    signed.iter().copied().filter(|n| *n >= now).max().map_or(now + 64 + draw % (3 * JUMP), |n| n + 1)
}

/// The seed of the keys that `secret`, which opens accounts in many networks, has for `label` in the network of `vault`: in each others, since a one-time key that signed in two networks signed two
/// messages. The web wallet has its account's and its payment links' from here, and `solana-squared escape` the account's.
/// `TurboSHAKE256(tag ‖ |label| ‖ label ‖ |vault| ‖ vault ‖ secret)`, the lengths in two bytes.
pub fn seed_in(label: &str, vault: &[u8; 32], secret: &[u8; 32]) -> [u8; 32] {
    let (label, mut x, mut out) = (format!("{label}/vault"), TurboShake256::new(0x1f), [0; 32]);
    x.absorb(b"solana2-wallet/webauthn-prf/v1");
    for part in [label.as_bytes(), &vault[..]] {
        x.absorb(&u16::try_from(part.len()).expect("a label or an address").to_le_bytes());
        x.absorb(part);
    }
    x.absorb(secret);
    x.squeeze(&mut out);
    out
}

/// The one-time keys of an account in one generation.
#[derive(Clone)]
pub struct Keys {
    seed: [u8; 32],
    generation: u64,
    choice: u32,
    /// The tree over the one-time keys, level by level.
    levels: Vec<Vec<Root>>,
}

impl Drop for Keys {
    fn drop(&mut self) {
        self.seed.fill(0);
        std::hint::black_box(&self.seed);
    }
}

/// A one-time signature (Lean `Sig`): the nonce it is for, the salt that makes the digits of the message add up to [`SIG_SUM`], of each chain of the one-time
/// key the value as many steps from its start as the chain's digit, then the siblings of the one-time key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// The nonce it is for, the account's or a later one.
    pub nonce: u64,
    pub salt: u64,
    pub shown: Vec<Root>,
    pub path: Vec<Root>,
}

impl Signature {
    /// How long [`Self::to_bytes`] is.
    pub const BYTES: usize = 24 + 32 * (SIG_CHAINS + KEY_DEPTH);

    /// Lean `chainFrom` of `ends`: the one-time key for `nonce` that the values shown open to on the digits of `m` with the salt.
    pub(super) fn one_time_key(&self, nonce: u64, m: &Root) -> Root {
        let (mut m, mut acc) = (salted(m, self.salt), start_of(nonce));
        self.shown.iter().for_each(|x| {
            open_chain(&mut m, &mut acc, x);
        });
        acc
    }

    /// `nonce ‖ salt ‖ count ‖ value* ‖ count ‖ sibling*`, the first two of eight bytes, the counts of four, and the words little-endian: how an action
    /// carries it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let words = |l: &[Root]| l.iter().flatten().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        [&self.nonce.to_le_bytes()[..], &self.salt.to_le_bytes(), &(self.shown.len() as u32).to_le_bytes(), &words(&self.shown), &(self.path.len() as u32).to_le_bytes(), &words(&self.path)].concat()
    }

    /// The same with the last slot `last` that it is good in after it, in eight bytes: how an action carries the signature of a leg that names that slot and not its batch's.
    pub fn to_bytes_until(&self, last: u64) -> Vec<u8> {
        [&self.to_bytes()[..], &last.to_le_bytes()].concat()
    }

    /// Back, for one of the only shape there is.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (nonce, b) = b.split_first_chunk::<8>()?;
        let (salt, b) = b.split_first_chunk::<8>()?;
        let (count, b) = b.split_first_chunk::<4>()?;
        let (shown, b) = b.split_at_checked(32 * SIG_CHAINS)?;
        let (depth, path) = b.split_first_chunk::<4>()?;
        if (u32::from_le_bytes(*count), u32::from_le_bytes(*depth), path.len()) != (SIG_CHAINS as u32, KEY_DEPTH as u32, 32 * KEY_DEPTH) {
            return None;
        }
        let roots = |b: &[u8]| -> Vec<Root> { b.as_chunks::<32>().0.iter().map(|r| std::array::from_fn(|i| u64::from_le_bytes(*r[8 * i..].first_chunk().expect("8 bytes")))).collect() };
        Some(Signature { nonce: u64::from_le_bytes(*nonce), salt: u64::from_le_bytes(*salt), shown: roots(shown), path: roots(path) })
    }
}

/// The digit of chain `j`.
pub(super) fn digit(m: &Root, j: usize) -> u64 {
    m[j / 32] >> (2 * (j % 32)) & 3
}

impl Keys {
    /// The fixed synthetic tree used to size batches and orders.
    pub(super) fn sizing() -> &'static Self {
        static KEYS: std::sync::OnceLock<Keys> = std::sync::OnceLock::new();
        KEYS.get_or_init(|| Self::new([7; 32]))
    }

    /// Those of an account that is made.
    pub fn new(seed: [u8; 32]) -> Self {
        Self::of_generation(seed, 0, 0)
    }

    /// The keys that `seed` makes for `generation`, the `choice`th of them.
    pub fn of_generation(seed: [u8; 32], generation: u64, choice: u32) -> Self {
        let mut keys = Keys { seed, generation, choice, levels: Vec::new() };
        let first = generation * GENERATION;
        let mut level: Vec<Root> = (first..first + GENERATION).map(|n| chain_from(start_of(n), &keys.secrets(n).map(|s| walk(s, 3)))).collect();
        while level.len() > 1 {
            let next = level.chunks_exact(2).map(|c| h(c[0], c[1])).collect();
            keys.levels.push(std::mem::replace(&mut level, next));
        }
        keys.levels.push(level);
        keys
    }

    /// The keys of `seed` that an account under the key `vk` with this nonce signs with: `None` when `seed` does not hold it.
    pub fn held(seed: [u8; 32], vk: &Root, nonce: u64) -> Option<Self> {
        (0..CHOICES).map(|c| Self::of_generation(seed, nonce / GENERATION, c)).find(|k| k.vk() == *vk)
    }

    /// The `choice`th key that an account under this one with the nonce `nonce` may have next.
    pub fn next(&self, nonce: u64, choice: u32) -> Option<Self> {
        Some(Self::of_generation(self.seed, next_first(nonce)? / GENERATION, choice))
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// Which of the [`CHOICES`] keys of its generation it is.
    pub fn choice(&self) -> u32 {
        self.choice
    }

    /// The nonce that an account has when it comes to have this key.
    pub fn first_nonce(&self) -> u64 {
        self.generation * GENERATION
    }

    /// The starts of the chains of the one-time key for the nonce `n`.
    fn secrets(&self, n: u64) -> [Root; SIG_CHAINS] {
        let (n, choice) = (n.to_le_bytes(), self.choice.to_le_bytes());
        let parts: [&[u8]; 2] = [&n, &choice];
        let mut rng = XofRng::bound(self.seed, b"solana-squared/one-time-key/v2", if self.choice == 0 { &parts[..1] } else { &parts }, &[]);
        std::array::from_fn(|_| std::array::from_fn(|_| rng.next_u64()))
    }

    /// The account's verifier key.
    pub fn vk(&self) -> Root {
        self.levels[KEY_DEPTH][0]
    }

    /// Sign the leg `m` for the nonce `nonce`; `None` when that is of another generation, or the last two of this one, which no leg has.
    pub fn sign(&self, nonce: u64, m: &Root) -> Option<Signature> {
        self.sign_below(LEG_KEYS, nonce, m)
    }

    /// Sign `m`, by which an account has another key ([`change_of`]). That may be by the last one-time key but one.
    pub fn sign_change(&self, nonce: u64, m: &Root) -> Option<Signature> {
        self.sign_below(CHANGE_KEYS, nonce, m)
    }

    /// The change of the account at `key` from this key to `next`, for the nonce `nonce`, signed for the instance `inst`.
    pub fn changes(&self, key: &Root, next: &Root, nonce: u64, inst: &Root) -> Option<Signature> {
        self.sign_change(nonce, &change_of(&self.vk(), key, next, nonce, inst)[1])
    }

    /// Sign, with the last one-time key of the generation, `m`: where the account's lamports go when its ledger ends.
    pub fn sign_last(&self, m: &Root) -> Signature {
        self.sign_below(GENERATION, self.generation * GENERATION + LAST_KEY, m).expect("a nonce of this generation")
    }

    /// The salt is the first whose digits have the sum: about eight thousand hashes on average.
    fn sign_below(&self, most: u64, nonce: u64, m: &Root) -> Option<Signature> {
        if nonce / GENERATION != self.generation || place_of(nonce) >= most {
            return None;
        }
        let salt = (0..).find(|salt| digit_sum(&salted(m, *salt)) == SIG_SUM)?;
        Some(self.show(nonce, m, salt))
    }

    /// The values of the chains for `nonce` at the digits of `m` with `salt`, whatever those add up to.
    pub(super) fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature {
        let d = salted(m, salt);
        let shown = self.secrets(nonce).iter().enumerate().map(|(j, s)| walk(*s, digit(&d, j))).collect();
        Signature { nonce, salt, shown, path: (0..KEY_DEPTH).map(|l| self.levels[l][(place_of(nonce) as usize >> l) ^ 1]).collect() }
    }
}

/// Lean `SigOk`.
pub fn sig_ok(vk: &Root, nonce: u64, m: &Root, s: &Signature) -> bool {
    if s.nonce != nonce || s.shown.len() != SIG_CHAINS || s.path.len() != KEY_DEPTH || digit_sum(&salted(m, s.salt)) != SIG_SUM {
        return false;
    }
    s.path.iter().enumerate().fold(s.one_time_key(nonce, m), |v, (l, sib)| if nonce >> l & 1 == 1 { h(*sib, v) } else { h(v, *sib) }) == *vk
}
