// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's studio: a private generative piece looked at, minted, opened and moved on its owner's device, with the engine's own code
//! (`panzk_zkvm::solana_squared::collection`). Each proof is checked as a receiver does before anybody gets it.
//!
//! The module is loaded when somebody opens a collection. It imports nothing, so it has no way to send what it is given anywhere. A
//! request is a byte that says what is asked, then fields; every answer is a byte, zero for one that is good, and then the answer or why
//! there is none.

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address, Wallet};
use zeroize::Zeroize;

#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/collection.rs"]
#[allow(dead_code)]
pub mod collection;

pub type Digest = [u8; 50];
type Key = Digest;

/// What the engine's file takes from its crate.
pub struct Delta {
    pub delta: i64,
}
pub struct LegStatement {
    pub tx: Digest,
    pub key: Key,
    pub before: Digest,
    pub after: Digest,
    pub deltas: Vec<Delta>,
}
mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

use collection::{Book, CANVAS_WORDS, Secret, TraitProof, art, pixels};

// The randomness comes with each request. The crates below link a source for provers this module does not call.
#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let (a, rest) = self.0.split_first_chunk::<N>().ok_or("A request cut short.")?;
        self.0 = rest;
        Ok(*a)
    }
    fn u64(&mut self) -> Result<u64, String> {
        self.take().map(u64::from_le_bytes)
    }
    fn profile(&mut self) -> Result<BinZkProfile, String> {
        match self.take()? {
            [0] => Ok(BinZkProfile::Everyday80),
            [1] => Ok(BinZkProfile::Standard128),
            _ => Err("No such level of proofs.".into()),
        }
    }
    fn secret(&mut self) -> Result<Secret, String> {
        let s = Secret { seed: [self.u64()?, self.u64()?, self.u64()?, self.u64()?], rule: self.u64()? & !art::RULE_ZERO };
        Ok(s)
    }
    fn address(&mut self) -> Result<Address, String> {
        Ok(Address(self.take::<ADDRESS_BYTES>()?))
    }
    fn book(&mut self) -> Result<Book, String> {
        Book::from_bytes(self.0).ok_or_else(|| "Not a collection.".into())
    }
}

/// A wallet of the pool, by its seed and its spend key.
struct Me {
    wallet: Wallet,
    sk: [u8; 32],
    pk: [u8; 32],
}

impl Me {
    fn read(f: &mut Fields<'_>) -> Result<Self, String> {
        let (seed, sk) = (f.take()?, f.take()?);
        let pk = pool5_pk_prf(&sk);
        Ok(Me { wallet: Wallet::from_seed(&seed, &pk), sk, pk })
    }
}

impl Drop for Me {
    fn drop(&mut self) {
        self.sk.zeroize();
    }
}

fn rgba(canvas: &[u64; CANVAS_WORDS]) -> Vec<u8> {
    pixels(canvas).into_iter().flatten().collect()
}

/// Answer a request.
pub fn answer(request: &[u8]) -> Result<Vec<u8>, String> {
    let mut f = Fields(request);
    match f.take()? {
        // The picture of a seed and a rule word (its bits that no cell reads are dropped), then its traits: 16,384 bytes and four.
        [0] => {
            let p = art::piece(&f.secret()?);
            Ok([rgba(&p.canvas), (p.traits as u32).to_le_bytes().to_vec()].concat())
        }
        // A mint: the collection's account, the secret, whether the picture is shown, to whom, two seeds, the level, the collection.
        [1] => {
            let (account, secret, [shown]) = (f.take()?, f.secret()?, f.take()?);
            let (to, m, seed, profile) = (f.address()?, f.take()?, f.take()?, f.profile()?);
            let mut book = f.book()?;
            let leg = book.mint(&account, &secret, shown != 0, &to, profile, &m, seed)?;
            book.take(&account, &[0; 50], &leg, profile)?;
            Ok(leg.to_bytes())
        }
        // What `Me` holds of a collection: for each piece its number, its traits and its picture.
        [2] => {
            let me = Me::read(&mut f)?;
            let book = f.book()?;
            let mut out = Vec::new();
            for (i, (r, e)) in book.records.iter().zip(&book.envelopes).enumerate() {
                let Some(held) = e.open(&me.wallet, &me.pk, r) else { continue };
                let canvas = if r.shown { Some(book.canvases[i].clone()) } else { held.picture(&book.canvases[i], r) };
                out.extend((i as u64).to_le_bytes());
                out.extend((held.trait_word as u32).to_le_bytes());
                out.extend(rgba(&canvas.ok_or("A piece whose picture is not its own.")?));
            }
            Ok(out)
        }
        // The pictures that a collection shows everybody: for each its number and its picture.
        [3] => {
            let book = f.book()?;
            let shown = book.records.iter().zip(&book.canvases).enumerate().filter(|(_, (r, _))| r.shown);
            Ok(shown.flat_map(|(i, (_, c))| [(i as u64).to_le_bytes().to_vec(), rgba(c)].concat()).collect())
        }
        // A move: the account, the transaction's digest, who holds the piece, its number, to whom, two seeds, the level, the collection.
        [4] => {
            let (account, tx) = (f.take()?, f.take()?);
            let me = Me::read(&mut f)?;
            let (number, to, m, seed, profile) = (f.u64()?, f.address()?, f.take()?, f.take()?, f.profile()?);
            let mut book = f.book()?;
            let at = number as usize;
            let (r, e) = book.records.get(at).zip(book.envelopes.get(at)).ok_or("No piece of that number.")?;
            let held = e.open(&me.wallet, &me.pk, r).ok_or("Somebody else holds that piece.")?;
            let leg = book.transfer(&account, &tx, number, &held, &me.sk, &to, profile, &m, seed)?;
            book.take(&account, &tx, &leg, profile)?;
            Ok(leg.to_bytes())
        }
        // That a trait of a held piece is at least a bound, for who asked (32 bytes): the proof's bytes.
        [5] => {
            let me = Me::read(&mut f)?;
            let (number, [which, bound], asked, seed, profile) = (f.u64()?, f.take()?, f.take::<32>()?, f.take()?, f.profile()?);
            let book = f.book()?;
            let at = number as usize;
            let (r, e) = book.records.get(at).zip(book.envelopes.get(at)).ok_or("No piece of that number.")?;
            let held = e.open(&me.wallet, &me.pk, r).ok_or("Somebody else holds that piece.")?;
            let p = TraitProof::prove(r, &held, which, bound, &asked, profile, seed)?;
            p.check(r, &asked, profile)?;
            Ok(p.proof.to_wire_bytes())
        }
        // Whether such a proof holds of a piece: nothing, or why it does not.
        [6] => {
            let (number, [which, bound], asked, profile) = (f.u64()?, f.take()?, f.take::<32>()?, f.profile()?);
            let n = f.u64()? as usize;
            let (proof, rest) = f.0.split_at_checked(n).ok_or("A request cut short.")?;
            let proof = dsig_slab::slab_circuit::SlabCircuitProof::from_wire_bytes(proof).map_err(|_| "Not a proof.")?;
            f.0 = rest;
            let book = f.book()?;
            let r = book.records.get(number as usize).ok_or("No piece of that number.")?;
            TraitProof { which, bound, proof }.check(r, &asked, profile).map(|()| Vec::new())
        }
        _ => Err("No such request.".into()),
    }
}

#[cfg(target_arch = "wasm32")]
mod exports {
    /// Room for the `n` bytes of a request.
    #[unsafe(no_mangle)]
    extern "C" fn art_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    /// Answer the request at `p`, which is wiped: `address << 32 | length` of the answer.
    #[unsafe(no_mangle)]
    extern "C" fn art_answer(p: *mut u8, n: usize) -> u64 {
        // SAFETY: `p` is of `art_alloc(n)` and is given once; the caller is this module's loader.
        let mut request = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) };
        let answer = super::answer(&request);
        zeroize::Zeroize::zeroize(&mut request);
        let b = match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        }
        .into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }

    /// Give back an answer.
    #[unsafe(no_mangle)]
    extern "C" fn art_free(p: *mut u8, n: usize) {
        // SAFETY: `p` and `n` are of an answer of `art_answer`, given back once.
        drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) });
    }
}
