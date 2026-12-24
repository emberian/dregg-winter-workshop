// SPDX-License-Identifier: AGPL-3.0-or-later
//! The keys of one wallet, and the one way to a signature.

use std::cell::OnceCell;

use dsig_realcrypto::mldsa65::{self, SIG_BYTES};
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{B32, ExpandedSigningKey, MlDsa65, Seed};
use sha2::{Digest as _, Sha512};
use zeroize::{Zeroize, Zeroizing};

use crate::disclose::{self, Disclosure};
use crate::engine::step;
use crate::engine::pq_wallet::{WALLET_CTX, device_digest};
use crate::intent::{Pins, Request, Scheme, Signs, review, signs};
use crate::json::{Bytes, Hex, Json as _, Value};
use crate::notes::NoteKeys;
use crate::solana::base58;

record! {
    /// What anybody may know of a wallet.
    #[derive(Clone, Debug)]
    pub struct Account {
        pub address: String,
        pub public_key: Hex<32>,
        pub pq_public_key: Bytes,
        pub pq_device: Hex<50>,
    }
}

pub struct Keys {
    ed: SigningKey,
    pq: ExpandedSigningKey<MlDsa65>,
    pq_public: Vec<u8>,
    notes: NoteKeys,
    /// The seed of [`Keys::one_time`]'s, whose tree takes a moment to make.
    once: Zeroizing<[u8; 32]>,
    /// What the wallet's credentials are sealed under where they are stored.
    store: Zeroizing<[u8; 32]>,
    one_time: OnceCell<step::Keys>,
}

fn derive(label: &str, seed: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    let mut wide: [u8; 64] = Sha512::new().chain_update(b"solana2-wallet/v1/").chain_update(label).chain_update(seed).finalize().into();
    let out = Zeroizing::new(*wide.first_chunk().expect("32 bytes"));
    wide.zeroize();
    out
}

fn answer<const N: usize>(fields: [(&str, Value); N]) -> Value {
    Value::Record(fields.map(|(k, v)| (k.into(), v)).into())
}

impl Keys {
    pub fn new(seed: &[u8; 32]) -> Self {
        let mut xi = Seed::from(*derive("ml-dsa-65", seed));
        let pq = ExpandedSigningKey::<MlDsa65>::from_seed(&xi);
        xi.as_mut_slice().zeroize();
        Keys {
            ed: SigningKey::from_bytes(&derive("ed25519", seed)),
            pq_public: pq.verifying_key().encode().as_slice().to_vec(),
            pq,
            notes: NoteKeys::new(&derive("drgpool5-spend", seed), &derive("drgpool5-view", seed)),
            once: derive("one-time", seed),
            store: derive("credentials", seed),
            one_time: OnceCell::new(),
        }
    }

    pub fn account(&self) -> Account {
        let public_key = self.ed.verifying_key().to_bytes();
        Account {
            address: base58(&public_key),
            public_key: Hex(public_key),
            pq_public_key: Bytes(self.pq_public.clone()),
            pq_device: Hex(device_digest(&self.pq_public)),
        }
    }

    /// The keys of the wallet's account in a ledger whose proof checks the signatures ([`crate::update`]).
    pub fn one_time(&self) -> &step::Keys {
        self.one_time.get_or_init(|| step::Keys::new(*self.once))
    }

    /// The key that the wallet's credentials are sealed under at rest. It opens nothing else.
    pub fn store_key(&self) -> &[u8; 32] {
        &self.store
    }

    pub fn notes(&self) -> &NoteKeys {
        &self.notes
    }

    /// A FIPS 204 signature, checked with the verifier the kernel runs before anybody gets it.
    fn ml_dsa(&self, message: &[u8], ctx: &[u8], random: &[u8; 32]) -> Result<Vec<u8>, String> {
        let head = [0, u8::try_from(ctx.len()).map_err(|_| "a context of more than 255 bytes")?];
        let sig = self.pq.sign_internal(&[&head, ctx, message], &B32::from(*random)).encode().as_slice().to_vec();
        if sig.len() != SIG_BYTES || !mldsa65::verify(&self.pq_public, message, ctx, &sig) {
            return Err("The signature does not verify. Nothing was signed.".into());
        }
        Ok(sig)
    }

    /// Sign what `request` asks, if it reads as it did when the user was shown `shown`. For a spend, leave its job for the prover
    /// ([`crate::take_job`]) and answer what the page gets beside the proof.
    pub fn authorize(&self, request: &Request, pins: &Pins, shown: &[u8; 50], random: &[u8; 32]) -> Result<Value, String> {
        let account = self.account();
        let read = review(request, pins, &account, &self.notes);
        if let Some(why) = read.refused {
            return Err(format!("Blind signing refused: {why}"));
        }
        if read.shown.0 != *shown {
            return Err("The request is not the one that was shown.".into());
        }
        match signs(request, pins, &account, &self.notes)? {
            Signs::Transaction { mut wire, at, message } => {
                wire[at..at + 64].copy_from_slice(&self.ed.sign(&message).to_bytes());
                Ok(answer([("signedTransaction", Bytes(wire).write())]))
            }
            Signs::Message(m) => Ok(answer([("signature", Hex(self.ed.sign(&m).to_bytes()).write()), ("signedMessage", Bytes(m).write())])),
            Signs::Digest { bytes, scheme: Scheme::MlDsa65 } => Ok(answer([
                ("scheme", Scheme::MlDsa65.write()),
                ("signature", Bytes(self.ml_dsa(&bytes, WALLET_CTX, random)?).write()),
                ("signedDigest", Bytes(bytes).write()),
                ("publicKey", account.pq_public_key.write()),
                ("device", account.pq_device.write()),
            ])),
            Signs::Digest { bytes, scheme: Scheme::Ed25519 } => Ok(answer([
                ("scheme", Scheme::Ed25519.write()),
                ("signature", Hex(self.ed.sign(&bytes).to_bytes()).write()),
                ("signedDigest", Bytes(bytes).write()),
                ("publicKey", account.public_key.write()),
            ])),
            Signs::Several(l) => Ok(answer([("signatures", l.iter().map(|d| Hex(self.ed.sign(d).to_bytes())).collect::<Vec<_>>().write())])),
            Signs::Update(u) => Ok(u.sign(pins, self.one_time())?.write()),
            Signs::Name(name, _) => {
                crate::leave_job(Zeroizing::new(name.job(pins, self, random)?.to_bytes()));
                Ok(answer([("name", Value::Text(name.name.clone()))]))
            }
            Signs::Piece(piece, _) => {
                crate::leave_job(Zeroizing::new(piece.job(pins, self, random)?.to_bytes()));
                Ok(answer([("piece", piece.piece.number.write())]))
            }
            Signs::Spend(plan) => {
                let made = plan.job(self.notes.secret(b"proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::Present(showing) => {
                let (job, told) = showing.job(self.notes.secret(b"presentation", &[random, shown]));
                crate::leave_job(job);
                Ok(told.write())
            }
        }
    }

    /// The disclosure that the user was shown, but for the proofs of its notes: their job is left for the prover ([`crate::take_job`]).
    pub fn disclose(&self, request: &disclose::Request, pins: &Pins, shown: &[u8; 50], random: &[u8; 32]) -> Result<Disclosure, String> {
        let read = request.read(pins, &self.notes)?;
        let digest = read.statement.digest();
        if digest != *shown {
            return Err("The disclosure is not the one that was shown.".into());
        }
        // Whoever gets an opening can show it on: the key says who showed it. The other notes' owner speaks in their proofs.
        let signed = if read.statement.openings.is_empty() { None } else { Some(Bytes(self.ml_dsa(&digest, disclose::CTX, random)?)) };
        if let Some(job) = read.job(|i| self.notes.secret(b"innocence", &[random, shown, &[i]]))? {
            crate::leave_job(job);
        }
        Ok(Disclosure { statement: read.statement, proofs: Vec::new(), public_key: signed.as_ref().map(|_| Bytes(self.pq_public.clone())), signature: signed })
    }
}
