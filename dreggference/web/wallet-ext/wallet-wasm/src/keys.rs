// SPDX-License-Identifier: AGPL-3.0-or-later
//! The keys of one wallet, and the one way to a signature.
//!
//! They come from a seed, or from what a passkey answers ([`Keys::derive_from_webauthn_prf`]). The second kind of wallet has nothing to write down and nothing
//! at rest: the authenticator makes its secret again each time that the user touches it.

use std::cell::RefCell;
use std::rc::Rc;

use dsig_field::keccak::TurboShake256;
use dsig_realcrypto::mldsa65::{self, SIG_BYTES};
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{B32, ExpandedSigningKey, MlDsa65, Seed};
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope, PRF_TURBOSHAKE_DOMAIN, prf_master_salt_canonical};
use sha2::{Digest as _, Sha512};
use zeroize::{Zeroize, Zeroizing};

use crate::disclose::{self, Disclosure};
use crate::engine::step;
use crate::engine::pq_wallet::{WALLET_CTX, device_digest};
use crate::intent::{Pins, Request, Scheme, Signs, signs};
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

record! {
    /// Where others find a wallet of a passkey: the directory's entry of `panzk_passkey::prf_custody`, whose `dir_id` is the digest of the other two.
    #[derive(Clone, Debug)]
    pub struct Directory {
        pub dir_id: Hex<32>,
        pub pk_prf: Hex<32>,
        pub ek_1024: Bytes,
    }
}

pub struct Keys {
    ed: SigningKey,
    pq: ExpandedSigningKey<MlDsa65>,
    pq_public: Vec<u8>,
    notes: NoteKeys,
    /// What [`Keys::one_time`]'s seeds are made of, one for each vault. A tree takes a moment to make.
    once: Zeroizing<[u8; 32]>,
    /// What the wallet's credentials are sealed under where they are stored.
    store: Zeroizing<[u8; 32]>,
    one_time: RefCell<Option<([u8; 32], Rc<step::Keys>)>>,
    /// The keys that the wallet's account has now, when it has gone on from those.
    later: RefCell<Option<([u8; 32], Rc<step::Keys>)>>,
    /// The tree that it is a device of a wallet of three with, which it signed with last ([`Keys::port`]).
    port: RefCell<Option<(([u8; 32], u64), Rc<step::Keys>)>>,
    /// Of a wallet that a passkey opens.
    custody: Option<Box<FaceIdPrfCustody>>,
}

/// The number that a passkey's salt has. Another one is another wallet.
const PRF_EPOCH: u64 = 0;
/// The longest credential id that WebAuthn has.
const CREDENTIAL_ID: usize = 1023;

/// What the authenticator is asked with, on the site `rp`.
pub fn prf_salt(rp: &str) -> Result<[u8; 32], String> {
    prf_master_salt_canonical(rp, PRF_EPOCH).map_err(|e| format!("{e:?}"))
}

/// `TurboSHAKE256(tag ‖ |label| ‖ label ‖ |rest| ‖ rest ‖ secret)`, the lengths in two bytes: a key for one use.
fn derive_prf(label: &str, rest: &[u8], secret: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    let mut x = TurboShake256::new(PRF_TURBOSHAKE_DOMAIN);
    x.absorb(b"solana2-wallet/webauthn-prf/v1");
    for part in [label.as_bytes(), rest] {
        x.absorb(&u16::try_from(part.len()).expect("a label or a credential id").to_le_bytes());
        x.absorb(part);
    }
    x.absorb(secret);
    let mut out = Zeroizing::new([0; 32]);
    x.squeeze(&mut out[..]);
    out
}

/// The seed of one-time keys that sign in `vault` alone, of a secret that opens accounts in many.
pub fn in_vault(label: &str, vault: &[u8; 32], secret: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(step::seed_in(label, vault, secret))
}

/// Why there are no one-time keys without a network.
pub const NO_VAULT: &str = "No network is pinned, and one-time keys are made for one.";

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
        let notes = NoteKeys::new(&derive("drgpool5-spend", seed), &derive("drgpool5-view", seed));
        Self::of(|label| derive(label, seed), notes, None)
    }

    /// The wallet of a passkey: `prf` is what the authenticator answers to [`prf_salt`], and `credential` the passkey's id.
    ///
    /// The keys of shielded notes, and the ML-KEM-1024 key that others write to, are those that `panzk_passkey::prf_custody` makes of `prf` alone. The others are the
    /// wallet's own, and the id is hashed into them. None is the passkey's P-256 key, which signs nothing here and is never shown to a ledger.
    pub fn derive_from_webauthn_prf(prf: &[u8; 32], credential: &[u8]) -> Result<Self, String> {
        if credential.is_empty() || credential.len() > CREDENTIAL_ID {
            return Err("Not a passkey's id.".into());
        }
        let custody = FaceIdPrfCustody::from_prf_secret(*prf).map_err(|_| "The passkey answered nothing.")?;
        let notes = NoteKeys::new(custody.sk_spend(), custody.nk_view());
        Ok(Self::of(|label| derive_prf(label, credential, prf), notes, Some(Box::new(custody))))
    }

    fn of(derive: impl Fn(&str) -> Zeroizing<[u8; 32]>, notes: NoteKeys, custody: Option<Box<FaceIdPrfCustody>>) -> Self {
        let mut xi = Seed::from(*derive("ml-dsa-65"));
        let pq = ExpandedSigningKey::<MlDsa65>::from_seed(&xi);
        xi.as_mut_slice().zeroize();
        Keys {
            ed: SigningKey::from_bytes(&derive("ed25519")),
            pq_public: pq.verifying_key().encode().as_slice().to_vec(),
            pq,
            notes,
            once: derive("one-time"),
            store: derive("credentials"),
            one_time: RefCell::new(None),
            later: RefCell::new(None),
            port: RefCell::new(None),
            custody,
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

    /// The first keys of the wallet's account in the ledger of `vault`, where its proof checks the signatures ([`crate::update`]): its address is of these, whichever it has now.
    /// In each vault they are others, whatever the wallet is made of: an account begins at the first key, and a key that signed in two vaults would have signed two messages.
    pub fn one_time(&self, vault: Option<&[u8; 32]>) -> Result<Rc<step::Keys>, String> {
        let v = vault.ok_or(NO_VAULT)?;
        let mut made = self.one_time.borrow_mut();
        if let Some((_, k)) = made.as_ref().filter(|m| m.0 == *v) {
            return Ok(k.clone());
        }
        let keys = Rc::new(step::Keys::new(*in_vault("one-time", v, &self.once)));
        *made = Some((*v, keys.clone()));
        Ok(keys)
    }

    /// The `tree`th tree of one-time keys that the wallet is a device with, of a wallet of three devices in the ledger of `vault` ([`crate::port`]). The terms of such a wallet name the
    /// tree for good and its account has no other key, so each wallet has a tree of its own, which signs for nothing else.
    pub fn port(&self, vault: &[u8; 32], tree: u64) -> Rc<step::Keys> {
        let mut made = self.port.borrow_mut();
        if let Some((_, k)) = made.as_ref().filter(|m| m.0 == (*vault, tree)) {
            return k.clone();
        }
        let keys = Rc::new(step::Keys::new(*in_vault(&format!("port/{tree}"), vault, &self.once)));
        *made = Some(((*vault, tree), keys.clone()));
        keys
    }

    fn custody(&self) -> Result<&FaceIdPrfCustody, String> {
        self.custody.as_deref().ok_or_else(|| "This wallet is of a seed, and in no directory.".into())
    }

    pub fn directory(&self) -> Result<Directory, String> {
        let e = self.custody()?.directory_entry();
        Ok(Directory { dir_id: Hex(e.dir_id), pk_prf: Hex(e.pk_prf), ek_1024: Bytes(e.ek_1024.to_vec()) })
    }

    /// The key that a ticket is asked for under, and that signs the one envelope sealed under it ([`crate::sealed::Envelope`]). It is made of `nonce`, which the page makes anew
    /// before it asks for each ticket: so it names neither the wallet nor another of its tickets, and the wallet can make it again when it seals.
    pub fn ticket_owner(&self, nonce: &[u8; 32]) -> SigningKey {
        SigningKey::from_bytes(&self.notes.secret(b"ticket-owner", &[nonce]))
    }

    /// What `envelope` says, a `DRGDISC2` that was sealed to this wallet's entry in the directory. Of one for somebody else, nothing.
    pub fn discover(&self, envelope: &[u8]) -> Result<Option<Bytes>, String> {
        let e = NoteDiscoveryEnvelope::decode(envelope).map_err(|_| "Not a sealed note.")?;
        Ok(self.custody()?.open_note_discovery(&e).ok().map(|b| Bytes(b.to_vec())))
    }

    /// The keys that the wallet's account has when it is under `vk` with this nonce; `None` when that is no key of this wallet's.
    pub fn one_time_now(&self, vault: &[u8; 32], vk: &step::Root, nonce: u64) -> Option<Rc<step::Keys>> {
        if let Some((_, k)) = self.later.borrow().as_ref().filter(|(v, k)| v == vault && k.vk() == *vk) {
            return Some(k.clone());
        }
        let k = Rc::new(step::Keys::held(*in_vault("one-time", vault, &self.once), vk, nonce)?);
        *self.later.borrow_mut() = Some((*vault, k.clone()));
        Some(k)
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
        let approved = signs(request, pins, &account, &self.notes).map_err(|why| format!("Blind signing refused: {why}"))?;
        if approved.shown() != *shown {
            return Err("The request is not the one that was shown.".into());
        }
        match approved {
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
            Signs::Sealed(b, _) => Ok(b.seal(pins, &account, &|m| self.ed.sign(m).to_bytes(), &self.notes.secret(b"sealed-order", &[random, shown]))?.write()),
            Signs::Envelope(e, _) => Ok(e.seal(pins, &self.ticket_owner(&e.nonce.0), &self.notes.secret(b"sealed-envelope", &[random, shown]))?.write()),
            Signs::Update(u) => Ok(u.sign(pins, self, random, &self.notes)?.write()),
            Signs::Launch(t) => Ok(t.sign(pins, random, &self.notes)?.write()),
            Signs::Port(t, _) => Ok(t.sign(pins, self)?.write()),
            Signs::PortExit(t, _) => Ok(t.sign(pins, self)?.write()),
            Signs::Name(name, _) => {
                crate::leave_job(Zeroizing::new(name.job(pins, self, random)?.to_bytes()));
                Ok(answer([("name", Value::Text(name.name.clone()))]))
            }
            Signs::Piece(piece, _) => {
                crate::leave_job(Zeroizing::new(piece.job(pins, self, random)?.to_bytes()));
                Ok(answer([("piece", piece.piece.number.write())]))
            }
            Signs::PayWordTick(frame, _) => Ok(answer([("frame", frame.write())])),
            Signs::PayWordOpen(plan) => {
                let made = plan.job(self.notes.secret(b"payword-open-proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::PayWordSettle(plan) => {
                let made = plan.job(self.notes.secret(b"payword-settle-proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::Spend(plan) => {
                let made = plan.job(self.notes.secret(b"proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::FlowSelfSettle(plan) => {
                let made = plan.job(self.notes.secret(b"flow-self-settle-proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::Consolidate(plan) => {
                let made = plan.job(self.notes.secret(b"consolidate-proof", &[random, shown]));
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                crate::leave_job(job);
                Ok(public.write())
            }
            Signs::Claims(plan) => {
                let signatures = plan.digests().iter().map(|d| self.ed.sign(d).to_bytes()).collect();
                let made = plan.job(self.notes.secret(b"claims", &[random, shown]), signatures);
                let (job, public) = made.ok_or("The ledger's proofs have parameters this wallet does not know.")?;
                if let Some(job) = job {
                    crate::leave_job(job);
                }
                Ok(public.write())
            }
            Signs::Present(showing) => {
                let (job, told) = showing.job(self.notes.secret(b"presentation", &[random, shown]));
                crate::leave_job(job);
                Ok(told.write())
            }
            Signs::FrozenExit(fx, _) => {
                let vault = pins.vault.ok_or(NO_VAULT)?.0;
                let root_hex = |r: &step::Root| {
                    let w = step::wide(r);
                    Hex(<[u8; 32]>::try_from(&w[..32]).expect("32 bytes")).write()
                };
                let consent = |address: &[u8; 32]| dsig_solana_wire::wind_out::consent(&vault, &step::short(address), &fx.to.0);
                let one_time = |k: &step::Keys, address: [u8; 32], waits: bool| {
                    let (vk, sig) = (k.vk(), k.sign_last(&consent(&address)));
                    let unmade = dsig_solana_wire::wind_out::Unmade { vk, floor: None, commitment: step::PLAIN, number: 0 };
                    answer([
                        ("kind", Value::Text("one_time".into())),
                        ("address_hex", Hex(address).write()),
                        ("vk_hex", root_hex(&vk)),
                        ("generation", crate::json::Num(k.generation()).write()),
                        ("salt", crate::json::Num(sig.salt).write()),
                        ("shown_hex", Value::List(sig.shown.iter().map(root_hex).collect())),
                        ("path_hex", Value::List(sig.path.iter().map(root_hex).collect())),
                        ("unmade_hex", if waits { Bytes(unmade.bytes().to_vec()).write() } else { Value::Null }),
                    ])
                };
                let mut acc_out = Value::Null;
                if let Some(a) = &fx.account {
                    acc_out = if a.one_time {
                        let first = self.one_time(Some(&vault))?;
                        if a.address.0 != step::account_at(&first.vk()) {
                            return Err("That address is not this wallet's one-time-key account.".into());
                        }
                        let k = match a.vk {
                            Some(vk) => self
                                .one_time_now(&vault, &step::short(&vk.0), a.nonce.map_or(0, |n| n.0))
                                .ok_or("This wallet does not hold that one-time key.")?,
                            None => first,
                        };
                        one_time(&k, a.address.0, a.nonce.is_none())
                    } else {
                        let msg = step::wide(&consent(&a.address.0));
                        answer([
                            ("kind", Value::Text("ed25519".into())),
                            ("public_key_hex", account.public_key.write()),
                            ("signature_hex", Hex(self.ed.sign(&msg).to_bytes()).write()),
                        ])
                    };
                }
                let mut links_out = Vec::new();
                if let Some(seeds) = &fx.links {
                    for seed in seeds {
                        let k = step::Keys::new(*in_vault("link", &vault, &seed.0));
                        links_out.push(one_time(&k, step::account_at(&k.vk()), true));
                    }
                }
                let mut notes_out = Vec::new();
                if let Some(nr) = &fx.notes {
                    let instance = pins.instance.ok_or("no instance is pinned in the wallet's settings")?.0;
                    let bridged: Vec<(u64, [u8; 32], u8, &[u8])> = nr
                        .bridged
                        .iter()
                        .map(|b| (b.asset.0, b.mint.0, b.decimals, b.bridge_opening.0.as_slice()))
                        .collect();
                    let note_seed = self.notes.secret(b"frozen-escape-notes", &[random, shown]);
                    let (job, summary) = self.notes.frozen_escape_job(
                        nr.direct == Some(true),
                        &instance,
                        &vault,
                        &nr.state_root.0,
                        nr.inbox.0,
                        &fx.to.0,
                        &nr.exit_verifier.0,
                        nr.exit_tier,
                        &nr.notes_account.0,
                        &nr.scope.0,
                        &nr.leaves,
                        &nr.spent,
                        &nr.records,
                        nr.pool_asset.map(|n| n.0),
                        &bridged,
                        &nr.key_shown.0,
                        &nr.notes_opening.0,
                        &nr.told_json.0,
                        &note_seed,
                    )?;
                    if let Some(job) = job {
                        crate::leave_job(job);
                    }
                    notes_out = summary;
                }
                Ok(answer([
                    ("account", acc_out),
                    ("links", Value::List(links_out)),
                    ("notes", notes_out.write()),
                ]))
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
