// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Solana² wallet below its user interface: the keys, the reading of what they sign, and the light client.
//!
//! **Nothing is signed that is not read.** [`intent::review`] takes a request apart into effects and makes the digest itself, from
//! the fields it shows. [`keys::Keys::authorize`] is the one way to a signature: it reads the request again, and signs only what
//! [`intent::review`] did not refuse and only the digest the user was shown. No export signs bytes a caller chose.
//!
//! **The receivers' own code.** The ZODA check is `dsig_binfield::zoda`'s, committee certificates and hand-offs are
//! `solana_squared::operator`'s, the gate machine is `solana_squared::qwen_gate`'s, guardian releases are `pqtr_sched`'s, and
//! FIPS 204 signatures are checked after signing by `dsig_realcrypto::mldsa65`, the verifier the kernel runs.
//!
//! **The interface.** The module imports nothing. A request is JSON, with bytes in hex and 64-bit numbers in decimal strings,
//! and beside it one blob of bytes; the answer is JSON. The seed comes in by [`ssq_open`], or a passkey's secret by [`ssq_open_prf`], which wipe the buffer it came in. What a
//! spend of a shielded note, a credential or a disclosure is proved from goes out by [`ssq_job`], once, to the prover on this device
//! (`prover-wasm`).

#[macro_use]
pub mod json;

pub mod credentials;
pub mod custody;
pub mod disclose;
pub mod engine;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/solana_squared/return_sweep.rs"]
mod return_sweep;
pub mod guardian;
pub mod intent;
pub mod keys;
pub mod light;
pub mod frozen;
use frozen::{bump, net};
pub mod naming;
pub mod claims;
pub mod market;
pub mod ranges;
pub mod node;
pub mod notes;
pub mod pieces;
pub mod sealed;
pub mod solana;
pub mod spend;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/tab.rs"]
#[allow(dead_code)]
pub mod tab;
#[allow(dead_code)]
pub mod uniform_blind_vc;
pub mod update;
#[path = "../../../../../panzk/crates/panzk-zkvm/src/wire.rs"]
#[allow(dead_code)]
mod wire;

use std::cell::RefCell;

use zeroize::{Zeroize, Zeroizing};

use json::{Hex, Json, Value};
use keys::Keys;

// `qwen_gate` finds its claims under this name.
extern crate self as dreggference_moe_verify;
extern crate self as dreggference_qwen_verify;

/// The claims of `dreggference_qwen_verify`, without its receipts. A wallet knows no model's [`claim::Screen`], so it runs no move of a
/// gate that shows a receipt, and nobody signs one.
pub mod claim {
    pub use qwen_verify::claim::{Ruling, Withdrawal, Word, uint};

    #[derive(Clone, Copy, Debug)]
    pub enum Screen {}

    impl Screen {
        pub fn model_commitment(&self) -> Word {
            match *self {}
        }

        pub fn policy_commitment(&self) -> Word {
            match *self {}
        }

        pub fn rule(&self, _: &Withdrawal, _: &[u8]) -> Result<Ruling, String> {
            match *self {}
        }

        pub fn token(&self, _: &Withdrawal, _: &[u8]) -> Result<u32, String> {
            match *self {}
        }
    }
}

/// The screen of `dreggference_moe_verify`, of which a wallet has none either.
pub mod screen {
    use crate::claim::{Ruling, Withdrawal, Word};

    #[derive(Clone, Copy, Debug)]
    pub enum MoeScreen {}

    impl MoeScreen {
        pub fn model_commitment(&self) -> Word {
            match *self {}
        }

        pub fn policy_commitment(&self) -> Word {
            match *self {}
        }

        pub fn rule(&self, _: &[Withdrawal], _: &[u8]) -> Result<Vec<Ruling>, String> {
            match *self {}
        }
    }
}

/// Where `solana_squared`'s files, included in [`engine`], look for the framed digest.
pub mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

// The crates above link two versions of `getrandom` for provers the wallet does not call. Randomness comes from the caller.
#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}
#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
unsafe extern "Rust" fn __getrandom_v03_custom(_: *mut u8, _: usize) -> Result<(), getrandom::Error> {
    Err(getrandom::Error::UNSUPPORTED)
}

thread_local!(static KEYS: RefCell<Option<Keys>> = const { RefCell::new(None) });
thread_local!(static JOB: RefCell<Option<Zeroizing<Vec<u8>>>> = const { RefCell::new(None) });

fn leave_job(job: Zeroizing<Vec<u8>>) {
    JOB.set(Some(job));
}

/// The job of what was authorized last. It has the spend key, or a credential: it is for `prover-wasm`, and is given once.
pub fn take_job() -> Option<Zeroizing<Vec<u8>>> {
    JOB.take()
}

choice! {
    enum Call {
        /// The open wallet's public keys.
        Account,
        /// What a request does.
        Review { request: Box<intent::Request>, pins: intent::Pins },
        /// Sign what [`Call::Review`] showed as `shown`. `random` hedges the signature.
        Authorize { request: Box<intent::Request>, pins: intent::Pins, shown: Hex<50>, random: Hex<32> },
        /// Check a batch header, its committee and a sample of its data. The blob is a [`light::Package`].
        VerifyLight { anchor: Hex<{ light::ANCHOR_BYTES }> },
        /// Check an account that a node shows. The blob is the [`light::Package`] of the batch it is of.
        /// `me` here and below is the Ed25519 key of whoever asks, for a page that has this module without keys; without it, the open wallet's. `one_time` is the key that [`Call::OneTimeKeyIn`] gives, on a network that takes such keys.
        VerifyAccount { anchor: Hex<{ light::ANCHOR_BYTES }>, account: node::Account, me: Option<Hex<32>>, one_time: Option<Hex<32>> },
        /// Check that a batch's published bytes are the ones its header commits to, all of them. The blob is the [`light::Package`], of `light`
        /// bytes, and then those.
        VerifyBatch { anchor: Hex<{ light::ANCHOR_BYTES }>, light: usize },
        /// Rebuild a frozen account from the pinned vault, genesis snapshot and groups of signed coded replies.
        ReconstructEscape { pins: intent::Pins, account: Hex<32> },
        /// Where the pinned vault, the record with what batch `seq` pays and the shell of `account` are on L1.
        Places { pins: intent::Pins, seq: Option<json::Num>, account: Option<Hex<32>> },
        /// What the pinned vault's account on L1 says. The blob is its data.
        Vault,
        /// V3 account and record addresses. The blob is the pinned vault account.
        VaultV3 { pins: intent::Pins, seq: Option<json::Num> },
        /// Seal without a ticket or position. The blob is the pinned vault account.
        SealL1 { pins: intent::Pins, key: json::Bytes, plaintext: json::Bytes, random: Hex<32> },
        /// The unsigned wire of a typed custody request.
        VaultTransaction { pins: intent::Pins, custody: Box<custody::Custody>, me: Option<Hex<32>> },
        /// Check contiguous record bytes against pinned chain heads and a settled call. Returns the SPL recovery and optional native credit (key, amount).
        ReadReturnSweep { from: Hex<32>, call_hash: Hex<32>, paid: json::Num, call: json::Bytes, first: json::Num, before: Hex<32>, after: Hex<32> },
        /// Bind the return terms before computing the exit digest.
        BindReturnSweep { out_mint: Hex<32>, min_out: json::Num, stealth_out_recipient: Hex<32>, stealth_refund_recipient: Hex<32>, recovery: Hex<32> },
        /// Unsigned forward order. The blob is the 376-byte terms and route
        /// through the adapter. A zero timer chooses authenticated absence.
        ReserveIntent { program: Hex<32>, maker: Hex<32>, now: json::Num, timer: json::Num, max_clock_skew: json::Num, max_relay_delay: json::Num },
        /// The same of an account that a node shows. The blob is the [`light::Package`] of the last batch that it has settled, of `light` bytes, and then its data.
        Snapshot { anchor: Hex<{ light::ANCHOR_BYTES }>, vault: Hex<32>, now: json::Num, window: light::Snapshot },
        SettledVault { anchor: Hex<{ light::ANCHOR_BYTES }>, light: usize },
        /// What the shell of `account` says. The blob is its data.
        Shell { pins: intent::Pins, account: Hex<32> },
        /// The numbers of the exits of a batch that pay `to`, each checked against the header.
        Exits { pins: intent::Pins, of: node::Exits, to: Hex<32> },
        /// Whether the record of what L1 pays, which is the blob, is of these batches, which it settled at once, and of no more.
        Whole { of: node::AtOnce },
        /// Whether exit `index` of batch `seq` is claimed by that record.
        Claimed { pins: intent::Pins, of: node::AtOnce, seq: json::Num, index: usize },
        /// An unsigned L1 transaction, for [`Call::Review`]. The blob is the vault's data, or the batch's record.
        Deposit { pins: intent::Pins, deposit: node::Deposit, me: Option<Hex<32>> },
        Claim { pins: intent::Pins, claim: node::Claim, me: Option<Hex<32>> },
        /// An unsigned message for the ledger that takes lamports of the wallet's Solana account there to L1.
        Home { pins: intent::Pins, lamports: json::Num, nonce: json::Num, me: Option<Hex<32>> },
        /// What an account of the ledger is under that this wallet's Ed25519 key signs for.
        SignerKey { me: Option<Hex<32>> },
        /// What the wallet's account is under in the ledger of `vault`, whose proof checks the signatures: the root of its one-time keys.
        OneTimeKeyIn { vault: Option<Hex<32>> },
        /// Whether `key` is what the wallet's account in that ledger is under when it has counted to `nonce`: its first key, or one that it went on to.
        HoldsOneTime { vault: Hex<32>, key: Hex<32>, nonce: json::Num },
        /// The address of the account that the wallet makes under `key`, one of the two above.
        AccountAt { key: Hex<32> },
        /// The address of the account for good number `number` under this wallet's Ed25519 key.
        Holding { number: json::Num, me: Option<Hex<32>> },
        /// What the ledger's account of a hall is under.
        HallKey { hall: market::Hall },
        /// What the ledger's account of a market of claims is under.
        ClaimsKey { of: claims::Claims },
        /// The notes of this wallet in a market of claims.
        ClaimHoldings { of: claims::Claims, pins: intent::Pins },
        /// Check that a batch of a hall was cleared as a node says.
        VerifyClearing { of: market::Cleared },
        /// The account that the seed of a payment link opens in the ledger of `vault`.
        Link { vault: Hex<32>, seed: Hex<32> },
        /// What an anchor says, for the user to compare.
        Anchor { anchor: Hex<{ light::ANCHOR_BYTES }> },
        /// Whether guardians' releases satisfy a recovery formula.
        Recovery(guardian::Recovery),
        /// A payment address of this wallet.
        Address { nonce: json::Num },
        MirrorAddress { nonce: json::Num, vault: Hex<32>, epoch: json::Num, mirrors: usize },
        MirrorPlan(notes::Archive),
        MirrorMemo(notes::MirrorMemo),
        MirrorCapability { vault: Hex<32>, epoch: json::Num, mirrors: usize, index: usize },
        /// The payments to this wallet among `records`.
        Scan { records: Vec<notes::Record>, scope: Hex<32> },
        /// The notes of this wallet in a shielded account.
        BucketCursor { anchor: Hex<{ light::ANCHOR_BYTES }>, address: Hex<32> },
        SyncBuckets { batch: spend::BucketBatch, holdings: Vec<spend::Holding>, scope: Hex<32> },
        NoteScope { of: spend::Shielded, pins: intent::Pins },
        /// Offsets into leaves, spent and records, and the last returned prefix digest.
        SyncRecords { of: spend::Shielded, pins: intent::Pins, from: [usize; 3], prefix: Option<Hex<32>> },
        HoldingsWithScope { of: spend::Shielded, pins: intent::Pins },
        Holdings { of: spend::Shielded, pins: intent::Pins },
        /// A note for the holder of `address`.
        Pay { address: json::Bytes, note: notes::Payment, random: Hex<32> },
        /// The record of the note of `lamports` that this wallet makes for the order with this nullifier. Nothing is signed by it, and an order from another chain names its commitment.
        OrderNote { order: Hex<32>, lamports: json::Num },
        /// The payment links among `letters` that are sealed to this wallet.
        Letters { letters: Vec<naming::Letter> },
        /// The generative pieces among `pieces` that this wallet holds.
        Pieces { pieces: Vec<pieces::Seen> },
        /// What an issuer is given of a blinding factor that this device made. It takes no wallet.
        Hold { blind: Hex<24> },
        /// How a credential stands in its issuer's list.
        Standing { credential: credentials::Credential, tree: credentials::Tree },
        /// In input order, null for each credential that does not verify.
        Standings { credentials: Vec<credentials::Credential>, tree: credentials::Tree },
        /// What a passkey of the site `rp` is asked with ([`open_prf`]). It takes no wallet.
        PrfSalt { rp: String },
        CheckPrfContext { rp: String, salt: Hex<32>, extension_origin: Option<String> },
        /// Where others find a wallet that a passkey opens.
        Directory,
        /// The note that an envelope says, if it was sealed to [`Call::Directory`].
        Discover { envelope: json::Bytes },
        /// The public key that a ticket is asked for under ([`keys::Keys::ticket_owner`]), of a nonce that the page made for that ticket.
        TicketOwner { nonce: Hex<32> },
        /// What the wallet's credentials are sealed under where they are stored. It is for the wallet's own store.
        StoreKey,
        /// The unspent notes of this wallet, and which of them `sets` take.
        Disclosable { of: spend::Shielded, pins: intent::Pins, sets: credentials::Sets },
        /// What a disclosure tells its reader, and then the disclosure, whose proofs the prover makes of the job that is left.
        DiscloseReview { request: Box<disclose::Request>, pins: intent::Pins },
        Disclose { request: Box<disclose::Request>, pins: intent::Pins, shown: Hex<50>, random: Hex<32> },
        /// A reader's check of all of a disclosure but its proofs, which it answers for the prover's `ssq_check`.
        VerifyDisclosure { disclosure: Box<disclose::Disclosure> },
    }
}

fn out(v: impl Json) -> Result<Value, String> {
    Ok(v.write())
}

/// The Ed25519 key of whoever asks.
fn asker(me: Option<Hex<32>>) -> Result<[u8; 32], String> {
    me.map_or_else(|| with_keys(|k| Ok(k.account().public_key.0)), |m| Ok(m.0))
}

fn with_keys<T>(f: impl FnOnce(&Keys) -> Result<T, String>) -> Result<T, String> {
    KEYS.with_borrow(|k| f(k.as_ref().ok_or("The wallet is locked.")?))
}

/// Answer one call.
pub fn call(request: &[u8], blob: &[u8]) -> Result<Value, String> {
    let v = Value::parse(request).ok_or("Not JSON as the wallet writes it.")?;
    match Call::read(&v).map_err(|e| format!("Not a request this wallet knows: {e}."))? {
        Call::Account => with_keys(|k| out(k.account())),
        Call::Review { request, pins } => with_keys(|k| out(intent::review(&request, &pins, &k.account(), k.notes()))),
        Call::Authorize { request, pins, shown, random } => with_keys(|k| k.authorize(&request, &pins, &shown.0, &random.0)),
        Call::ReconstructEscape { pins, account } => out(frozen::reconstruct_escape_from_zoda_stripes(&pins, &account.0, blob)?),
        Call::VerifyLight { anchor } => out(light::verify(&anchor.0, blob)?),
        Call::Anchor { anchor } => out(light::anchor(&anchor.0)?),
        Call::VerifyAccount { anchor, account, me, one_time } => {
            // An account of the wallet's that has gone on to a later key is under none that is named here: whoever has the keys says so ([`Call::HoldsOneTime`]). A page's module has none.
            out(account.verify(&anchor.0, blob, asker(me).ok().as_ref(), one_time.as_ref().map(|k| &k.0))?)
        }
        Call::VerifyBatch { anchor, light } => {
            let (package, data) = blob.split_at_checked(light).ok_or("Not a header with its evidence.")?;
            out(light::verify_published(&anchor.0, package, data)?)
        }
        Call::Places { pins, seq, account } => out(node::places(&pins, seq, account)?),
        Call::ReadReturnSweep { from, call_hash, paid, call, first, before, after } => {
            let r = return_sweep::Returned::read(&from.0, &call_hash.0, paid.0, &call.0, first.0, before.0, after.0, blob)
                .ok_or("InvalidReturnRecords")?;
            // The first amount exits to the L1 recovery key. The second can fund an Update::Shield.
            out(((Hex(r.proceeds.refund_to), json::Num(r.proceeds.amount)),
                r.change.map(|c| (Hex(c.l2_recipient), json::Num(c.amount)))))
        }
        Call::BindReturnSweep { out_mint, min_out, stealth_out_recipient, stealth_refund_recipient, recovery } => {
            let sweep = dsig_solana_wire::bridge_vault::ReturnSweep {
                out_mint: out_mint.0, min_out: min_out.0, stealth_out_recipient: stealth_out_recipient.0,
                stealth_refund_recipient: stealth_refund_recipient.0, recovery: recovery.0,
            };
            out(json::Bytes(sweep.bind(blob).ok_or("InvalidReturnSweep")?))
        }
        Call::ReserveIntent { program, maker, now, timer, max_clock_skew, max_relay_delay } => {
            use dreggference_wire::solana_fill::origin::{RefundRule, RelayBounds};
            let bounds = RelayBounds { max_clock_skew: max_clock_skew.0, max_relay_delay: max_relay_delay.0 };
            let ix = bounds.reserve_instruction(program.0, maker.0, blob, RefundRule::decode(timer.0), now.0)
                .map_err(|e| format!("{e:?}"))?;
            out(json::Bytes(ix.to_vec()))
        }
        Call::Vault => out(node::vault(blob)?),
        Call::VaultV3 { pins, seq } => out(custody::head(&pins, blob, seq)?),
        Call::SealL1 { pins, key, plaintext, random } => out(custody::seal(&pins, blob, &key.0, &plaintext.0, &random.0)?),
        Call::VaultTransaction { pins, custody, me } => out(custody.build(&pins, asker(me)?)?.wire),
        Call::Snapshot { anchor, vault, now, window } => out(light::snapshot(&anchor.0, &vault.0, now.0, window)?),
        Call::SettledVault { anchor, light } => {
            let (package, data) = blob.split_at_checked(light).ok_or("Not a vault with its evidence.")?;
            out(light::settled(&anchor.0, package, data)?)
        }
        Call::Shell { pins, account } => out(node::shell(&account.0, blob, &pins)?),
        Call::Exits { pins, of, to } => out(of.paying(&pins, &to.0)?),
        Call::Whole { of } => out(of.is_whole(blob)?),
        Call::Claimed { pins, of, seq, index } => out(of.is_claimed(&pins, seq.0, index, blob)?),
        Call::Deposit { pins, deposit, me } => out(deposit.transaction(&pins, &asker(me)?, blob)?),
        Call::Claim { pins, claim, me } => out(claim.transaction(&pins, &asker(me)?, blob)?),
        Call::Home { pins, lamports, nonce, me } => out(node::home(&pins, &asker(me)?, lamports, nonce)?),
        Call::SignerKey { me } => out(Hex(intent::KeyDesc::Signer { key: Hex(asker(me)?) }.digest())),
        Call::HoldsOneTime { vault, key, nonce } => with_keys(|k| out(k.one_time_now(&vault.0, &engine::step::short(&key.0), nonce.0).is_some())),
        Call::OneTimeKeyIn { vault } => with_keys(|k| out(Hex(update::key(&*k.one_time(vault.as_ref().map(|v| &v.0))?)))),
        Call::AccountAt { key } => out(Hex(engine::step::account_at(&engine::step::short(&key.0)))),
        Call::Holding { number, me } => out(Hex::<32>(engine::step::wide(&market::holding(&asker(me)?, number.0))[..32].try_into().expect("32 bytes"))),
        Call::HallKey { hall } => out(Hex::<32>(hall.key()?[..32].try_into().expect("32 bytes"))),
        Call::ClaimsKey { of } => out(Hex::<32>(of.key()?[..32].try_into().expect("32 bytes"))),
        Call::ClaimHoldings { of, pins } => with_keys(|k| out(of.holdings(&pins, k.notes())?)),
        Call::VerifyClearing { of } => out(of.check()?),
        Call::Link { vault, seed } => out(update::link(&vault.0, &seed.0)),
        Call::Recovery(r) => out(r.check()?),
        Call::MirrorAddress { nonce, vault, epoch, mirrors } => with_keys(|k| out(k.notes().mirror_address(nonce.0, &vault.0, epoch.0, mirrors)?)),
        Call::MirrorCapability { vault, epoch, mirrors, index } => with_keys(|k| out(k.notes().mirror_capability(&vault.0, epoch.0, mirrors, index)?)),
        Call::MirrorMemo(a) => out(a.seal().ok_or("Invalid JoinSplit recipient or payment.")?),
        Call::MirrorPlan(a) => with_keys(|k| out(k.notes().select(a).ok_or("The payment archive or mirror replies did not verify.")?)),
        Call::Address { nonce } => with_keys(|k| out(k.notes().address(nonce.0))),
        Call::Scan { records, scope } => with_keys(|k| out(k.notes().scan(&records, &scope.0))),
        Call::BucketCursor { anchor, address } => out(spend::bucket_cursor(&anchor, &address)),
        Call::SyncBuckets { batch, holdings, scope } => with_keys(|k| out(batch.checked_holdings(blob, holdings, &scope, k.notes())?)),
        Call::NoteScope { of, pins } => out(Hex(of.scope(&pins)?)),
        Call::SyncRecords { of, pins, from, prefix } => with_keys(|k| out(of.sync_records(&pins, k.notes(), from, prefix)?)),
        Call::HoldingsWithScope { of, pins } => with_keys(|k| out(of.holdings_with_scope(&pins, k.notes())?)),
        Call::Holdings { of, pins } => with_keys(|k| out(of.holdings(&pins, k.notes())?)),
        Call::Pay { address, note, random } => out(notes::pay(&address.0, &note, &random.0)?),
        Call::OrderNote { order, lamports } => with_keys(|k| out(notes::Record::from(update::order_note(k.notes(), &order, lamports.0)?.1))),
        Call::Letters { letters } => with_keys(|k| out(naming::open(k, &letters))),
        Call::Pieces { pieces } => with_keys(|k| out(pieces::held(k.notes(), &pieces))),
        Call::Hold { blind } => out(Hex(credentials::Credential::hold(&blind.0))),
        Call::Standing { credential, tree } => out(credential.standing(&tree)?),
        Call::Standings { credentials, tree } => out(tree.standings(&credentials)),
        Call::CheckPrfContext { rp, salt, extension_origin } => {
            if salt.0 != keys::prf_salt(&rp)? { return Err("Unexpected PRF master salt.".into()); }
            use panzk_passkey::prf_custody::{check_extension_rp_id_hash, check_rp_id_hash};
            match extension_origin {
                Some(origin) => check_extension_rp_id_hash(&rp, &origin, blob),
                None => check_rp_id_hash(&rp, blob),
            }.map_err(|e| format!("{e:?}"))?;
            out(true)
        }
        Call::PrfSalt { rp } => out(Hex(keys::prf_salt(&rp)?)),
        Call::Directory => with_keys(|k| out(k.directory()?)),
        Call::Discover { envelope } => with_keys(|k| out(k.discover(&envelope.0)?)),
        Call::TicketOwner { nonce } => with_keys(|k| out(Hex(k.ticket_owner(&nonce.0).verifying_key().to_bytes()))),
        Call::StoreKey => with_keys(|k| out(Hex(*k.store_key()))),
        Call::Disclosable { of, pins, sets } => with_keys(|k| out(disclose::disclosable(&of, &pins, &sets, k.notes())?)),
        Call::DiscloseReview { request, pins } => with_keys(|k| out(request.review(&pins, k.notes())?)),
        Call::Disclose { request, pins, shown, random } => with_keys(|k| out(k.disclose(&request, &pins, &shown.0, &random.0)?)),
        Call::VerifyDisclosure { disclosure } => out(disclosure.verify()?),
    }
}

/// Take a wallet's seed into memory. The keys of an earlier one are wiped.
pub fn open(seed: &mut [u8; 32]) {
    let keys = Keys::new(seed);
    seed.zeroize();
    KEYS.with_borrow_mut(|k| *k = Some(keys));
}

/// Take what a passkey answered to [`Call::PrfSalt`] into memory, in place of a seed.
pub fn open_prf(prf: &mut [u8; 32], credential: &[u8]) -> Result<(), String> {
    let keys = Keys::derive_from_webauthn_prf(prf, credential);
    prf.zeroize();
    let keys = keys?;
    KEYS.with_borrow_mut(|k| *k = Some(keys));
    Ok(())
}

/// Wipe the keys.
pub fn lock() {
    KEYS.with_borrow_mut(|k| *k = None);
    JOB.set(None);
}

#[cfg(target_arch = "wasm32")]
mod exports {
    use zeroize::Zeroize;

    use super::json::Value;

    /// Room for `n` bytes, which the call that takes them gives back.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    fn take(p: *mut u8, n: usize) -> Box<[u8]> {
        // SAFETY: `p` is of `ssq_alloc(n)` and is given once; the caller is this module's loader.
        unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) }
    }

    /// Give back an answer or a job. It is wiped.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_free(p: *mut u8, n: usize) {
        take(p, n).zeroize();
    }

    /// [`super::take_job`], as `address << 32 | length`; zero when there is none.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_job() -> u64 {
        super::take_job().map_or(0, |j| {
            let n = j.len() as u64;
            (Box::into_raw(Box::<[u8]>::from(&j[..])).cast::<u8>() as u64) << 32 | n
        })
    }

    /// Take the 32-byte seed at `p`, which is wiped.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_open(p: *mut u8) {
        let mut b = take(p, 32);
        super::open((&mut *b).try_into().expect("32 bytes"));
    }

    /// Take the 32 bytes of a passkey at `p`, which are wiped, with the passkey's id after them. Whether it opened a wallet.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_open_prf(p: *mut u8, n: usize) -> u32 {
        let mut b = take(p, n);
        let opened = b.split_first_chunk_mut::<32>().is_some_and(|(prf, id)| super::open_prf(prf, id).is_ok());
        b.zeroize();
        opened.into()
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_lock() {
        super::lock();
    }

    /// The answer to a request and its blob, as `address << 32 | length`.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_call(p: *mut u8, n: usize, blob: *mut u8, blob_n: usize) -> u64 {
        let answer = match super::call(&take(p, n), &take(blob, blob_n)) {
            Ok(v) => ("ok", v),
            Err(e) => ("error", Value::Text(e)),
        };
        let b = Value::Record(vec![(answer.0.into(), answer.1)]).to_string().into_bytes().into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }
}
