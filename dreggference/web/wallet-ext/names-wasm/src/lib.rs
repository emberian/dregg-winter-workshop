// SPDX-License-Identifier: AGPL-3.0-or-later
//! Handles of a Solana² ledger, in a browser.
//!
//! * [`prove`] makes a registration of the job that `wallet.wasm` leaves when its user has approved a name. The job has the name's secret, so it gets an instance of its own.
//! * [`Desk`] looks names up, by the whole directory or by private queries, against the state of the directory's account, which `wallet.wasm` has checked under a
//!   certified header. A fresh private note reader takes a single epoch detection seed in a zeroized binary job.
//!
//! The module imports four calls of a GPU, which take numbers and give numbers (`dreggference/web/webgpu-prover`): what it is given it can send nowhere. A request is JSON beside one blob of bytes, and so is an answer.

mod v2;
mod mirror;
use hex as codec;

// The same payment and archive implementation as the signer and node.
mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}
#[allow(dead_code)]
mod mirror_engine {
    pub type Digest = [u8;50];
    pub type Key = Digest;
    pub type Asset = u64;
    pub const NATIVE: Asset = 0;
    pub mod step { pub type Root = [u64;4]; }
    pub use super::shielded_note;
}
use mirror_engine::{Asset, Digest, Key, NATIVE, step};
#[allow(dead_code)]
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_note.rs"]
pub mod shielded_note;

use dsig_binfield::BinZkProfile;
use oblivious_naming::job::Job;
use oblivious_naming::ledger;
use oblivious_naming::remote::{Halfway, Pending, Reader, Tables};
use oblivious_naming::{
    DirectoryRoot, NamingError, ObliviousLookupResult, PetnameBook, PetnameError, ResolvedNameRecord, WholeDirectory, ZeroRevealProofBackend, ZeroRevealTx, mail,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[cfg(target_arch = "wasm32")]
#[path = "../../../webgpu-prover/wasm/src/device.rs"]
mod device;

#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

/// The transaction of `job`, checked as a member of the committee checks it: `ZeroRevealTx::to_bytes`,
/// or a signed directory v2 registration/update JSON payload when `job` begins with [`v2::REGISTER_JOB_TAG`].
pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    if let Some(body) = job.strip_prefix(v2::REGISTER_JOB_TAG) {
        return v2::prove_register(body);
    }
    let job = Job::from_bytes(job).ok_or("Not a name to register.")?;
    let by = ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128);
    let tx = ZeroRevealTx::of_job(&job, by).map_err(|e| format!("The name was not proved: {}.", said(&e)))?;
    oblivious_naming::verify_zero_reveal_action(&tx.statement, &tx.proof, &[by]).map_err(|_| "The proof does not check. Nothing was sent.")?;
    Ok(tx.to_bytes())
}

/// What went wrong, for whoever typed the name.
fn said(e: &NamingError) -> String {
    match e {
        NamingError::InvalidCanonicalName(_) => "a name has 3 to 63 of a to z, 0 to 9 and -, and no - at either end".into(),
        NamingError::LyingMirror(_) | NamingError::PirSketchRejected(_) | NamingError::PirDecodeFailed(_) => "the node's answer does not check against the ledger".into(),
        NamingError::AeadAuthFailed | NamingError::MalformedRecord(_) | NamingError::InvalidMlKemKey(_) => "the name is taken, and its owner left no record that reads".into(),
        e => format!("{e:?}"),
    }
}

fn said_of_pin(e: &PetnameError) -> String {
    match e {
        PetnameError::EmptyPetname => "Write what you call them.".into(),
        PetnameError::ForbiddenControlOrBidiChar(_) => "That has a character nobody can see.".into(),
        PetnameError::ConfusableSkeletonCollision { existing, .. } => format!("That looks like “{existing}”, whom you have already."),
        PetnameError::DuplicateOwnerAuthRoot { existing_petname } | PetnameError::DuplicatePinnedNameKey { existing_petname } => {
            format!("You have them already, as “{existing_petname}”.")
        }
        PetnameError::PinnedOwnerMismatch { petname, .. } => format!("This name has another owner than when you saved it as “{petname}”."),
        PetnameError::RecordSequenceRollback { petname, .. } | PetnameError::EpochRollback { petname, .. } => {
            format!("The node shows an older state of “{petname}” than you have seen.")
        }
        e => format!("{e:?}"),
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
enum Call {
    V2(v2::Call),
    Mirror(Value),
    NoteRead { pin: String, random: String, width: usize, picks: [usize; oblivious_naming::remote::notes::READS] },
    NoteFinish,
    /// Take the directory's root: `state` is the state of the ledger's account `account`, as the caller has checked it under a header, and beside the root it is of the letters'
    /// chain and number, of the studio's commitment and of the digest of the doors that take a credential.
    Root(DirectoryRootInput),
    /// Take all of the directory in: the blob.
    Whole,
    /// Look a name up in it.
    Find { name: String },
    /// Take the tables in for private queries: the blob.
    Tables,
    /// Make keys for them, of 32 random bytes; the answer's blob goes to `/names/key`.
    Keys { random: String },
    /// Begin a look-up; the answer's blob is the first query.
    Ask { name: String },
    /// The first reply is the blob, and the answer's the second query.
    Record,
    /// The second reply is the blob.
    Finish,
    /// Whether the keys are good for another look-up, and whether it is only that they made all they may.
    Good,
    Spent,
    /// Seal a payment link to a payment address.
    Seal { to: String, seed: String, random: String },
    // --- The book ---
    /// Read the book: the blob, empty for a new one, and its digest.
    Book { digest: Option<String> },
    /// Keep the name that was last found under `petname`.
    Pin { petname: String },
    /// The user has made sure of the new owner of the name that was last found.
    Repin { petname: String },
    Unpin { petname: String },
    Pins,
}

/// Node-supplied directory root pointers verified against the certified ledger account.
/// Unknown future node fields (such as `proofMode` or extra metadata) are ignored, while
/// every required field remains strictly checked.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct DirectoryRootInput {
    root: String,
    letters_chain: String,
    letters: String,
    studio: String,
    doors: String,
    account: String,
    state: String,
    instance: String,
    #[serde(default)]
    bound_frame: Option<v2::BoundFrameInput>,
}

/// What a name says.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Found {
    name: String,
    /// The account on the ledger, the address on Solana, and the payment address.
    account: Option<String>,
    solana: Option<String>,
    payment: Option<String>,
    owner: String,
    changes: String,
    /// What the user calls them, and what is wrong with the pin if anything is.
    petname: Option<String>,
    warning: Option<String>,
}

fn bytes<const N: usize>(what: &str, h: &str) -> Result<[u8; N], String> {
    hex::decode(h).ok().and_then(|b| b.try_into().ok()).ok_or_else(|| format!("{what} is not {N} bytes in hex"))
}

enum Asking {
    First(Pending),
    Second(Halfway),
}

#[derive(Default)]
pub struct Desk {
    v2: v2::Reader,
    notes: Option<oblivious_naming::remote::notes::NoteRead>,
    root: Option<DirectoryRoot>,
    whole: Option<WholeDirectory>,
    tables: Option<Tables>,
    reader: Option<Reader>,
    asking: Option<Asking>,
    found: Option<ResolvedNameRecord>,
    book: PetnameBook,
}

type Answer = (Value, Vec<u8>);

impl Desk {
    fn here(&self) -> Result<&DirectoryRoot, String> {
        self.root.as_ref().ok_or_else(|| "There is no directory yet.".into())
    }

    fn told(&mut self, r: Result<ObliviousLookupResult, NamingError>) -> Result<Answer, String> {
        self.found = None;
        match r {
            // No name ever leaves the directory.
            Ok(ObliviousLookupResult::NotFound(gap)) => match self.book.entries().find(|p| p.pinned_name_key == gap.name_key) {
                Some(p) => Err(format!("You saved this name as “{}”, and the node shows a directory without it.", p.display_petname)),
                None => Ok((Value::Null, vec![])),
            },
            Ok(ObliviousLookupResult::Found(r)) => {
                let epoch = self.here()?.epoch;
                let (petname, warning) = match self.book.verify_resolved_and_advance(&r.canonical_name, &r, epoch) {
                    Ok(p) => (p.map(|p| p.display_petname.clone()), None),
                    Err(e) => (None, Some(said_of_pin(&e))),
                };
                let e = r.record.solana2;
                let found = Found {
                    name: r.canonical_name.clone(),
                    account: e.map(|e| hex::encode(e.account)),
                    solana: e.map(|e| hex::encode(e.solana)),
                    payment: r.record.payment_address().map(|a| hex::encode(a.0)),
                    owner: hex::encode(r.owner_auth_root),
                    changes: r.record.record_seq.to_string(),
                    petname,
                    warning,
                };
                self.found = Some(r);
                Ok((json!(found), vec![]))
            }
            Err(e) => Err(said(&e)),
        }
    }

    fn pins(&self) -> Result<Answer, String> {
        let (snapshot, digest) = self.book.snapshot().map_err(|e| e.to_string())?;
        let l: Vec<Value> = self.book.entries().map(|p| json!({ "petname": p.display_petname, "name": p.canonical_name_hint, "owner": hex::encode(p.owner_auth_root) })).collect();
        Ok((json!({ "pins": l, "digest": hex::encode(digest) }), snapshot))
    }

    pub fn call(&mut self, request: &[u8], blob: &[u8]) -> Result<Answer, String> {
        let none = Ok((Value::Null, vec![]));
        match serde_json::from_slice(request).map_err(|e| format!("Not a request: {e}"))? {
            Call::Mirror(action) => mirror::dispatch(&action, blob).ok_or_else(|| "Invalid private payment or archive.".to_string()),
            Call::NoteRead { pin, random, width, picks } => {
                self.notes = None;
                if !(1..=4096).contains(&width) || blob.len() % width != 0 || blob.len() > 64 << 20 {
                    return Err("Invalid payment table.".into());
                }
                let rows = blob.chunks_exact(width).map(<[u8]>::to_vec).collect::<Vec<_>>();
                let (q, pending) = oblivious_naming::remote::notes::NoteRead::ask(
                    &bytes("snapshot", &pin)?, &rows, &picks, &bytes("randomness", &random)?,
                ).map_err(|e| said(&e))?;
                self.notes = Some(pending);
                Ok((Value::Null, q))
            }
            Call::NoteFinish => {
                let read = self.notes.take().ok_or("No private read is pending.")?;
                Ok((Value::Null, read.finish(blob).map_err(|e| said(&e))?.concat()))
            }
            Call::V2(call) => self.v2.call(call, blob),
            Call::Root(DirectoryRootInput { root, letters_chain, letters, studio, doors, account, state, instance, bound_frame }) => {
                let lies = "The node's directory of names is not the ledger's.";
                let scope = ledger::scope(&bytes("the instance", &instance)?);
                if bytes::<32>("the account", &account)? != ledger::ACCOUNT {
                    return Err(lies.into());
                }
                let state_bytes = bytes::<32>("the state", &state)?;
                if let Some(bf) = bound_frame {
                    bf.verify_frame(&state_bytes).map_err(|_| lies)?;
                    // W1(b): on a bound network `root` / `letters_chain` are not in the account's
                    // commitment; clear any legacy root so `/names/whole` and v1 PIR cannot run.
                    (self.root, self.whole, self.tables, self.asking) = (None, None, None, None);
                    self.v2.set_bound(scope, state_bytes);
                    return Ok((json!({ "epoch": "0", "root": hex::encode(state_bytes), "bound": true, "whole": false, "tables": false }), vec![]));
                }
                self.v2.clear_bound();
                let r = hex::decode(root).ok().and_then(|b| DirectoryRoot::from_bytes(&b)).filter(|r| r.depth == ledger::DEPTH).ok_or(lies)?;
                if r.directory_scope != scope {
                    return Err("The directory is another ledger's.".into());
                }
                let sent = letters.parse::<u64>().map_err(|_| lies)?;
                let names = ledger::names(&r, &bytes("the letters' chain", &letters_chain)?, sent);
                let of = ledger::state(&names, &bytes("the studio's commitment", &studio)?, &bytes("the doors' digest", &doors)?);
                if state_bytes != of {
                    return Err(lies.into());
                }
                // A header that was certified long ago is certified still.
                if self.root.is_some_and(|was| was.directory_scope == r.directory_scope && was.epoch > r.epoch) {
                    return Err("The node shows an older directory of names than it did before.".into());
                }
                if self.root != Some(r) {
                    (self.root, self.whole, self.tables, self.asking) = (Some(r), None, None, None);
                }
                Ok((json!({ "epoch": r.epoch.to_string(), "root": hex::encode(r.root_digest), "whole": self.whole.is_some(), "tables": self.tables.is_some() }), vec![]))
            }
            Call::Whole => {
                self.whole = Some(WholeDirectory::read(blob, self.here()?).map_err(|e| said(&e))?);
                none
            }
            Call::Find { name } => {
                let r = self.whole.as_ref().ok_or("There is no directory yet.")?.lookup(&name);
                self.told(r)
            }
            Call::Tables => {
                self.tables = Some(Tables::from_bytes(blob, self.here()?).map_err(|e| said(&e))?);
                none
            }
            Call::Keys { random } => {
                let r = Reader::new(&self.here()?.directory_scope, &bytes("the randomness", &random)?).map_err(|e| said(&e))?;
                let key = r.key();
                self.reader = Some(r);
                Ok((Value::Null, key))
            }
            Call::Good => Ok((json!(self.reader.as_ref().is_some_and(Reader::is_good)), vec![])),
            Call::Spent => Ok((json!(self.reader.as_ref().is_some_and(Reader::is_spent)), vec![])),
            Call::Ask { name } => {
                let (Some(r), Some(t)) = (self.reader.as_mut(), self.tables.as_ref()) else { return Err("There are no tables yet.".into()) };
                let (q, p) = r.begin(t, &name).map_err(|e| said(&e))?;
                self.asking = Some(Asking::First(p));
                Ok((Value::Null, q))
            }
            Call::Record => {
                let (Some(r), Some(t), Some(Asking::First(p))) = (self.reader.as_mut(), self.tables.as_ref(), self.asking.take()) else { return Err("Nothing was asked.".into()) };
                let (q, h) = r.record(t, p, blob).map_err(|e| said(&e))?;
                self.asking = Some(Asking::Second(h));
                Ok((Value::Null, q))
            }
            Call::Finish => {
                let (Some(r), Some(t), Some(Asking::Second(h))) = (self.reader.as_mut(), self.tables.as_ref(), self.asking.take()) else { return Err("Nothing was asked.".into()) };
                let found = r.finish(t, h, blob);
                self.told(found)
            }
            Call::Seal { to, seed, random } => {
                let to = oblivious_naming::PaymentAddress(hex::decode(to).ok().and_then(|b| b.try_into().ok()).ok_or("Not a payment address.")?);
                Ok((Value::Null, mail::seal(&to, &bytes("the seed", &seed)?, &bytes("the randomness", &random)?)?))
            }
            Call::Book { digest } => {
                self.book = match digest {
                    None => PetnameBook::new(),
                    Some(d) => PetnameBook::restore(blob, bytes("the digest", &d)?).map_err(|_| "The names you saved do not read.")?,
                };
                self.pins()
            }
            Call::Pin { petname } => {
                let r = self.found.as_ref().ok_or("Look the name up first.")?;
                self.book.pin_from_resolved(&petname, r).map_err(|e| said_of_pin(&e))?;
                self.pins()
            }
            Call::Repin { petname } => {
                let r = self.found.as_ref().ok_or("Look the name up first.")?;
                let same = self.book.get_by_petname(&petname).ok().flatten().is_some_and(|p| p.pinned_name_key == r.name_key);
                if !same {
                    return Err("You saved another name under that.".into());
                }
                self.book.confirm_owner_rotation(&petname, r.owner_auth_root, r.record.record_seq).map_err(|e| said_of_pin(&e))?;
                self.pins()
            }
            Call::Unpin { petname } => {
                self.book.unpin(&petname).map_err(|e| said_of_pin(&e))?;
                self.pins()
            }
            Call::Pins => self.pins(),
        }
    }
}

#[cfg(target_arch = "wasm32")]
mod exports {
    use std::cell::RefCell;

    use super::Desk;

    thread_local!(static DESK: RefCell<Desk> = RefCell::default());

    fn take(p: *mut u8, n: usize) -> Box<[u8]> {
        // SAFETY: `p` is of `ssq_alloc(n)` and is given once; the caller is this module's loader.
        unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) }
    }

    fn give(b: Vec<u8>) -> u64 {
        let b = b.into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }

    /// Room for `n` bytes, which the call that takes them gives back.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_free(p: *mut u8, n: usize) {
        drop(take(p, n));
    }

    /// Prove the job at `p`, which is wiped: a byte, zero for a transaction, and then the transaction or why there is none.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_prove(p: *mut u8, n: usize) -> u64 {
        let mut job = take(p, n);
        let answer = super::device::public_on_gpu(|| super::prove(&job));
        zeroize::Zeroize::zeroize(&mut job);
        give(match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        })
    }

    /// The answer to a request and its blob: the length of the JSON in four bytes, the JSON, and the answer's blob.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_call(p: *mut u8, n: usize, blob: *mut u8, blob_n: usize) -> u64 {
        let request = zeroize::Zeroizing::new(take(p, n));
        let blob = zeroize::Zeroizing::new(take(blob, blob_n));
        let (v, b) = match DESK.with_borrow_mut(|d| d.call(&request, &blob)) {
            Ok((v, b)) => (serde_json::json!({ "ok": v }), b),
            Err(e) => (serde_json::json!({ "error": e }), vec![]),
        };
        let v = v.to_string().into_bytes();
        give([&(v.len() as u32).to_le_bytes()[..], &v, &b].concat())
    }
}
