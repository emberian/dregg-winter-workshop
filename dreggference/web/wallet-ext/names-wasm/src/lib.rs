// SPDX-License-Identifier: AGPL-3.0-or-later
//! Handles of a Solana² ledger, in a browser.
//!
//! * [`prove`] signs the record of the job that `wallet.wasm` leaves when its user has approved a name. The job has the name's secret, so it gets an instance of its own.
//! * [`Desk`] looks names up by private queries, against the state of the directory's account, which `wallet.wasm` has checked under a certified header, and keeps what the user calls people.
//!   A fresh private note reader takes a single epoch detection seed in a zeroized binary job.
//!
//! The module imports four calls of a GPU, which take numbers and give numbers (`dreggference/web/webgpu-prover`): what it is given it can send nowhere. A request is JSON beside one blob of bytes, and so is an answer.

mod tree;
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

use oblivious_naming::ledger;
use oblivious_naming::{NamingError, PetnameBook, PetnameError};
use serde::Deserialize;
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

/// The signed record of `job` ([`v2::REGISTER_JOB_TAG`]).
pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    v2::prove_register(job.strip_prefix(v2::REGISTER_JOB_TAG).ok_or("Not a name to register.")?)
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
    /// Take the state of the directory's account, as the caller has checked it under a header, with what the node says that it commits to.
    Root(DirectoryRootInput),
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

/// What the node says of a field is ignored where this does not name it.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct DirectoryRootInput {
    account: String,
    state: String,
    instance: String,
    bound_frame: v2::BoundFrameInput,
}

fn bytes<const N: usize>(what: &str, h: &str) -> Result<[u8; N], String> {
    hex::decode(h).ok().and_then(|b| b.try_into().ok()).ok_or_else(|| format!("{what} is not {N} bytes in hex"))
}

#[derive(Default)]
pub struct Desk {
    v2: v2::Reader,
    notes: Option<oblivious_naming::remote::notes::NoteRead>,
    /// The handle that was looked up last, and who has it.
    found: Option<v2::Seen>,
    book: PetnameBook,
}

type Answer = (Value, Vec<u8>);

impl Desk {
    /// What a look-up has found, with what the user calls them.
    fn told(&mut self, mut v: Value, seen: v2::Seen) -> Result<Value, String> {
        self.found = None;
        let Some((owner, seq)) = seen.owner else {
            // No name ever leaves the directory.
            return match self.book.entries().find(|p| p.pinned_name_key == seen.name_key) {
                Some(p) => Err(format!("You saved this name as “{}”, and the node shows a directory without it.", p.display_petname)),
                None => Ok(v),
            };
        };
        let (petname, warning) = match self.book.verify_and_advance(&seen.name_key, &owner, seq, seen.slot) {
            Ok(p) => (p.map(|p| p.display_petname.clone()), None),
            Err(e) => (None, Some(said_of_pin(&e))),
        };
        (v["petname"], v["warning"]) = (json!(petname), json!(warning));
        self.found = Some(seen);
        Ok(v)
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
            Call::V2(call) => {
                let (v, b) = self.v2.call(call, blob)?;
                Ok((match self.v2.seen.take() {
                    Some(seen) => self.told(v, seen)?,
                    None => v,
                }, b))
            }
            Call::Root(DirectoryRootInput { account, state, instance, bound_frame }) => {
                let lies = "The node's directory of names is not the ledger's.";
                let state = bytes::<32>("the state", &state)?;
                if bytes::<32>("the account", &account)? != ledger::ACCOUNT || bound_frame.verify_frame(&state).is_err() {
                    return Err(lies.into());
                }
                self.v2.set_bound(ledger::scope(&bytes("the instance", &instance)?), state);
                none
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
                let (owner, seq) = r.owner.ok_or("Look the name up first.")?;
                self.book.pin_petname(&petname, owner, r.name_key, Some(r.handle.clone()), seq).map_err(|e| said_of_pin(&e))?;
                self.pins()
            }
            Call::Repin { petname } => {
                let r = self.found.as_ref().ok_or("Look the name up first.")?;
                let same = self.book.get_by_petname(&petname).ok().flatten().is_some_and(|p| p.pinned_name_key == r.name_key);
                if !same {
                    return Err("You saved another name under that.".into());
                }
                let (owner, seq) = r.owner.ok_or("Look the name up first.")?;
                self.book.confirm_owner_rotation(&petname, owner, seq).map_err(|e| said_of_pin(&e))?;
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
