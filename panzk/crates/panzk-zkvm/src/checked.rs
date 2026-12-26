// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs that this process has checked.
//!
//! Whether a proof holds is a function of the statement, the program it is about, the terms of the check and the proof's bytes, and of nothing else: no state and no time. So a proof that was good once is
//! good, and [`once`] checks each one time, whoever asks. The key of a check has all that the check reads. What a key does not have, such as whether an account still has the nonce of the statement, is
//! asked of the ledger every time.
//!
//! **Beside the caller.** A thread that others wait for may not have time for a proof that a stranger sent. Within [`deferring`] a proof that nobody has checked is not checked there: what would check it
//! comes back as a [`Job`], and the caller goes on as if the proof were good, so that one pass comes to every proof there is. What it finds is then of no worth: before it keeps, signs or tells anything it asks
//! [`none_waits`], and [`deferring`] has the jobs to give and not what was found. Whoever ran the jobs asks again, and of something whose proofs are all good the second pass puts nothing off. A proof that is no good is checked once as well.
//!
//! Two kinds of proof do not go that way. A registry that remembers what a certificate admits asks with [`once_to_keep`], and takes nothing for good that is not. And a proof that the caller has just made is
//! checked where it is made ([`here`]): each is made with new randomness, so in the next pass there is another one, and it would wait for its check for ever.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Mutex;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, verify_slab_circuit};

use crate::sem_vm::{CondSClkEnvelope, SemHidingPolicy, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof};

/// What a check is of: a digest over everything that it reads.
pub type Key = [u8; 32];

/// Checks that are remembered. Of a proof that is forgotten nothing is lost but the time of checking it again.
const MOST: usize = 1 << 15;
/// Why a proof is not taken that waits for its check.
pub const WAITS: &str = "its proof is still to be checked";

#[derive(Default)]
struct Table {
    of: HashMap<Key, Result<(), String>>,
    order: VecDeque<Key>,
}

static TABLE: Mutex<Option<Table>> = Mutex::new(None);

fn with<R>(f: impl FnOnce(&mut Table) -> R) -> R {
    let mut t = TABLE.lock().unwrap_or_else(|e| e.into_inner());
    f(t.get_or_insert_default())
}

fn known(key: &Key) -> Option<Result<(), String>> {
    with(|t| t.of.get(key).cloned())
}

fn know(key: Key, r: &Result<(), String>) {
    with(|t| {
        if t.of.insert(key, r.clone()).is_none() {
            t.order.push_back(key);
        }
        while t.order.len() > MOST {
            t.order.pop_front().map(|k| t.of.remove(&k));
        }
    });
}

/// A check that was put off.
pub struct Job {
    key: Key,
    run: Box<dyn FnOnce() -> Result<(), String> + Send>,
}

impl std::fmt::Debug for Job {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "a check of {:02x?}", &self.key[..4])
    }
}

impl Job {
    pub fn key(&self) -> &Key {
        &self.key
    }

    /// Check it, on this thread, and have it known.
    pub fn run(self) {
        if known(&self.key).is_none() {
            // A stranger's proof that a check breaks off on is no proof, and no reason for the thread to end.
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(self.run)).unwrap_or_else(|_| Err("its check broke off".into()));
            know(self.key, &r);
        }
    }
}

#[derive(Default)]
struct Pending {
    jobs: Vec<Job>,
    keys: HashSet<Key>,
}

thread_local! {
    static PUT_OFF: RefCell<Option<Pending>> = const { RefCell::new(None) };
}

/// Do `f`, and put off each check in it that nobody has made. What `f` says, where nothing was put off; and else the jobs that make the checks, for what `f` said then took proofs for good that nobody has checked.
pub fn deferring<R>(f: impl FnOnce() -> R) -> Result<R, Vec<Job>> {
    let was = PUT_OFF.replace(Some(Pending::default()));
    let r = f();
    let jobs = PUT_OFF.replace(was).unwrap_or_default().jobs;
    if jobs.is_empty() { Ok(r) } else { Err(jobs) }
}

/// The key of a check: `what` names the check, and `of` is all that it reads.
pub fn key(what: &str, of: &[&[u8]]) -> Key {
    let mut h = blake3::Hasher::new_derive_key("panzk-zkvm 2026-12-24 a proof that was checked");
    for x in [what.as_bytes()].iter().chain(of) {
        h.update(&(x.len() as u64).to_le_bytes()).update(x);
    }
    h.finalize().into()
}

/// What the check with the key `key` comes to, and `None` when it was put off.
fn ask(key: Key, check: impl FnOnce() -> Result<(), String>, later: impl FnOnce() -> Box<dyn FnOnce() -> Result<(), String> + Send>) -> Option<Result<(), String>> {
    if let Some(r) = known(&key) {
        return Some(r);
    }
    let put_off = PUT_OFF.with_borrow_mut(|l| {
        let Some(l) = l else { return false };
        if l.keys.insert(key) {
            l.jobs.push(Job { key, run: later() });
        }
        true
    });
    if put_off {
        return None;
    }
    let r = check();
    know(key, &r);
    Some(r)
}

/// Whether the check with the key `key` passes. `check` makes it here; `later` has its own copy of what it reads. One that is put off passes until it is made ([`pending`]).
pub fn once(key: Key, check: impl FnOnce() -> Result<(), String>, later: impl FnOnce() -> Box<dyn FnOnce() -> Result<(), String> + Send>) -> Result<(), String> {
    ask(key, check, later).unwrap_or(Ok(()))
}

/// [`once`] for a caller that remembers what was shown: `false` when the check was put off, and then there is nothing to remember yet.
pub fn once_to_keep(key: Key, check: impl FnOnce() -> Result<(), String>, later: impl FnOnce() -> Box<dyn FnOnce() -> Result<(), String> + Send>) -> Result<bool, String> {
    ask(key, check, later).map_or(Ok(false), |r| r.map(|()| true))
}

/// Do `f` with its checks made on this thread, also within [`deferring`]: for a proof that the caller made itself.
pub fn here<R>(f: impl FnOnce() -> R) -> R {
    let was = PUT_OFF.take();
    let r = f();
    PUT_OFF.set(was);
    r
}

/// Whether something was put off on this thread since [`deferring`] began. Then nothing that is found may be kept, signed or told: it may be another when the proofs are checked.
pub fn pending() -> bool {
    PUT_OFF.with_borrow(|l| l.as_ref().is_some_and(|l| !l.jobs.is_empty()))
}

/// An error while something waits for its check ([`pending`]).
pub fn none_waits() -> Result<(), String> {
    if pending() { Err(WAITS.into()) } else { Ok(()) }
}

/// Whether this thread puts its checks off.
pub fn is_deferring() -> bool {
    PUT_OFF.with_borrow(Option::is_some)
}

fn words(l: &[u64]) -> Vec<u8> {
    l.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// [`verify_slab_circuit`] for a proof that is checked here and not on a chain.
pub fn slab(circuit: &'static LoadedSlabCircuit, public: &[u64], binding: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
    let check = move |public: &[u64], binding: &[u8], proof: &SlabCircuitProof| verify_slab_circuit(circuit, public, binding, profile, Destination::Offchain, proof).map_err(|e| format!("{e:?}"));
    let key = key("slab", &[circuit.digest50(), &words(public), binding, &[profile.id()], &proof.to_bytes()]);
    once(key, || check(public, binding, proof), || {
        let (public, binding, proof) = (public.to_vec(), binding.to_vec(), proof.clone());
        Box::new(move || check(&public, &binding, &proof))
    })
}

/// [`SemVmProgram::verify`] of a hiding proof that is checked here and not on a chain; `room` is the public room of one that is padded.
pub fn vm(book: &'static SemVmProgram, st: &SemVmStatement, proof: &SemVmZkProof, profile: BinZkProfile, room: Option<&'static CondSClkEnvelope>) -> Result<(), SemVmError> {
    let check = move |st: &SemVmStatement, proof: &SemVmZkProof| {
        let policy = room.map_or_else(|| SemHidingPolicy::new(profile, Destination::Offchain), |r| SemHidingPolicy::oblivious(profile, Destination::Offchain, r));
        book.verify(st, proof, &policy).map_err(|e| format!("{e:?}"))
    };
    let shape = [st.args.len() as u64, st.outs.len() as u64];
    let key = key("vm", &[book.book_digest(), &words(&shape), &st.to_bytes(), &[profile.id()], format!("{room:?}").as_bytes(), &proof.to_bytes()]);
    let r = once(key, || check(st, proof), || {
        let (st, proof) = (st.clone(), proof.clone());
        Box::new(move || check(&st, &proof))
    });
    r.map_err(SemVmError::InvalidStatement)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[test]
    fn deferred_jobs_run_once_in_first_seen_order() {
        let keys: Vec<_> = (0..128u8).map(|i| key("ordered deferred jobs", &[&[i]])).collect();
        let mut made = 0;
        let ran = Arc::new(AtomicUsize::new(0));
        let jobs = deferring(|| {
            for _ in 0..4 {
                for &k in &keys {
                    once(k, || panic!("deferred"), || {
                        made += 1;
                        let ran = ran.clone();
                        Box::new(move || {
                            ran.fetch_add(1, Relaxed);
                            Ok(())
                        })
                    }).unwrap();
                }
            }
            assert!(pending());
        }).unwrap_err();
        assert_eq!((made, ran.load(Relaxed)), (128, 0));
        assert!(jobs.iter().map(Job::key).eq(keys.iter()));
        jobs.into_iter().for_each(Job::run);
        assert_eq!(ran.load(Relaxed), 128);
        assert!(!pending());
    }

    #[test]
    fn a_proof_is_checked_once_and_not_by_whoever_defers() {
        let ran = Arc::new(AtomicUsize::new(0));
        let ask = |name: &str, good: bool| {
            let of = |ran: Arc<AtomicUsize>| move || {
                ran.fetch_add(1, Relaxed);
                if good { Ok(()) } else { Err("no good".to_string()) }
            };
            once(key("a test", &[name.as_bytes()]), of(ran.clone()), || Box::new(of(ran.clone())))
        };
        for (name, good) in [("one", true), ("two", false)] {
            let jobs = deferring(|| assert_eq!((ask(name, good), ask(name, good)), (Ok(()), Ok(())))).unwrap_err();
            assert_eq!((jobs.len(), ran.swap(0, Relaxed)), (1, 0));
            jobs.into_iter().for_each(Job::run);
            assert_eq!(deferring(|| ask(name, good)).unwrap().is_ok(), good);
            assert_eq!((ask(name, good).is_ok(), ran.swap(0, Relaxed)), (good, 1));
        }
        assert!(ask("three", true).is_ok() && ask("three", true).is_ok());
        assert_eq!(ran.swap(0, Relaxed), 1);
        // One pass comes to every proof, and says that it waits.
        let all = || (ask("four", true).and_then(|()| ask("five", false)).and_then(|()| ask("six", true)), none_waits());
        let jobs = deferring(|| assert_eq!(all().1, Err(WAITS.into()))).unwrap_err();
        assert_eq!((jobs.len(), ran.swap(0, Relaxed)), (3, 0));
        jobs.into_iter().for_each(Job::run);
        assert_eq!((deferring(all).unwrap(), ran.swap(0, Relaxed)), ((Err("no good".into()), Ok(())), 3));
        // The caller's own is checked at once, and what is put off beside it still waits. What is to be remembered is not shown until it is.
        let keep = || once_to_keep(key("a test", &[b"eight"]), || Ok(()), || Box::new(|| Ok(())));
        let jobs = deferring(|| assert_eq!((here(|| ask("seven", false)), keep(), pending()), (Err("no good".into()), Ok(false), true))).unwrap_err();
        assert_eq!((jobs.len(), ran.swap(0, Relaxed)), (1, 1));
        jobs.into_iter().for_each(Job::run);
        assert_eq!(deferring(keep).unwrap(), Ok(true));
        // The parts of a key do not run into each other.
        assert_ne!(key("a", &[b"bc", b"d"]), key("a", &[b"b", b"cd"]));
    }
}
