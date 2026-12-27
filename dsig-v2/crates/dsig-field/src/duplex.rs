//! The word duplex transcript of the binary proof system (`notes/wire.md` 2.1): a duplex over
//! `Keccak-p[1600, 12]` at capacity 512 in 64-bit words, with no labels and no lengths.
//!
//! A call xors at most [`DUPLEX_BLOCK`] message words into state words `0..k`, the pad byte
//! [`DOMAIN_DUPLEX`] into word `k` and `0x80` into the top byte of word 16, permutes, and exposes
//! the [`DUPLEX_RATE`] rate words. The block a call permutes is `bytes(sigma) | D | 0.. | 0x80`,
//! which is how `TurboSHAKE256` pads a last block of `8k <= 128` bytes, so with `B_j` the padded
//! block of call `j` the output of call `i` is the first 136 bytes of
//! `TurboSHAKE256(B_0 | ... | B_(i-1) | bytes(sigma_i), DOMAIN_DUPLEX)`.
//!
//! What is absorbed, and how much, is fixed by the protocol's schedule (wire.md 2.5): a
//! `GF(2^64)` element is one word, a `GF(2^320)` element five (`c0` first), a digest six, a count
//! one. A turn of `W >= 1` absorbed and `D >= 1` drawn words costs `ceil(W / 16) + ceil(D / 17) - 1`
//! permutations. The byte-framed [`crate::Transcript`] stays for the prime-field systems.

use crate::keccak::{DOMAIN_DUPLEX, Digest48, State, keccak_p12};
#[cfg(feature = "std")]
use crate::keccak::keccak_p12_batch;
#[cfg(feature = "std")]
use crate::par;

/// Message words a call takes: one word of every block is left to the padding.
pub const DUPLEX_BLOCK: usize = 16;
/// Words a call exposes (the rate, 136 bytes).
pub const DUPLEX_RATE: usize = 17;

const PAD_TOP: u64 = 0x80 << 56;

#[derive(Clone)]
pub struct Duplex {
    state: State,
    pending: [u64; DUPLEX_BLOCK],
    len: usize,
    squeezing: bool,
    pos: usize,
}

impl Default for Duplex {
    fn default() -> Self {
        Self::new()
    }
}

/// `call(sigma)` on `state`: xor the words, the pad byte after them and `0x80` at byte 135, permute.
#[inline(always)]
fn call(state: &mut State, sigma: &[u64]) {
    debug_assert!(sigma.len() <= DUPLEX_BLOCK);
    for (s, w) in state.iter_mut().zip(sigma) {
        *s ^= w;
    }
    state[sigma.len()] ^= DOMAIN_DUPLEX as u64;
    state[DUPLEX_BLOCK] ^= PAD_TOP;
    keccak_p12(state);
}

#[inline(always)]
fn call_traced(state: &mut State, sigma: &[u64], is_squeeze: bool) {
    #[cfg(feature = "std")]
    let was_zero = ACTIVE_DUPLEX_TAP.with(|slot| slot.borrow().is_some() && *state == [0u64; 25]);
    call(state, sigma);
    #[cfg(feature = "std")]
    ACTIVE_DUPLEX_TAP.with(|slot| {
        if let Some(tap) = slot.borrow_mut().as_mut() {
            tap.absorbed.extend_from_slice(sigma);
            if is_squeeze {
                tap.squeezed.push(state[..DUPLEX_RATE].try_into().unwrap());
            }
            tap.calls.push(DuplexCallRecord {
                reset: was_zero,
                is_squeeze,
                blk_len: sigma.len(),
                post_state: *state,
            });
        }
    });
    #[cfg(not(feature = "std"))]
    let _ = is_squeeze;
}

/// The mask of the low `bits` bits (`bits <= 64`).
#[inline(always)]
fn low_mask(bits: u32) -> u64 {
    assert!(bits <= 64, "grinding above 64 bits");
    if bits == 0 { 0 } else { u64::MAX >> (64 - bits) }
}

/// Explicit hardware accelerator for [`Duplex::find_pow_nonce`] and the grind of a Keccak-256 chain
/// (zero silent CPU fallback when active inside [`with_pow_accelerator`]).
#[cfg(feature = "std")]
pub trait PowGrindAccelerator {
    /// Return the exact smallest `u64` nonce `n` such that XORing `n` into `base[nonce_word]` and
    /// applying `Keccak-p[1600, rounds]` (12 for the duplex, 24 for Keccak-256) produces
    /// `state[0] & low_mask(bits) == 0`. `base` is padded, except at `nonce_word == 16`, where the
    /// nonce completes a rate block: the block of Keccak-256's padding alone (`0x01` in word 0, the
    /// top bit of word 16) and a second permutation then follow the first.
    fn find_pow_nonce(&self, base: &State, nonce_word: usize, rounds: usize, bits: u32) -> u64;
}

/// [`PowGrindAccelerator::find_pow_nonce`] on the accelerator attached to this thread, if one is.
#[cfg(feature = "std")]
pub fn accelerated_pow_nonce(base: &State, nonce_word: usize, rounds: usize, bits: u32) -> Option<u64> {
    let accel = ACTIVE_POW_ACCEL.with(|slot| slot.borrow().clone())?;
    Some(accel.find_pow_nonce(base, nonce_word, rounds, bits))
}

#[cfg(feature = "std")]
std::thread_local! {
    static ACTIVE_POW_ACCEL: core::cell::RefCell<Option<std::rc::Rc<dyn PowGrindAccelerator>>> =
        const { core::cell::RefCell::new(None) };
}

/// Run `f` with `accel` attached as the thread-local [`PowGrindAccelerator`] for
/// [`Duplex::find_pow_nonce`] (whenever `workers_override` is `None`).
#[cfg(feature = "std")]
pub fn with_pow_accelerator<R>(accel: std::rc::Rc<dyn PowGrindAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<std::rc::Rc<dyn PowGrindAccelerator>>);
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            ACTIVE_POW_ACCEL.with(|slot| *slot.borrow_mut() = prev);
        }
    }
    let prev = ACTIVE_POW_ACCEL.with(|slot| slot.borrow_mut().replace(accel));
    let _guard = Guard(prev);
    f()
}

/// Recorded `0x30` word-duplex permutation call for single-source in-circuit transcript replay.
#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DuplexCallRecord {
    pub reset: bool,
    pub is_squeeze: bool,
    pub blk_len: usize,
    pub post_state: State,
}

/// Active `0x30` word-duplex tap capturing exact absorbed words, squeezed rate blocks, and call
/// boundaries across [`Duplex::absorb`], [`Duplex::draw`], and [`Duplex::align`].
#[cfg(feature = "std")]
#[derive(Clone, Debug, Default)]
pub struct DuplexTap {
    pub calls: std::vec::Vec<DuplexCallRecord>,
    pub absorbed: std::vec::Vec<u64>,
    pub squeezed: std::vec::Vec<[u64; DUPLEX_RATE]>,
}

#[cfg(feature = "std")]
std::thread_local! {
    static ACTIVE_DUPLEX_TAP: core::cell::RefCell<Option<DuplexTap>> =
        const { core::cell::RefCell::new(None) };
}

/// Swap the recorder for one dynamic scope. Only the guard restores the
/// caller's recorder, on both normal return and unwinding.
#[cfg(feature = "std")]
fn scoped_tap<R>(tap: Option<DuplexTap>, f: impl FnOnce() -> R) -> (R, Option<DuplexTap>) {
    struct Guard(Option<DuplexTap>);
    impl Drop for Guard {
        fn drop(&mut self) {
            ACTIVE_DUPLEX_TAP.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _guard = Guard(ACTIVE_DUPLEX_TAP.with(|slot| slot.replace(tap)));
    let res = f();
    (res, ACTIVE_DUPLEX_TAP.with(|slot| slot.take()))
}

/// Record calls on this thread, excluding nested recordings and paused scopes.
#[cfg(feature = "std")]
pub fn with_duplex_tap<R>(f: impl FnOnce() -> R) -> (R, DuplexTap) {
    let (res, tap) = scoped_tap(Some(DuplexTap::default()), f);
    (res, tap.expect("recording scope lost its tap"))
}

/// Run a host-only transcript suffix without storing its permutation trace.
#[cfg(feature = "std")]
pub fn without_duplex_tap<R>(f: impl FnOnce() -> R) -> R {
    scoped_tap(None, f).0
}

/// Put `tap` in this thread's recorder slot and return what was there. A transcript that
/// continues on another thread (a GPU service running one prover's opening) carries the
/// recorder with it: take it out here, install it there, and bring it back the same way.
#[cfg(feature = "std")]
pub fn swap_duplex_tap(tap: Option<DuplexTap>) -> Option<DuplexTap> {
    ACTIVE_DUPLEX_TAP.with(|slot| slot.replace(tap))
}

/// Snapshot `(flushed_absorbed_words, squeeze_blocks, total_calls)` on the active thread-local [`DuplexTap`].
#[cfg(feature = "std")]
pub fn duplex_tap_cursor() -> (usize, usize, usize) {
    ACTIVE_DUPLEX_TAP.with(|slot| {
        slot.borrow()
            .as_ref()
            .map_or((0, 0, 0), |t| (t.absorbed.len(), t.squeezed.len(), t.calls.len()))
    })
}

impl Duplex {
    /// The zero state, absorbing, nothing pending.
    pub const fn new() -> Self {
        Self { state: [0; 25], pending: [0; DUPLEX_BLOCK], len: 0, squeezing: false, pos: 0 }
    }

    /// Absorb one word. After a draw, the unread words of the last call are dropped.
    #[inline]
    pub fn absorb(&mut self, w: u64) {
        if self.squeezing {
            self.squeezing = false;
            self.len = 0;
        }
        if self.len == DUPLEX_BLOCK {
            call_traced(&mut self.state, &self.pending, false);
            self.len = 0;
        }
        self.pending[self.len] = w;
        self.len += 1;
    }

    /// Draw one word: the next rate word of the last call, closing the pending block first.
    #[inline]
    pub fn draw(&mut self) -> u64 {
        if !self.squeezing {
            call_traced(&mut self.state, &self.pending[..self.len], true);
            self.len = 0;
            self.squeezing = true;
            self.pos = 0;
        } else if self.pos == DUPLEX_RATE {
            call_traced(&mut self.state, &[], true);
            self.pos = 0;
        }
        let w = self.state[self.pos];
        self.pos += 1;
        w
    }

    /// Close the pending block (wire.md 2.3, the rule for an opening inside a proof): if words are
    /// pending, permute them as a call; unread output of a draw is dropped. Afterwards the duplex
    /// is absorbing with nothing pending, so [`Self::state`] is all a program needs to resume it
    /// ([`Self::from_aligned_state`]). At most one permutation; none at a block boundary or after
    /// a draw.
    pub fn align(&mut self) {
        if !self.squeezing && self.len > 0 {
            call_traced(&mut self.state, &self.pending[..self.len], false);
        }
        self.squeezing = false;
        self.len = 0;
        self.pos = 0;
    }

    /// Number of un-flushed absorbed words currently pending in `self`.
    #[inline]
    pub const fn pending_len(&self) -> usize {
        if self.squeezing { 0 } else { self.len }
    }

    /// Current word cursor within the active 17-word squeeze block (`None` when absorbing).
    #[inline]
    pub const fn squeeze_pos(&self) -> Option<usize> {
        if self.squeezing { Some(self.pos) } else { None }
    }

    /// Whether the duplex is absorbing with nothing pending (as after [`Self::align`]).
    pub fn is_aligned(&self) -> bool {
        !self.squeezing && self.len == 0
    }

    /// The 25 state words.
    pub fn state(&self) -> &State {
        &self.state
    }

    /// The words a device running the same duplex starts from (`dsig_vulkan`'s device-driven
    /// sum-check rounds): the 25 state words, the 16 pending words, the pending length, whether it
    /// is squeezing (0 or 1) and the squeeze position.
    pub fn export(&self) -> [u64; 44] {
        let mut out = [0u64; 44];
        out[..25].copy_from_slice(&self.state);
        out[25..41].copy_from_slice(&self.pending);
        out[41] = self.len as u64;
        out[42] = u64::from(self.squeezing);
        out[43] = self.pos as u64;
        out
    }

    /// The duplex [`Self::export`] wrote: any duplex, aligned or not, handed over whole. `None`
    /// when the pending length or the squeeze position is out of range.
    pub fn import(words: &[u64; 44]) -> Option<Self> {
        let (len, pos) = (usize::try_from(words[41]).ok()?, usize::try_from(words[43]).ok()?);
        if len > DUPLEX_BLOCK || pos > DUPLEX_RATE || words[42] > 1 {
            return None;
        }
        Some(Self {
            state: words[..25].try_into().unwrap(),
            pending: words[25..41].try_into().unwrap(),
            len,
            squeezing: words[42] == 1,
            pos,
        })
    }

    /// The duplex at `state`, absorbing, nothing pending: the duplex an aligned one hands over.
    pub const fn from_aligned_state(state: State) -> Self {
        Self { state, pending: [0; DUPLEX_BLOCK], len: 0, squeezing: false, pos: 0 }
    }

    /// Absorb words in order.
    #[cfg(target_arch = "wasm32")]
    pub fn absorb_words(&mut self, words: &[u64]) {
        for &w in words {
            self.absorb(w);
        }
    }

    /// Absorb a `GF(2^320)` element as its five limbs, `c0` first (an `Ext5` as its five
    /// canonical limbs).
    pub fn absorb_ext_words(&mut self, limbs: &[u64; 5]) {
        self.absorb_words(limbs);
    }

    /// Absorb a 48-byte digest as six little-endian words.
    pub fn absorb_digest48(&mut self, digest: &Digest48) {
        for chunk in digest.chunks_exact(8) {
            self.absorb(u64::from_le_bytes(chunk.try_into().unwrap()));
        }
    }

    /// Absorb a byte string: one word holding its length in bytes, then the bytes as
    /// little-endian words, the last one padded with zeros.
    pub fn absorb_bytes(&mut self, bytes: &[u8]) {
        self.absorb(bytes.len() as u64);
        for chunk in bytes.chunks(8) {
            let mut w = [0u8; 8];
            w[..chunk.len()].copy_from_slice(chunk);
            self.absorb(u64::from_le_bytes(w));
        }
    }

    /// Draw `K` words.
    #[cfg(target_arch = "wasm32")]
    pub fn draw_words<const K: usize>(&mut self) -> [u64; K] {
        core::array::from_fn(|_| self.draw())
    }

    /// Draw a `GF(2^320)` challenge as its five limbs, `c0` first.
    pub fn draw_ext_words(&mut self) -> [u64; 5] {
        self.draw_words()
    }

    /// The low `bits` bits of one drawn word (a query index).
    pub fn draw_index(&mut self, bits: u32) -> u64 {
        self.draw() & low_mask(bits)
    }

    /// Grinding (wire.md 2.4): absorb `nonce` as one word and draw the grinding word; whether its
    /// low `bits` bits are zero. The transcript moves on either way, so the query indices are the
    /// words drawn after this.
    pub fn check_pow(&mut self, nonce: u64, bits: u32) -> bool {
        self.absorb(nonce);
        self.draw() & low_mask(bits) == 0
    }

    /// The state a grinding trial permutes, with the nonce word left zero, and the nonce's word
    /// index: the pending block after `absorb(nonce)` with the nonce in its last word, padded.
    pub fn pow_base(&self) -> (State, usize) {
        let mut state = self.state;
        let (pending, k): (&[u64], usize) = if self.squeezing {
            (&[], 0)
        } else if self.len == DUPLEX_BLOCK {
            call(&mut state, &self.pending);
            (&[], 0)
        } else {
            (&self.pending[..self.len], self.len)
        };
        for (s, w) in state.iter_mut().zip(pending) {
            *s ^= w;
        }
        state[k + 1] ^= DOMAIN_DUPLEX as u64;
        state[DUPLEX_BLOCK] ^= PAD_TOP;
        (state, k)
    }

    /// The smallest nonce `n` for which [`Self::check_pow`]`(n, bits)` holds: one permutation a
    /// trial, `keccak_p12_batch`-wide trials in chunks claimed in increasing order by `workers`
    /// workers (the pool's size unless `workers_override` names one), as
    /// [`crate::Transcript::find_pow_nonce`].
    #[cfg(feature = "std")]
    pub fn find_pow_nonce(&self, bits: u32, workers_override: Option<usize>) -> u64 {
        use std::sync::atomic::{AtomicU64, Ordering};
        let mask = low_mask(bits);
        if mask == 0 {
            return 0;
        }
        let (base, k) = self.pow_base();
        if workers_override.is_none()
            && let Some(nonce) = accelerated_pow_nonce(&base, k, 12, bits)
        {
            return nonce;
        }
        let workers = workers_override.unwrap_or_else(par::threads).max(1);
        const CHUNK: u64 = 1 << 12;
        let best = AtomicU64::new(u64::MAX);
        let search_worker = |j: usize| {
            let mut states = [[0u64; 25]; 8];
            let w = crate::keccak::simd::width().clamp(1, states.len());
            // Chunk `c`, of `2^64 / CHUNK`: a worker stops at the last one or past the best hit.
            let chunks = (j as u64..=u64::MAX / CHUNK).step_by(workers);
            for start in chunks.map(|c| c * CHUNK) {
                if start >= best.load(Ordering::Relaxed) {
                    return;
                }
                let mut off = 0;
                while off < CHUNK {
                    let batch = w.min((CHUNK - off) as usize);
                    let n = start + off;
                    for (i, st) in states[..batch].iter_mut().enumerate() {
                        *st = base;
                        st[k] ^= n + i as u64;
                    }
                    keccak_p12_batch(&mut states[..batch]);
                    if let Some(i) = states[..batch].iter().position(|st| st[0] & mask == 0) {
                        best.fetch_min(n + i as u64, Ordering::Relaxed);
                        return;
                    }
                    off += batch as u64;
                }
            }
        };
        if workers == 1 {
            search_worker(0);
        } else if workers <= par::threads() {
            par::for_each_worker(workers, search_worker);
        } else {
            // Only reached when a test overrides `workers` above `par::threads()`.
            std::thread::scope(|sc| {
                for j in 0..workers {
                    sc.spawn(move || search_worker(j));
                }
            });
        }
        let best = best.into_inner();
        assert!(best != u64::MAX || self.clone().check_pow(best, bits), "nonce space exhausted");
        best
    }
}

// Keep the compact scalar loops on the wallet. On native hosts the first word
// of each piece handles direction changes and block boundaries in one place.
#[cfg(not(target_arch = "wasm32"))]
impl Duplex {
    /// Leave the final block pending even when it is full. Only a following
    /// absorb, draw or align determines which kind of call closes it.
    pub fn absorb_words(&mut self, mut words: &[u64]) {
        while let Some((&first, tail)) = words.split_first() {
            self.absorb(first);
            let n = tail.len().min(DUPLEX_BLOCK - self.len);
            self.pending[self.len..self.len + n].copy_from_slice(&tail[..n]);
            self.len += n;
            words = &tail[n..];
        }
    }

    /// Copy consecutive words of the current rate before the next permutation.
    pub fn draw_words<const K: usize>(&mut self) -> [u64; K] {
        let mut words = [0; K];
        let mut out = words.as_mut_slice();
        while let Some((first, tail)) = out.split_first_mut() {
            *first = self.draw();
            let n = tail.len().min(DUPLEX_RATE - self.pos);
            tail[..n].copy_from_slice(&self.state[self.pos..self.pos + n]);
            self.pos += n;
            out = &mut tail[n..];
        }
        words
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::turboshake256;
    use crate::rng::SplitMix64;

    #[test]
    #[cfg(feature = "std")]
    fn buffered_words_match_scalar_calls_and_checkpoints() {
        let run = |bulk| with_duplex_tap(|| {
            let mut d = Duplex::new();
            let mut history = Vec::new();
            let mut draws = Vec::new();
            let words = core::array::from_fn::<_, 65, _>(|i| i as u64 + 1);
            for split in 0..=words.len() {
                for part in [&words[..split], &words[split..]] {
                    if bulk {
                        d.absorb_words(part);
                    } else {
                        for &w in part { d.absorb(w); }
                    }
                    history.push(d.export());
                    d = Duplex::import(history.last().unwrap()).unwrap();
                }
                if split % 3 == 0 { d.align(); }
                if bulk {
                    draws.extend(d.draw_words::<0>());
                    draws.extend(d.draw_words::<5>());
                    d.absorb_words(&[]);
                    draws.extend(d.draw_words::<{ DUPLEX_RATE * 2 }>());
                } else {
                    draws.extend((0..5 + 2 * DUPLEX_RATE).map(|_| d.draw()));
                }
                history.push(d.export());
            }
            (draws, history)
        });
        let (actual, trace) = run(true);
        let (expected, reference) = run(false);
        assert_eq!(actual, expected);
        assert_eq!(trace.calls, reference.calls);
        assert_eq!(trace.absorbed, reference.absorbed);
        assert_eq!(trace.squeezed, reference.squeezed);
    }

    /// A duplex imported from its export continues exactly as the original, whether it was
    /// handed over absorbing mid-block or squeezing mid-rate; out-of-range words are refused.
    #[test]
    fn import_continues_an_exported_duplex() {
        let mut d = Duplex::new();
        for (absorb, draw) in [(5usize, 0usize), (21, 3), (0, 20), (2, 1)] {
            (0..absorb as u64).for_each(|w| d.absorb(w * 0x9e37));
            (0..draw).for_each(|_| {
                d.draw();
            });
            let mut e = Duplex::import(&d.export()).unwrap();
            let mut f = d.clone();
            f.absorb(7);
            e.absorb(7);
            let (x, y): ([u64; 40], [u64; 40]) = (core::array::from_fn(|_| f.draw()), core::array::from_fn(|_| e.draw()));
            assert_eq!(x, y);
        }
        let mut bad = d.export();
        bad[41] = 17;
        assert!(Duplex::import(&bad).is_none());
        // Out of range in the word, though zero in its low 32 bits.
        for at in [41, 43] {
            let mut bad = d.export();
            bad[at] = 1 << 32;
            assert!(Duplex::import(&bad).is_none());
        }
    }

    #[cfg(feature = "std")]
    #[test]
    fn nested_recordings_restore_the_parent_across_pause_and_unwind() {
        fn emit(word: u64) {
            let mut d = Duplex::new();
            d.absorb(word);
            d.draw();
        }
        let (_, outer) = with_duplex_tap(|| {
            emit(1);
            let (_, inner) = with_duplex_tap(|| emit(2));
            assert_eq!(inner.absorbed, [2]);
            emit(3);
            without_duplex_tap(|| {
                emit(4);
                assert_eq!(duplex_tap_cursor(), (0, 0, 0));
            });
            assert_eq!(duplex_tap_cursor(), (2, 2, 2));
            assert!(std::panic::catch_unwind(|| without_duplex_tap(|| panic!("interrupted"))).is_err());
            emit(5);
        });
        assert_eq!(outer.absorbed, [1, 3, 5]);
        assert_eq!(outer.squeezed.len(), 3);
        assert_eq!(duplex_tap_cursor(), (0, 0, 0));
    }

    #[derive(Clone, Copy, Debug)]
    enum Op {
        Absorb(u64),
        Draw,
    }

    /// The specification, written from wire.md 2.1 without the state: the sponge input `m` is
    /// the padded blocks of the calls so far, and a call's output is
    /// `TurboSHAKE256(m | bytes(sigma), DOMAIN_DUPLEX, 136)` as 17 words.
    #[derive(Default)]
    struct Spec {
        m: Vec<u8>,
        pending: Vec<u64>,
        squeezing: bool,
        out: Vec<u64>,
        pos: usize,
        calls: usize,
    }

    impl Spec {
        fn call(&mut self, sigma: &[u64]) {
            assert!(sigma.len() <= 16);
            let mut input = self.m.clone();
            for w in sigma {
                input.extend_from_slice(&w.to_le_bytes());
            }
            let mut out = [0u8; 136];
            turboshake256(&input, DOMAIN_DUPLEX, &mut out);
            self.out = out.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            // The padded block of this call: the words, the pad byte, zeros, `0x80` at byte 135.
            input.push(DOMAIN_DUPLEX);
            input.resize(self.m.len() + 136, 0);
            *input.last_mut().unwrap() ^= 0x80;
            self.m = input;
            self.calls += 1;
        }

        fn absorb(&mut self, w: u64) {
            if self.squeezing {
                self.squeezing = false;
                self.pending.clear();
            }
            if self.pending.len() == 16 {
                let p = core::mem::take(&mut self.pending);
                self.call(&p);
            }
            self.pending.push(w);
        }

        fn draw(&mut self) -> u64 {
            if !self.squeezing {
                let p = core::mem::take(&mut self.pending);
                self.call(&p);
                self.squeezing = true;
                self.pos = 0;
            } else if self.pos == 17 {
                self.call(&[]);
                self.pos = 0;
            }
            self.pos += 1;
            self.out[self.pos - 1]
        }
    }

    /// The words drawn by the duplex and by the specification on one schedule.
    fn run(ops: &[Op]) -> (Vec<u64>, Vec<u64>, usize) {
        let (mut d, mut s) = (Duplex::new(), Spec::default());
        let (mut got, mut want) = (Vec::new(), Vec::new());
        for op in ops {
            match *op {
                Op::Absorb(w) => {
                    d.absorb(w);
                    s.absorb(w);
                }
                Op::Draw => {
                    got.push(d.draw());
                    want.push(s.draw());
                }
            }
        }
        (got, want, s.calls)
    }

    fn turn(rng: &mut SplitMix64, ops: &mut Vec<Op>, absorbs: usize, draws: usize) {
        ops.extend((0..absorbs).map(|_| Op::Absorb(rng.next_u64())));
        ops.extend((0..draws).map(|_| Op::Draw));
    }

    #[test]
    fn align_flushes_pending_words_and_preserves_state() {
        let words: Vec<u64> = (0..40u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 7).collect();
        for n in 0..=words.len() {
            let mut d = Duplex::new();
            d.absorb_words(&words[..n]);
            // What align must leave: the state after the calls of every absorbed word, the last
            // (possibly partial) block included; nothing pending.
            let mut want: State = [0; 25];
            let mut rest = &words[..n];
            while rest.len() > DUPLEX_BLOCK {
                call(&mut want, &rest[..DUPLEX_BLOCK]);
                rest = &rest[DUPLEX_BLOCK..];
            }
            if !rest.is_empty() {
                call(&mut want, rest);
            }
            d.align();
            assert!(d.is_aligned());
            assert_eq!(d.state(), &want, "{n} words");
            // Twice is once, and the handed-over duplex continues exactly as the original.
            let mut again = d.clone();
            again.align();
            assert_eq!(again.state(), d.state());
            let mut resumed = Duplex::from_aligned_state(*d.state());
            for k in 0..20u64 {
                if k % 3 == 2 {
                    assert_eq!(d.draw(), resumed.draw());
                } else {
                    d.absorb(k);
                    resumed.absorb(k);
                }
            }
            assert_eq!(d.draw(), resumed.draw());
        }
        // The pending words are in the aligned state: one word changed changes it.
        let mut a = Duplex::new();
        let mut b = Duplex::new();
        a.absorb_words(&[1, 2, 3]);
        b.absorb_words(&[1, 2, 4]);
        a.align();
        b.align();
        assert_ne!(a.state(), b.state());
        // After a draw, align drops the unread output and does not permute.
        let mut c = Duplex::new();
        c.absorb_words(&[5, 6]);
        let _ = c.draw();
        let before = *c.state();
        c.align();
        assert_eq!(c.state(), &before);
        let mut c2 = Duplex::from_aligned_state(*c.state());
        c.absorb(9);
        c2.absorb(9);
        assert_eq!(c.draw(), c2.draw());
    }

    /// Schedules that reach every case of `absorb` and `draw`: a draw-only call from the start, a
    /// full block then a draw, 17 and 18 draws (a call with no words), absorbs after a partial
    /// read, every absorb count up to three blocks and every draw count up to three outputs.
    #[test]
    fn every_drawn_word_is_turboshake256_of_the_padded_blocks() {
        let mut rng = SplitMix64::new(0xD0_D0_D0);
        let mut schedules: Vec<Vec<Op>> = Vec::new();
        let fixed: &[&[(usize, usize)]] = &[
            &[(0, 1)],
            &[(0, 17), (0, 18)],
            &[(16, 1)],
            &[(16, 17), (16, 18)],
            &[(17, 1), (1, 1)],
            &[(3, 5), (2, 1), (16, 40)],
            &[(0, 3), (5, 0), (0, 1)],
            &[(32, 34), (33, 35), (48, 51)],
        ];
        for turns in fixed {
            let mut ops = Vec::new();
            for &(a, d) in *turns {
                turn(&mut rng, &mut ops, a, d);
            }
            schedules.push(ops);
        }
        for a in 0..=48 {
            for d in [1usize, 16, 17, 18, 34, 35, 51] {
                let mut ops = Vec::new();
                turn(&mut rng, &mut ops, a, d);
                turn(&mut rng, &mut ops, (a * 7) % 19, 1 + a % 3);
                schedules.push(ops);
            }
        }
        for _ in 0..200 {
            let mut ops = Vec::new();
            for _ in 0..(1 + rng.next_u64() % 8) {
                let a = (rng.next_u64() % 40) as usize;
                let d = (rng.next_u64() % 40) as usize;
                turn(&mut rng, &mut ops, a, d);
            }
            schedules.push(ops);
        }
        let mut calls = 0;
        for ops in &schedules {
            let (got, want, c) = run(ops);
            assert_eq!(got, want, "{ops:?}");
            calls += c;
        }
        assert!(calls > 2000, "{calls} calls checked");
    }

    /// Two schedules that differ in one absorbed word draw different words from then on; so do
    /// two that differ in where a draw falls.
    #[test]
    fn one_changed_word_changes_every_later_draw() {
        let mut rng = SplitMix64::new(0x0BAD_F00D);
        for _ in 0..64 {
            let mut ops = Vec::new();
            for _ in 0..4 {
                let a = 1 + (rng.next_u64() % 30) as usize;
                let d = 1 + (rng.next_u64() % 20) as usize;
                turn(&mut rng, &mut ops, a, d);
            }
            let absorbs: Vec<usize> =
                ops.iter().enumerate().filter(|(_, o)| matches!(o, Op::Absorb(_))).map(|(i, _)| i).collect();
            let at = absorbs[(rng.next_u64() as usize) % absorbs.len()];
            let mut changed = ops.clone();
            if let Op::Absorb(w) = &mut changed[at] {
                *w ^= 1 << (rng.next_u64() % 64);
            }
            let before = ops[..at].iter().filter(|o| matches!(o, Op::Draw)).count();
            let (a, _, _) = run(&ops);
            let (b, _, _) = run(&changed);
            assert_eq!(a[..before], b[..before]);
            assert!(a[before..].iter().zip(&b[before..]).all(|(x, y)| x != y), "at {at}");
        }
        // The same words with a draw moved by one absorb.
        let words: Vec<u64> = (0..20).map(|_| rng.next_u64()).collect();
        let mut d1 = Duplex::new();
        let mut d2 = Duplex::new();
        d1.absorb_words(&words[..10]);
        d1.draw();
        d1.absorb_words(&words[10..]);
        d2.absorb_words(&words[..11]);
        d2.draw();
        d2.absorb_words(&words[11..]);
        assert_ne!(d1.draw(), d2.draw());
    }

    #[test]
    fn conveniences_are_the_words_they_name() {
        let mut rng = SplitMix64::new(0xC0_4F);
        let mut digest = [0u8; 48];
        for b in &mut digest {
            *b = rng.next_u64() as u8;
        }
        let limbs = [(); 5].map(|_| rng.next_u64());
        let bytes: Vec<u8> = (0..13).map(|i| 0xA0 + i).collect();
        let mut a = Duplex::new();
        a.absorb_digest48(&digest);
        a.absorb_ext_words(&limbs);
        a.absorb_bytes(&bytes);
        let mut b = Duplex::new();
        for c in digest.chunks_exact(8) {
            b.absorb(u64::from_le_bytes(c.try_into().unwrap()));
        }
        b.absorb_words(&limbs);
        b.absorb(13);
        b.absorb(u64::from_le_bytes(bytes[..8].try_into().unwrap()));
        let mut tail = [0u8; 8];
        tail[..5].copy_from_slice(&bytes[8..]);
        b.absorb(u64::from_le_bytes(tail));
        assert_eq!(a.draw_ext_words(), b.draw_words::<5>());
        let mut c = a.clone();
        assert_eq!(a.draw_index(9), c.draw() & 511);
        // A byte string's length word separates strings that pad to the same words.
        let (mut x, mut y) = (Duplex::new(), Duplex::new());
        x.absorb_bytes(&[1, 2, 3]);
        y.absorb_bytes(&[1, 2, 3, 0]);
        assert_ne!(x.draw(), y.draw());
    }

    /// The search finds the least nonce a sequential `check_pow` scan finds, from every pending
    /// length (0 to 16, so the nonce lands in every word and on a full block) and after a draw,
    /// at several worker counts; `check_pow` then leaves the duplex where the scan's did.
    #[test]
    fn find_pow_nonce_matches_the_naive_search() {
        let mut rng = SplitMix64::new(0x9_0_9);
        for pending in 0..=17usize {
            let mut d = Duplex::new();
            d.absorb_words(&[rng.next_u64(), rng.next_u64()]);
            d.draw();
            if pending == 17 {
                d.draw();
            } else {
                for _ in 0..pending {
                    d.absorb(rng.next_u64());
                }
            }
            for bits in [0u32, 1, 6, 9] {
                let want = (0u64..).find(|&n| d.clone().check_pow(n, bits)).unwrap();
                for w in [1usize, 3, 8] {
                    assert_eq!(d.find_pow_nonce(bits, Some(w)), want, "pending {pending} bits {bits} workers {w}");
                }
                let mut ok = d.clone();
                assert!(ok.check_pow(want, bits));
                let mut naive = d.clone();
                naive.absorb(want);
                naive.draw();
                assert_eq!(ok.draw_words::<20>(), naive.draw_words::<20>());
            }
        }
    }

    const KAT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Emit/DuplexKatData.lean");

    /// Schedules for the Lean model (`Dsig.Emit.DuplexKat`), one a line: `a:<word>` absorbs a word,
    /// `d:<word>` draws one and records what this side drew. The test fails if the file is not
    /// what this side writes now; `DSIG_WRITE_DUPLEX_KAT=1` rewrites it.
    #[test]
    fn duplex_kat_file_is_current() {
        let mut rng = SplitMix64::new(0x4B_41_54);
        let shapes: &[&[(usize, usize)]] = &[
            &[(0, 1)],
            &[(0, 18)],
            &[(1, 1)],
            &[(15, 2)],
            &[(16, 1)],
            &[(17, 1)],
            &[(16, 17), (0, 1)],
            &[(3, 5), (2, 1), (20, 3)],
            &[(5, 0), (0, 2), (33, 35)],
            &[(1, 1), (1, 1), (1, 1), (16, 18)],
        ];
        let mut out = String::from(
            "/-\n# `Dsig.Emit.DuplexKatData` — schedules of the word duplex transcript and the words drawn\n\n\
             Written by `crates/dsig-field/src/duplex.rs` (`DSIG_WRITE_DUPLEX_KAT=1`); do not edit. One schedule a \
             line: `a:<word>` absorbs a word, `d:<word>` draws one, the word `dsig_field::duplex::Duplex` drew \
             (16 hex digits, most significant first).\n-/\nnamespace Dsig.Emit.DuplexKat\n\ndef katLines : List String := [\n",
        );
        for (i, shape) in shapes.iter().enumerate() {
            let mut d = Duplex::new();
            let mut toks = Vec::new();
            for &(a, dr) in *shape {
                for _ in 0..a {
                    let w = rng.next_u64();
                    d.absorb(w);
                    toks.push(format!("a:{w:016x}"));
                }
                for _ in 0..dr {
                    toks.push(format!("d:{:016x}", d.draw()));
                }
            }
            let sep = if i + 1 == shapes.len() { "" } else { "," };
            out.push_str(&format!("  \"{}\"{sep}\n", toks.join(" ")));
        }
        out.push_str("]\n\nend Dsig.Emit.DuplexKat\n");
        if std::env::var("DSIG_WRITE_DUPLEX_KAT").is_ok() {
            std::fs::write(KAT, &out).unwrap();
        }
        let have = std::fs::read_to_string(KAT).expect("DuplexKatData.lean exists (DSIG_WRITE_DUPLEX_KAT=1 writes it)");
        assert!(have == out, "DuplexKatData.lean is stale: rerun with DSIG_WRITE_DUPLEX_KAT=1 and rebuild Dsig.Emit.DuplexKat");
    }
}
