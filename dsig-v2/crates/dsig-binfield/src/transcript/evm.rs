//! The chain transcript engine: native KECCAK256 frames (Lean `Dsig.Emit.KeccakChain`). See BinTranscript::new_evm.
use dsig_field::duplex::accelerated_pow_nonce;
use dsig_field::keccak::{Sponge, keccak_f_batch, keccak256};
use dsig_field::par;
use std::sync::atomic::{AtomicU64, Ordering};

const HEADER: usize = 8;
const BASE: usize = HEADER + 64;

/// A word-level operation in an explicitly traced public verifier run.
#[cfg(feature = "verification-trace")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvmTranscriptCall {
    Absorb(u64),
    Draw(u64),
    Align,
}

#[cfg(feature = "verification-trace")]
impl EvmTranscriptCall {
    /// Encode one record for the Osaka replay experiment as a tag and a LE word.
    pub fn to_replay_bytes(self) -> [u8; 9] {
        let (tag, word) = match self {
            Self::Absorb(word) => (0, word),
            Self::Draw(word) => (1, word),
            Self::Align => (2, 0),
        };
        let mut out = [tag; 9];
        out[1..].copy_from_slice(&word.to_le_bytes());
        out
    }
}

/// What a chain transcript did with one word, or that it was aligned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainEvent {
    Absorb(u64),
    Draw,
    Align,
}

thread_local! {
    static TAP: core::cell::RefCell<Option<Vec<ChainEvent>>> = const { core::cell::RefCell::new(None) };
}

/// Run `f` and return what the chain transcripts of this thread did in it, in order: the words an L1 program is given to replay a
/// proof's transcript.
pub fn with_chain_tap<R>(f: impl FnOnce() -> R) -> (R, Vec<ChainEvent>) {
    struct Restore(Option<Vec<ChainEvent>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TAP.with(|t| t.replace(self.0.take()));
        }
    }
    let _restore = Restore(TAP.with(|t| t.replace(Some(Vec::new()))));
    let r = f();
    (r, TAP.with(|t| t.take()).expect("the tap of this scope"))
}

/// Put `tap` in this thread's recorder slot of [`with_chain_tap`] and return what was there: a transcript that continues on another
/// thread carries its recorder with it, as [`dsig_field::duplex::swap_duplex_tap`] does for the duplex.
pub fn swap_chain_tap(tap: Option<Vec<ChainEvent>>) -> Option<Vec<ChainEvent>> {
    TAP.with(|t| t.replace(tap))
}

fn tap(e: ChainEvent) {
    TAP.with(|t| {
        if let Some(t) = t.borrow_mut().as_mut() {
            t.push(e);
        }
    });
}

#[derive(Clone)]
pub(super) struct Chain {
    pub(super) frame: Vec<u8>,
    pos: Option<usize>,
    #[cfg(feature = "verification-trace")]
    trace: Option<Vec<Vec<u8>>>,
    #[cfg(feature = "verification-trace")]
    calls: Option<Vec<EvmTranscriptCall>>,
}

impl Chain {
    pub(super) fn new() -> Self {
        let mut frame = vec![0; BASE];
        frame[0] = 4;
        frame[3..8].copy_from_slice(b"DRGF1");
        Self {
            frame,
            pos: None,
            #[cfg(feature = "verification-trace")]
            trace: None,
            #[cfg(feature = "verification-trace")]
            calls: None,
        }
    }

    pub(super) fn absorb(&mut self, word: u64) {
        self.pos = None;
        self.frame.extend_from_slice(&word.to_le_bytes());
        tap(ChainEvent::Absorb(word));
        #[cfg(feature = "verification-trace")]
        if let Some(calls) = &mut self.calls {
            calls.push(EvmTranscriptCall::Absorb(word));
        }
    }

    fn close(&mut self, op: u8) {
        self.frame[0] = 4;
        self.frame[1] = op;
        #[cfg(feature = "verification-trace")]
        if let Some(trace) = &mut self.trace {
            trace.push(self.frame.clone());
        }
        let lo = keccak256(&self.frame);
        self.frame[0] = 5;
        let hi = keccak256(&self.frame);
        self.frame.truncate(BASE);
        self.frame[..3].copy_from_slice(&[4, 0, 0]);
        self.frame[HEADER..HEADER + 32].copy_from_slice(&lo);
        self.frame[HEADER + 32..].copy_from_slice(&hi);
        self.pos = None;
    }

    pub(super) fn draw(&mut self) -> u64 {
        tap(ChainEvent::Draw);
        if matches!(self.pos, None | Some(8)) {
            self.close(0);
        }
        let i = self.pos.unwrap_or(0);
        self.pos = Some(i + 1);
        self.frame[2] = (i + 1) as u8;
        let at = HEADER + 8 * i;
        let word = u64::from_le_bytes(self.frame[at..at + 8].try_into().unwrap());
        #[cfg(feature = "verification-trace")]
        if let Some(calls) = &mut self.calls {
            calls.push(EvmTranscriptCall::Draw(word));
        }
        word
    }

    pub(super) fn align(&mut self) {
        tap(ChainEvent::Align);
        #[cfg(feature = "verification-trace")]
        if let Some(calls) = &mut self.calls {
            calls.push(EvmTranscriptCall::Align);
        }
        if self.pos.is_some() || self.pending_len() != 0 {
            self.close(1);
        }
    }

    pub(super) const fn pending_len(&self) -> usize {
        (self.frame.len() - BASE) / 8
    }

    pub(super) const fn squeeze_pos(&self) -> Option<usize> {
        self.pos
    }

    // Only the first limb determines the nonce. Hash the possibly large
    // pending frame once, then run one SIMD permutation per trial unless
    // the nonce fills the rate exactly, when padding needs a second block.
    pub(super) fn find_pow_nonce(&self, bits: u32, workers: Option<usize>) -> u64 {
        assert!(bits <= 64);
        if bits == 0 {
            return 0;
        }
        let mut s = Sponge::new(24);
        s.absorb(&[4, 0]).absorb(&self.frame[2..]);
        let lane = s.pos() / 8;
        let mut base = *s.state();
        if lane < 16 {
            base[lane + 1] ^= 1;
            base[16] ^= 1 << 63;
        }
        if workers.is_none()
            && let Some(nonce) = accelerated_pow_nonce(&base, lane, 24, bits)
        {
            return nonce;
        }
        let mask = u64::MAX >> (64 - bits);
        let best = AtomicU64::new(u64::MAX);
        let workers = workers
            .unwrap_or_else(par::threads)
            .clamp(1, par::threads());
        const CHUNK: u64 = 4096;
        par::for_each_worker(workers, |worker| {
            let mut batch = [base; 8];
            let mut start = worker as u64 * CHUNK;
            while start < best.load(Ordering::Relaxed) {
                for n in (start..start + CHUNK).step_by(batch.len()) {
                    for (i, state) in batch.iter_mut().enumerate() {
                        *state = base;
                        state[lane] ^= n + i as u64;
                    }
                    keccak_f_batch(&mut batch);
                    if lane == 16 {
                        for state in &mut batch {
                            state[0] ^= 1;
                            state[16] ^= 1 << 63;
                        }
                        keccak_f_batch(&mut batch);
                    }
                    if let Some(i) = batch.iter().position(|state| state[0] & mask == 0) {
                        best.fetch_min(n + i as u64, Ordering::Relaxed);
                        return;
                    }
                }
                start += workers as u64 * CHUNK;
            }
        });
        best.into_inner()
    }
}

#[cfg(feature = "verification-trace")]
impl super::BinTranscript {
    /// Start a fresh EVM transcript and record all word-level operations, including
    /// the format and context. Pass this transcript only to the public verifier.
    pub fn new_evm_traced(context: &[u8]) -> Self {
        let mut chain = Chain::new();
        chain.calls = Some(Vec::new());
        Self::with_evm_chain(context, chain)
    }

    /// Stop capturing word-level operations and return the record in execution order.
    /// A clone has an independent copy of its prefix and subsequent calls.
    pub fn take_evm_calls(&mut self) -> Option<Vec<EvmTranscriptCall>> {
        match &mut self.0 {
            super::Engine::Evm(chain) => chain.calls.take(),
            super::Engine::Native(_) => None,
        }
    }

    /// Record public verifier permutation inputs for schedule comparisons.
    /// A cloned transcript records its own subsequent draws independently.
    pub fn start_evm_trace(&mut self) {
        if let super::Engine::Evm(chain) = &mut self.0 {
            chain.trace = Some(Vec::new());
        }
    }

    /// Stop recording and return frames in execution order.
    pub fn take_evm_trace(&mut self) -> Option<Vec<Vec<u8>>> {
        match &mut self.0 {
            super::Engine::Evm(chain) => chain.trace.take(),
            super::Engine::Native(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::BinTranscript;
    use dsig_field::keccak::keccak256;

    #[test]
    fn evm_pair_frames_and_cursor() {
        let mut t = BinTranscript::new_evm(b"row");
        let mut bytes = b"\x04\0\0DRGF1".to_vec();
        bytes.extend([0; 64]);
        bytes.extend(b"dsig/w1\0");
        bytes.extend(3u64.to_le_bytes());
        bytes.extend(b"row\0\0\0\0\0");
        assert_eq!(t.evm_pending_frame().unwrap(), &bytes);
        let lo = keccak256(&bytes);
        bytes[0] = 5;
        let hi = keccak256(&bytes);
        assert_eq!(t.challenge_bytes32(), lo);
        let mut partial = t.clone();
        assert_eq!(t.challenge_bytes32(), hi);
        bytes = b"\x04\0\x08DRGF1".to_vec();
        bytes.extend(lo);
        bytes.extend(hi);
        assert_eq!(t.challenge_bytes32(), keccak256(&bytes));
        partial.absorb_word(b"nonce", 77);
        bytes[2] = 4;
        bytes.extend(77u64.to_le_bytes());
        assert_eq!(partial.challenge_bytes32(), keccak256(&bytes));
        partial.align();
        let mut aligned = partial.clone();
        aligned.align();
        assert!(aligned.is_aligned());
        assert_eq!(aligned.challenge_ext(), partial.challenge_ext());
    }

    #[cfg(feature = "verification-trace")]
    #[test]
    fn evm_public_calls_match_osaka_fixture() {
        use super::EvmTranscriptCall;

        let run = |t: &mut BinTranscript| {
            let absorb_sequence = |t: &mut BinTranscript, end: u8| {
                for at in (0..end).step_by(8) {
                    let bytes = std::array::from_fn(|i| at + i as u8);
                    t.absorb_word(b"fixture", u64::from_le_bytes(bytes));
                }
            };
            for _ in 0..9 {
                t.draw_word();
            }
            absorb_sequence(t, 144);
            t.challenge_ext();
            t.align();
            t.align();
            t.challenge_bytes32();
            t.challenge_bytes32();
            t.align();
            absorb_sequence(t, 64);
        };

        let mut traced = BinTranscript::new_evm_traced(b"row");
        let mut ordinary = BinTranscript::new_evm(b"row");
        run(&mut traced);
        run(&mut ordinary);
        assert_eq!(ordinary.evm_pending_frame(), traced.evm_pending_frame());
        let digest = keccak256(traced.evm_pending_frame().unwrap());
        assert_eq!(
            digest,
            [
                0x80, 0xf2, 0x0f, 0xbb, 0x33, 0x13, 0x36, 0xcd, 0x72, 0x69, 0xfd, 0x7e, 0x09, 0x8d,
                0xf7, 0x73, 0x52, 0xaf, 0x32, 0x8e, 0x2c, 0xa8, 0xf8, 0x1a, 0x4f, 0xa8, 0x22, 0x8d,
                0x23, 0x9a, 0xdc, 0x88,
            ]
        );
        assert!(ordinary.take_evm_calls().is_none());

        // The nonce search uses a scratch sponge and never adds trial operations.
        traced.find_pow_nonce(b"fixture", 3, Some(1));
        let calls = traced.take_evm_calls().unwrap();
        assert_eq!(calls.len(), 54);
        assert_eq!(calls[0].to_replay_bytes(), *b"\0dsig/w1\0");
        assert_eq!(calls[35..37], [EvmTranscriptCall::Align; 2]);
        let tape: Vec<_> = calls
            .into_iter()
            .flat_map(EvmTranscriptCall::to_replay_bytes)
            .collect();
        assert_eq!(
            keccak256(&tape),
            [
                0x83, 0x90, 0xa1, 0x80, 0xe9, 0xff, 0x95, 0x18, 0x42, 0xdf, 0x88, 0xbb, 0xe9, 0xe9,
                0xfe, 0x5d, 0x7d, 0x46, 0xd5, 0x78, 0xe9, 0x9a, 0x92, 0x34, 0xe5, 0x23, 0x86, 0x35,
                0xad, 0x05, 0x5d, 0xa0
            ]
        );

        traced.align();
        assert!(traced.take_evm_calls().is_none());
    }

    #[test]
    fn evm_nonce_matches_native_opcode_pair_at_every_rate_offset() {
        for len in 0..34 {
            let mut t = BinTranscript::new_evm(b"row");
            t.challenge_ext();
            t.absorb_words(b"m", &vec![99; len]);
            let difficulty = 8;
            let expected = (0u64..)
                .find(|&n| {
                    let mut trial = t.clone();
                    trial.absorb_word(b"nonce", n);
                    trial.challenge_index(difficulty) == 0
                })
                .unwrap();
            for workers in [1, 2] {
                assert_eq!(
                    t.find_pow_nonce(b"nonce", difficulty as u32, Some(workers)),
                    expected
                );
            }
        }
    }
}
