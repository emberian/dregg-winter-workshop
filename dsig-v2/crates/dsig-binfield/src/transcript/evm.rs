//! Native KECCAK256 frames for the EVM row experiment. See BinTranscript::new_evm.
use dsig_field::keccak::{Sponge, keccak_f_batch, keccak256};
use dsig_field::par;
use std::sync::atomic::{AtomicU64, Ordering};

const HEADER: usize = 8;
const BASE: usize = HEADER + 64;

#[derive(Clone)]
pub(super) struct Chain {
    pub(super) frame: Vec<u8>,
    pos: Option<usize>,
    #[cfg(feature = "verification-trace")]
    trace: Option<Vec<Vec<u8>>>,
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
        }
    }

    pub(super) fn absorb(&mut self, word: u64) {
        self.pos = None;
        self.frame.extend_from_slice(&word.to_le_bytes());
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
        if matches!(self.pos, None | Some(8)) {
            self.close(0);
        }
        let i = self.pos.unwrap_or(0);
        self.pos = Some(i + 1);
        self.frame[2] = (i + 1) as u8;
        let at = HEADER + 8 * i;
        u64::from_le_bytes(self.frame[at..at + 8].try_into().unwrap())
    }

    pub(super) fn align(&mut self) {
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
        let mask = u64::MAX >> (64 - bits);
        let best = AtomicU64::new(u64::MAX);
        let workers = workers.unwrap_or_else(par::threads).clamp(1, par::threads());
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

    #[test]
    fn evm_nonce_matches_native_opcode_pair_at_every_rate_offset() {
        for len in 0..34 {
            let mut t = BinTranscript::new_evm(b"row");
            t.challenge_ext();
            t.absorb_words(b"m", &vec![99; len]);
            let difficulty = 8;
            let expected = (0u64..).find(|&n| {
                let mut trial = t.clone();
                trial.absorb_word(b"nonce", n);
                trial.challenge_index(difficulty) == 0
            }).unwrap();
            for workers in [1, 2] {
                assert_eq!(t.find_pow_nonce(b"nonce", difficulty as u32, Some(workers)), expected);
            }
        }
    }
}
