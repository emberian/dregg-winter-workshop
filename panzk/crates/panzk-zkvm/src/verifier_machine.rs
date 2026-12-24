// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the verifier's book (Lean `PanZk.Zkvm.TransparentMachine.machineBook`) reads of a child: the child's *descriptor*,
//! which is its duplex calls and its verifier's program as rows of one gate, its streams, and the register files.
//!
//! The book is the same for children of every shape; a shape is a descriptor. This lays a child's part of the heap out by
//! the descriptor's head and runs the program to fill the register files. Nothing here is trusted: the book checks the
//! descriptor's hash and every row.

use dsig_binfield::{BinExt, ChallengeField, GF2_64};

use crate::sem_vm::SemVmError;
use crate::transparent_child::{TransparentChildTrace, duplex_call};

/// The first word of a descriptor, less its number of blocks (Lean `magic`).
const MAGIC: u64 = 0x5356_4431_0000_0000;
/// Words of a descriptor's block, and of a register.
const BLOCK: usize = 16;
const REGISTER: usize = 8;
/// The words of a descriptor's digest that the book states.
pub const DIGEST_WORDS: usize = 4;

/// A child's verifier as data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Descriptor {
    words: Vec<u64>,
}

/// The head's words by name (Lean `Head.words`): word addresses and cells of the main block.
mod head {
    pub const CALLS: usize = 2;
    pub const ABSORBED: usize = 4;
    pub const DRAWN: usize = 5;
    pub const SEGS: usize = 6;
    pub const FILE: usize = 8;
    pub const OUT: usize = 9;
    pub const EXPORTS: usize = 10;
    pub const STOP: usize = 11;
}

fn bad(what: &str) -> SemVmError {
    SemVmError::InvalidProgram(format!("a verifier's descriptor {what}"))
}

impl Descriptor {
    /// The descriptor in the file Lean writes (`verifier.desc`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        let words: Vec<u64> = bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes"))).collect();
        let whole = bytes.len().is_multiple_of(8 * BLOCK) && words.first() == Some(&(MAGIC + (words.len() / BLOCK) as u64));
        whole.then_some(Descriptor { words }).ok_or_else(|| bad("has another length than it says"))
    }

    fn head(&self, i: usize) -> usize {
        self.words[i] as usize
    }

    /// The duplex calls the child's transcript makes before its opening: a block's length, and whether the call is drawn from.
    pub fn calls(&self) -> impl Iterator<Item = (usize, bool)> {
        self.words[self.head(head::CALLS)..self.head(head::CALLS + 1)].iter().map(|c| ((c & 0xFF) as usize, c >> 8 & 1 == 1))
    }

    /// The first words of the duplex state after the descriptor's blocks: what names the child's verifier.
    pub fn digest(&self) -> [u64; DIGEST_WORDS] {
        let mut state = [0; 25];
        let mut words = self.words.iter();
        for _ in 0..self.words.len() / BLOCK {
            assert!(duplex_call(&mut state, BLOCK, &mut words), "a descriptor is whole blocks");
        }
        core::array::from_fn(|i| state[i])
    }

    /// The words the child's main block takes.
    pub fn block_words(&self) -> usize {
        2 * self.head(head::STOP)
    }

    /// The child's main block: the descriptor, the streams of `trace` with `exports`, the out record, and the register files,
    /// which the program's rows determine. `arena` is the opening's arena. A row that does not hold is left to the book.
    pub fn main_block(&self, trace: &TransparentChildTrace, exports: &[u64], arena: &[u64]) -> Result<Vec<u64>, SemVmError> {
        let start = &trace.opening_start;
        let mut m = self.words.clone();
        m.resize(self.block_words(), 0);
        let mut put = |at: usize, end: usize, words: &mut dyn Iterator<Item = u64>| -> Result<(), SemVmError> {
            let room = m.get_mut(at..end).ok_or_else(|| bad("has a stream out of its block"))?;
            room.iter_mut().zip(words).for_each(|(to, w)| *to = w);
            Ok(())
        };
        let (absorbed, drawn, out) = (self.head(head::ABSORBED), self.head(head::DRAWN), 2 * self.head(head::OUT));
        let exported = self.head(head::EXPORTS);
        put(absorbed, drawn, &mut trace.absorbed[..start.absorbed].iter().copied())?;
        put(drawn, exported, &mut trace.squeezed[..start.squeeze_blocks].iter().flatten().copied().chain(trace.opening_state()))?;
        put(exported, out, &mut exports.iter().copied())?;
        put(out, out + DIGEST_WORDS, &mut self.digest().into_iter())?;
        self.fill(&mut m, arena)?;
        Ok(m)
    }

    /// Run the program of `m`'s descriptor: each segment's loads, then its gates.
    fn fill(&self, m: &mut [u64], arena: &[u64]) -> Result<(), SemVmError> {
        let word = |m: &[u64], at: usize| m.get(at).copied().ok_or_else(|| bad("reads a word past the block"));
        let value = |m: &[u64], at: usize| -> Result<BinExt, SemVmError> {
            let w = m.get(at..).and_then(|m| m.first_chunk::<{ BinExt::WORDS }>()).ok_or_else(|| bad("reads a value past the block"))?;
            Ok(BinExt(w.map(GF2_64)))
        };
        let mut file = 2 * self.head(head::FILE);
        for s in (self.head(head::SEGS)..self.head(head::SEGS + 1)).step_by(4) {
            let r: [usize; 4] = [0, 1, 2, 3].map(|i| 2 * m[2 * s + i] as usize);
            let mut next = file;
            let mut set = |m: &mut [u64], x: BinExt| -> Result<(), SemVmError> {
                m.get_mut(next..next + BinExt::WORDS).ok_or_else(|| bad("has more registers than room"))?.copy_from_slice(&x.0.map(|c| c.0));
                next += REGISTER;
                Ok(())
            };
            for at in r[0]..r[1] {
                let w = word(m, at)?;
                let from = (w & ((1 << 48) - 1)) as usize;
                let x = if w >> 62 & 1 == 1 { value(arena, from)? } else { value(m, from)? };
                set(m, x)?;
            }
            for at in r[2]..r[3] {
                let g = word(m, at)?;
                let reg = |shift: u32| value(m, file + REGISTER * (g >> shift & 0x7_FFFF) as usize);
                let [k, s, t, z] = [57, 58, 59, 60].map(|i| g >> i & 1 == 1);
                let (mut factor, y, w) = (reg(0)?, reg(19)?, reg(38)?);
                if k {
                    factor += BinExt::ONE;
                }
                if !s {
                    factor += y;
                }
                let mut x = if t { factor + w } else { factor * w };
                if s {
                    x += y;
                }
                if !z {
                    set(m, x)?;
                }
            }
            file = next;
        }
        Ok(())
    }
}
