// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the verifier's book (Lean `PanZk.Zkvm.TransparentMachine.machineBook`) reads of a child: the child's *descriptor*,
//! which is its duplex calls, its verifier's programs as rows of one gate, and its trees' sponges; its streams; and the
//! register files.
//!
//! Each field has one book for every shape. A shape is a descriptor. This lays a child's main
//! block out by the descriptor's head and runs the programs to fill the register files. Nothing here is trusted: the book
//! checks the descriptor's hash and every row.

use dsig_binfield::{BinExt, BinExt192, ChallengeField, GF2_64};

use crate::sem_vm::SemVmError;
use crate::transparent_child::duplex_call;

/// The first word of a descriptor, less its number of blocks (Lean `magic`).
const MAGIC: u64 = 0x5356_4431_0000_0000;
const MAGIC320: u64 = 0x5356_4435_0000_0000;
/// Words of a descriptor's block.
const BLOCK: usize = 16;

/// Cells of a segment's record.
const RECORD: usize = 4;
/// The words of a descriptor's digest that the book states.
pub const DIGEST_WORDS: usize = 4;
/// The bit of a load's or a word check's address that says the word there is alone, or is equal to another of the block.
const FLAG: u32 = 62;
const ADDRESS: u64 = (1 << 48) - 1;

/// A child's verifier as data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MachineDescriptor<F, const D: usize> {
    words: Vec<u64>,
    field: std::marker::PhantomData<F>,
}

/// The original three-word machine, with a four-word descriptor name.
pub type Descriptor = MachineDescriptor<BinExt192, DIGEST_WORDS>;
/// The five-word machine, with a six-word descriptor name.
pub type Descriptor320 = MachineDescriptor<BinExt, 6>;

/// The head's words by name (Lean `Head.words`): word addresses, and cells where it says so, of the main block.
mod head {
    pub const CALLS: usize = 2;
    pub const ABSORBED: usize = 4;
    pub const DRAWN: usize = 5;
    /// A cell, and the end.
    pub const SEGS: usize = 6;
    /// Cells.
    pub const FILE: usize = 8;
    pub const OUT: usize = 9;
    pub const EXPORTS: usize = 10;
    pub const TREES: usize = 13;
    pub const LANES: usize = 14;
    pub const COLUMNS: usize = 15;
    pub const PACKS: usize = 16;
    /// A cell.
    pub const STOP: usize = 17;
}

fn bad(what: &str) -> SemVmError {
    SemVmError::InvalidProgram(format!("a verifier's descriptor {what}"))
}

fn at(m: &[u64], i: usize) -> Result<u64, SemVmError> {
    m.get(i).copied().ok_or_else(|| bad("names a word past the block"))
}

fn value<F: ChallengeField>(m: &[u64], i: usize) -> Result<F, SemVmError> {
    let w = m.get(i..).and_then(|m| m.get(..F::WORDS)).ok_or_else(|| bad("names a value past the block"))?;
    let mut x = F::ZERO;
    for (out, limb) in x.words_mut().iter_mut().zip(w) {
        *out = GF2_64(*limb);
    }
    Ok(x)
}

impl<F: ChallengeField, const D: usize> MachineDescriptor<F, D> {
    /// A register starts on a power-of-two word boundary.
    const REGISTER: usize = F::WORDS.next_power_of_two();

    /// The descriptor in the file Lean writes (`verifier.desc`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SemVmError> {
        let words: Vec<u64> = bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes"))).collect();
        let magic = match (F::WORDS, D) {
            (3, 4) => MAGIC,
            (5, 6) => MAGIC320,
            _ => return Err(bad("has no such field or digest")),
        };
        let whole = words.len() >= 2 * BLOCK && bytes.len().is_multiple_of(8 * BLOCK) && words.first() == Some(&(magic + (words.len() / BLOCK) as u64));
        whole.then_some(Self { words, field: std::marker::PhantomData }).ok_or_else(|| bad("has another length than it says"))
    }

    pub fn words(&self) -> &[u64] {
        &self.words
    }

    fn head(&self, i: usize) -> usize {
        self.words[i] as usize
    }

    /// The duplex calls of the child's transcript: a block's length, and whether the call is drawn from.
    pub fn calls(&self) -> impl Iterator<Item = (usize, bool)> {
        self.words[self.head(head::CALLS)..self.head(head::CALLS + 1)].iter().map(|c| ((c & 0xFF) as usize, c >> 8 & 1 == 1))
    }

    /// The first words of the duplex state after the descriptor's blocks: what names the child's verifier.
    pub fn digest(&self) -> [u64; D] {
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

    /// The child's main block, from its streams: the words its transcript absorbs, those its calls expose, the exports and the
    /// trees' sponges ([`crate::solana_squared::step::last_wire::LastWireProof::streams`]). The out record is the descriptor's
    /// name and the statement. What a row says of words that do not hold is left to the book.
    pub fn main_block(&self, streams: &[Vec<u64>; 4]) -> Result<Vec<u64>, SemVmError> {
        let mut block = Vec::new();
        self.append_main_block(&mut block, streams)?;
        Ok(block)
    }

    /// Align the block to a register. All its word addresses are relative to the returned cell.
    /// The ledger appends each proof to the verifier heap using the VM layout.
    pub fn append_main_block(&self, heap: &mut Vec<u64>, streams: &[Vec<u64>; 4]) -> Result<u64, SemVmError> {
        let start = heap.len().next_multiple_of(Self::REGISTER);
        heap.resize(start + self.block_words(), 0);
        self.lay_out(&mut heap[start..], streams, |_, _| ())?;
        Ok(start as u64 / 2)
    }

    /// The value of every check on these streams, zero where it holds, for each of the child's programs in their order: the header's, the
    /// runs', the claim batch's and the opening's.
    #[cfg(any(test, feature = "deterministic-testing"))]
    #[doc(hidden)]
    pub fn checks(&self, streams: &[Vec<u64>; 4]) -> Result<Vec<Vec<F>>, SemVmError> {
        // The first record is of the ties, which are no program.
        let mut out = vec![Vec::new(); (self.head(head::SEGS + 1) - self.head(head::SEGS)) / RECORD - 1];
        self.lay_out(&mut vec![0; self.block_words()], streams, |record, x| out[record - 1].push(x))?;
        Ok(out)
    }

    /// [`Self::main_block`], telling `check` each check's value and the number of its segment's record.
    fn lay_out(&self, m: &mut [u64], streams: &[Vec<u64>; 4], check: impl FnMut(usize, F)) -> Result<(), SemVmError> {
        m.get_mut(..self.words.len()).ok_or_else(|| bad("is longer than its block"))?.copy_from_slice(&self.words);
        for (i, stream) in [head::ABSORBED, head::DRAWN, head::EXPORTS, head::TREES].into_iter().zip(streams) {
            let from = self.head(i);
            m.get_mut(from..from + stream.len()).ok_or_else(|| bad("has a stream out of its block"))?.copy_from_slice(stream);
        }
        // Bit `u` of column `64 l + b` is bit `b` of word `l` of the lane `u`.
        let (lanes, columns) = (self.head(head::LANES), self.head(head::COLUMNS));
        for u in 0..64 {
            for l in 0..F::WORDS {
                let w = at(m, lanes + F::WORDS * u + l)?;
                for b in 0..64 {
                    m[columns + 64 * l + b] |= (w >> b & 1) << u;
                }
            }
        }
        let out = 2 * self.head(head::OUT);
        m[out..out + D].copy_from_slice(&self.digest());
        self.fill(m, check)
    }

    /// Run the descriptor's segments: each one's loads, then its gates. The first segment's word checks give the packed values
    /// and the out record their words.
    fn fill(&self, m: &mut [u64], mut check: impl FnMut(usize, F)) -> Result<(), SemVmError> {
        let segs = self.head(head::SEGS)..self.head(head::SEGS + 1);
        let made = self.head(head::PACKS)..2 * self.head(head::FILE);
        for i in m[2 * segs.start + 4] as usize..m[2 * segs.start + 5] as usize {
            let (to, from) = (at(m, 2 * i)?, at(m, 2 * i + 1)?);
            let place = (to & ADDRESS) as usize;
            if made.contains(&place) {
                m[place] = if to >> FLAG & 1 == 1 { at(m, (from & ADDRESS) as usize)? } else { from };
            }
        }
        let mut file = 2 * self.head(head::FILE);
        for (record, s) in segs.step_by(RECORD).enumerate() {
            let r: [usize; 4] = [0, 1, 2, 3].map(|i| 2 * m[2 * s + i] as usize);
            let mut next = file;
            let mut set = |m: &mut [u64], x: F| -> Result<(), SemVmError> {
                let dst = m.get_mut(next..next + F::WORDS).ok_or_else(|| bad("has more registers than room"))?;
                for (w, x) in dst.iter_mut().zip(x.words()) {
                    *w = x.0;
                }
                next += Self::REGISTER;
                Ok(())
            };
            for i in r[0]..r[1] {
                let w = at(m, i)?;
                let from = (w & ADDRESS) as usize;
                let x = if w >> FLAG & 1 == 1 { F::from_gf64(GF2_64(at(m, from)?)) } else { value::<F>(m, from)? };
                set(m, x)?;
            }
            for i in r[2]..r[3] {
                let g = at(m, i)?;
                let reg = |shift: u32| value::<F>(m, file + Self::REGISTER * (g >> shift & 0x7_FFFF) as usize);
                let [k, s, t, z] = [57, 58, 59, 60].map(|i| g >> i & 1 == 1);
                let (mut factor, y, w) = (reg(0)?, reg(19)?, reg(38)?);
                if k {
                    factor += F::from_gf64(GF2_64(1));
                }
                if !s {
                    factor += y;
                }
                let mut x = if t { factor + w } else { factor * w };
                if s {
                    x += y;
                }
                if z {
                    check(record, x);
                } else {
                    set(m, x)?;
                }
            }
            file = next;
        }
        Ok(())
    }
}
