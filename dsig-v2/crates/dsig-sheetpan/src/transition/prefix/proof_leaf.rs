// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leaf that checks a whole transparent proof ([`super::leaf_rows::Recorded::proof`]).
//!
//! `PanZk.Zkvm.CycleLeafEmit` writes both files of a shape of proofs over `GF(2^320)`: the piece, which is every row, link and
//! padding rule of the verifier, and its transcript with the places a prover finds the words at. The leaf defers nothing: it
//! evaluates the child key's weight itself, so its carry is the neutral one and a receiver needs no map beside the cycle's keys.
//!
//! What the key says is the piece and the transcript's schedule. The rest of the second file, and [`fill`], only write a witness.
use crate::lean_piece::Template;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::keccak_p12;
use dsig_slab::{Layout, SegId};

type R<T> = Result<T, String>;

/// `SCL1`.
const MAGIC: u64 = 0x314c_4353;
/// Variables of the segment of the rows: `2^17` slots (`CycleLeafWires.slotVars`).
pub(super) const VARS: usize = 26;
/// Variables of a second segment of rows, for the programs of the verifier that the first has no room for, and the address of its
/// first word (`CycleLeafWires.more`).
pub(super) const MORE_VARS: usize = VARS - 2;
const MORE: usize = 1 << (VARS - 6);
const RATE: usize = 17;
/// Words of a Keccak instance's lane.
const LANE: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ev {
    Absorb { base: usize, n: usize },
    Word(u64),
    Draw { base: usize, n: usize },
    Close,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sponge {
    at: usize,
    words: usize,
    domain: u64,
    first: usize,
    stride: usize,
}

/// The segments of a leaf's rows.
#[derive(Clone, Copy, Debug)]
pub(super) struct Segments {
    pub rows: SegId,
    pub more: Option<SegId>,
}

/// The four streams of a proof's verifier: absorbed, drawn, handed between programs, and the trees' sponges.
pub type Streams = [Vec<u64>; 4];

#[derive(Clone, PartialEq, Eq)]
pub(super) struct ProofLeaf {
    piece: Vec<u8>,
    pub state: usize,
    /// Keccak instances of its trees.
    pub instances: usize,
    /// Whether it has rows in the second segment.
    pub more: bool,
    events: Vec<Ev>,
    /// `(address, stream, offset, count)`.
    fills: Vec<[usize; 4]>,
    sponges: Vec<Sponge>,
}

impl std::fmt::Debug for ProofLeaf {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ProofLeaf({} bytes, {} events)", self.piece.len(), self.events.len())
    }
}

/// The words of a file that Lean's `CycleLeafEmit.short` writes, seven bits a byte. One way to write a word: no byte too many.
fn long(bytes: &[u8]) -> R<Vec<u64>> {
    let mut out = vec![];
    let (mut w, mut shift) = (0u64, 0);
    for &b in bytes {
        let low = u64::from(b & 127);
        if shift > 63 || low << shift >> shift != low || (b == 0 && shift > 0) {
            return Err("a leaf's word is not in its short form".into());
        }
        w |= low << shift;
        shift += 7;
        if b < 128 {
            out.push(w);
            (w, shift) = (0, 0);
        }
    }
    if shift == 0 { Ok(out) } else { Err("a leaf's file ends in a word".into()) }
}

impl ProofLeaf {
    pub fn decode(piece: Vec<u8>, schedule: &[u8]) -> R<Self> {
        let ws = long(schedule)?;
        let mut rest = &ws[..];
        let mut take = |n: usize| -> R<&[u64]> {
            let (a, b) = rest.split_at_checked(n).ok_or("short leaf schedule")?;
            rest = b;
            Ok(a)
        };
        let [magic, state, instances, more, events] = take(5)?.try_into().unwrap();
        if magic != MAGIC {
            return Err("not an SCL1 schedule".into());
        }
        let table = |n: u64, width: usize| (n as usize).checked_mul(width).ok_or("leaf schedule size");
        let events = take(table(events, 3)?)?
            .chunks_exact(3)
            .map(|e| match (e[0], e[1], e[2] as usize) {
                (0, base, n) => Ok(Ev::Absorb { base: base as usize, n }),
                (1, w, 0) => Ok(Ev::Word(w)),
                (2, base, n) => Ok(Ev::Draw { base: base as usize, n }),
                (3, 0, 0) => Ok(Ev::Close),
                _ => Err("leaf schedule step".to_string()),
            })
            .collect::<R<Vec<_>>>()?;
        let n = take(1)?[0];
        let fills = take(table(n, 4)?)?.chunks_exact(4).map(|c| core::array::from_fn(|i| c[i] as usize)).collect();
        let n = take(1)?[0];
        let sponges = take(table(n, 5)?)?
            .chunks_exact(5)
            .map(|c| Sponge { at: c[0] as usize, words: c[1] as usize, domain: c[2], first: c[3] as usize, stride: c[4] as usize })
            .collect();
        if !rest.is_empty() {
            return Err("leaf schedule has trailing words".into());
        }
        Ok(Self { piece, state: state as usize, instances: instances as usize, more: more > 0, events, fills, sponges })
    }

    /// The words of the table that `n` words from an address on are.
    fn range(layout: &Layout, segs: Segments, address: usize, n: usize) -> R<(SegId, usize, std::ops::Range<usize>)> {
        let (seg, at) = if address < MORE { (segs.rows, address) } else { (segs.more.ok_or("no second segment of a leaf's rows")?, address - MORE) };
        let whole = layout.word_range(seg);
        if at + n > whole.len() {
            return Err("a leaf's word past its segment".into());
        }
        Ok((seg, at, whole.start + at..whole.start + at + n))
    }

    /// Put the streams' words where the rows read them.
    pub fn assign(&self, layout: &Layout, segs: Segments, streams: &Streams, words: &mut [u64]) -> R<()> {
        for &[to, stream, from, n] in &self.fills {
            let src = streams.get(stream).and_then(|s| s.get(from..from + n)).ok_or("a proof's stream is short")?;
            words[Self::range(layout, segs, to, n)?.2].copy_from_slice(src);
        }
        Ok(())
    }

    /// Replay the proof's transcript from the zero state, from the words of the rows' segments and into them.
    pub fn transcript(&self, layout: &Layout, segs: Segments, words: &mut [u64], tape: &mut TranscriptRecorder, dst: &mut Vec<SqueezeDstSpan>) -> R<()> {
        tape.restart_bare();
        for &e in &self.events {
            match e {
                Ev::Absorb { base, n } => {
                    let (seg, at, range) = Self::range(layout, segs, base, n)?;
                    tape.absorb_witness_words(seg, at, &words[range]);
                }
                Ev::Word(w) => tape.absorb_const_word(w),
                Ev::Close => tape.align(),
                Ev::Draw { base, n } => {
                    let (seg, base_word, range) = Self::range(layout, segs, base, n)?;
                    dst.push(SqueezeDstSpan {
                        sqz_word_offset: tape.squeezed_words(),
                        sqz_word_stride: 0,
                        seg,
                        base_word,
                        stride_words: 0,
                        count: 1,
                        elem_words: n,
                    });
                    for w in &mut words[range] {
                        *w = tape.draw_word().0;
                    }
                }
            }
        }
        Ok(())
    }

    /// The trees' instances from `first` on in the Keccak table `tree`, inputs in its first half and outputs in its second.
    fn fill(&self, streams: &Streams, first: usize, tree: &mut [u64]) -> R<()> {
        let half = tree.len() / 2;
        for s in &self.sponges {
            let message = streams[3].get(s.at..s.at + s.words).ok_or("a proof's trees are short")?;
            let mut state = [0u64; 25];
            for b in 0..=s.words / RATE {
                let block = &message[b * RATE..s.words.min((b + 1) * RATE)];
                state.iter_mut().zip(block).for_each(|(x, w)| *x ^= w);
                if b == s.words / RATE {
                    state[block.len()] ^= s.domain;
                    state[RATE - 1] ^= 1 << 63;
                }
                let at = LANE * (first + s.first + b * s.stride);
                tree.get_mut(at..at + 25).ok_or("a leaf's instance past the table")?.copy_from_slice(&state);
                keccak_p12(&mut state);
                tree.get_mut(half + at..half + at + 25).ok_or("a leaf's instance past the table")?.copy_from_slice(&state);
            }
        }
        Ok(())
    }

    /// Register the piece: the rows' segments, the Keccak table `tree` from instance `first` on, and the program's with the state at `ports`.
    #[allow(clippy::too_many_arguments)]
    pub fn install(
        &self, layout: &Layout, segs: Segments, [tree, work]: [SegId; 2], first: usize, limit: usize, ports: &[usize], streams: Option<&Streams>,
        words: &mut [u64], spec: &mut UnifiedStepSpec,
    ) -> R<()> {
        if ports.len() != self.state || first + self.instances > limit {
            return Err(format!("a leaf of {} words of state and {} instances: {} and {}", self.state, self.instances, ports.len(), limit - first));
        }
        if let Some(streams) = streams {
            self.fill(streams, first, &mut words[layout.word_range(tree)])?;
        }
        let params: Vec<u64> = std::iter::once(first).chain(ports.iter().copied()).map(|x| x as u64).collect();
        Template::decode(&long(&self.piece)?.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>())?.piece(&params)?.install(layout, &[&[segs.rows, tree, work][..], segs.more.as_slice()].concat(), words, spec)
    }
}
