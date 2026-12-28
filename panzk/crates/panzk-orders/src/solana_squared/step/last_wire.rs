// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch's proof as the last proof takes it in.
//!
//! The last proof's table says that a verifier accepts a transparent proof, and hashes that proof's transcript and trees itself, so
//! the proof is made with the hash the table has rows for: the word duplex ([`dsig_binfield::BinTranscript::new`]) and
//! `TurboSHAKE256` trees, both one `Keccak-p[1600, 12]` a block. A table is of one circuit, so what is hashed has to be a function of
//! the opening's shape: the trees are opened by canopies and paths ([`OpeningEncoding::CanopyPaths`]), each query alone.
//!
//! [`LastWireProof::streams`] is the proof as the words the table holds, and [`Schedule`] says which call of the hash each word is of.
//! [`Room::last_wire_files`] is what the Lean emitter reads of a room: the shape of these proofs, so that the programs it writes are
//! of this proof's header. An [`super::l1::L1Proof`] is the same run proved for a program on L1 that hashes with Keccak-256.

use std::fmt::Write as _;

use dsig_binfield::merkle::BinMerkleHash;
use dsig_binfield::pcs::{OpenedCounts, OpenedFibers, OpeningEncoding, TreeOpening};
use dsig_binfield::{BinDigest, BinExt192, BinPcsParams, BinTarget, ChallengeField, GF2_64};
use dsig_field::binmerkle::bin_leaf_addr;
use dsig_field::duplex::DUPLEX_RATE;
use dsig_field::keccak::{DOMAIN_LEAF, DOMAIN_NODE, turboshake256};
use dsig_solana_wire::semvm::machine::varies;

use crate::sem_vm::{SemBinPcsPolicy, SemExecution, SemProveInput, SemProveOptions, SemTileCounts, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement, TableOpening};
use crate::transparent_child::{Form, HeaderParts, RunCursor, TransparentChildTrace, export_words};


pub mod hiding;

pub type E = BinExt192;

/// Everything the two child kinds share about a bound opening of one claim.
pub struct OpeningView<'a, F: SemField = E> {
    absorbed: &'a [u64],
    squeezed: &'a [[u64; DUPLEX_RATE]],
    lanes: usize,
    blocks: usize,
    header: usize,
    root: &'a BinDigest,
    pcs: &'a dsig_binfield::BinPcsProof<F>,
}

/// The opening of a proof for the last proof, at [`BinTarget::Common128`], or of a proof for a leaf of the cycle, at the target of the cycle's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LastOpening {
    pub shape: TableOpening,
    /// [`OpeningEncoding::CanopyPaths`] for a table. A merged opening hashes less, and how much depends on the places drawn.
    pub encoding: OpeningEncoding,
    pub target: BinTarget,
}

impl LastOpening {
    /// A batch's: rate `2^-8`, folds of 6 and then 5 variables at most, a last polynomial of 6, 20 bits of grinding. In the room
    /// `large` that is 29 queries of three trees, under canopies of 32 digests: a table chooses a path's end among those by products.
    pub const ROOM: Self = Self::paths(TableOpening { log_inv_rate: 8, final_vars: 6, grinding: 20, first_fold: 6, fold: 5 });

    pub const fn paths(shape: TableOpening) -> Self {
        Self { shape, encoding: OpeningEncoding::CanopyPaths, target: BinTarget::Common128 }
    }

    /// A batch's that a leaf of the cycle checks: [`Self::ROOM`]'s shape at `Classical128`, for a proof over `GF(2^320)`.
    pub const CYCLE: Self = Self { target: BinTarget::Classical128, ..Self::ROOM };

    pub fn policy(&self) -> SemBinPcsPolicy<E> {
        self.policy_over()
    }

    /// The same opening of a proof over `F`.
    pub fn policy_over<F: SemField>(&self) -> SemBinPcsPolicy<F> {
        SemBinPcsPolicy::table(self.target, self.shape).with_encoding(self.encoding).over()
    }
}

/// Words of a row of the last proof's table that hold a stream's words, and the values of three words it has room for.
pub const STREAM_ROW: usize = 25;
pub const ROW_VALUES: usize = STREAM_ROW / E::WORDS;

/// A run proved for the last proof.
#[derive(Clone, Debug)]
pub struct LastWireProof<F: SemField = E> {
    /// The book the run is of.
    pub program: &'static SemVmProgram,
    pub statement: SemVmStatement,
    pub proof: SemVmBinPcsProof<F>,
    pub opening: LastOpening,
}

/// A block or more that a tree's sponge absorbs, in the order the verifier hashes them ([`Schedule`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeCall {
    /// A node above the canopy's: its children are two of the canopy's digests, which the proof gives, or the digests of the calls
    /// `below` and `below + 1`.
    Canopy { tree: usize, level: usize, index: usize, below: Option<usize> },
    /// The fiber a query reads, `words` words, at level 0. After the first tree one symbol of it is what the query's fiber of the tree
    /// before folds to: the one at the low bits of that fiber's place.
    Leaf { query: usize, tree: usize, words: usize },
    /// A step of a path: the digest of the call `below`, the call before, and a sibling the proof gives. The digest is the left child
    /// where the bit `bit` of the query's drawn place is zero.
    Node { query: usize, tree: usize, level: usize, below: usize, bit: usize },
}

/// A tree of the opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tree {
    /// A query's leaf in it is the query's drawn place without its low `shift` bits.
    pub shift: usize,
    pub height: usize,
    /// The depth of the canopy, whose node over a query's leaf is at the place's top `canopy` bits: the same in every tree that is as
    /// high as its canopy is deep.
    pub canopy: usize,
    /// The words of a fiber.
    pub fiber: usize,
    /// Where the transcript absorbs its root.
    pub root: usize,
}

/// What a verifier of proofs of one shape hashes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    /// The duplex's calls: the words of the first stream each takes, at most 16, and whether it is drawn from. The `i`-th that is has
    /// the words `17 i .. 17 i + 17` of the second stream.
    pub duplex: Vec<(usize, bool)>,
    /// Words of a digest.
    pub digest: usize,
    /// The places the queries draw: the first one's word of the second stream, which the others follow, and the bits of a place, the
    /// word's low ones.
    pub places: (usize, usize),
    pub queries: usize,
    pub trees: Vec<Tree>,
    /// The fourth stream has of each its words and then the 17 its last permutation leaves first, whose first are its digest.
    pub calls: Vec<TreeCall>,
}

impl TreeCall {
    /// The words its sponge absorbs, the address among them.
    pub fn words(&self, digest: usize) -> usize {
        match self {
            // The two children, the tree, the level and the index.
            Self::Canopy { .. } | Self::Node { .. } => 2 * digest + 3,
            // The fiber, and the tree and the index in one word.
            Self::Leaf { words, .. } => words + 1,
        }
    }

    /// The permutations its sponge takes: a block is 17 words and the last one has 16 at most, a word being left to the padding's end.
    pub fn permutations(&self, digest: usize) -> usize {
        self.words(digest) / DUPLEX_RATE + 1
    }
}

/// The trees of an opening and the calls that check them, `roots` being where the transcript absorbs the trees' roots.
fn tree_calls(words: usize, p: &BinPcsParams, roots: &[usize]) -> (Vec<Tree>, Vec<TreeCall>) {
    let heights = p.stage_leaf_bits();
    let trees: Vec<Tree> = (0..heights.len())
        .map(|s| Tree {
            shift: heights[0] - heights[s],
            height: heights[s],
            canopy: p.canopy_depth(heights[s]),
            fiber: (if s == 0 { 1 } else { words }) << p.fold_schedule[s],
            root: roots[s],
        })
        .collect();
    let mut calls = Vec::new();
    for (tree, t) in trees.iter().enumerate() {
        for d in (0..t.canopy).rev() {
            let below = (d + 1 < t.canopy).then(|| calls.len() - (2 << d));
            calls.extend((0..1 << d).map(|index| TreeCall::Canopy { tree, level: t.height - d, index, below: below.map(|b| b + 2 * index) }));
        }
    }
    for query in 0..p.queries {
        for (tree, t) in trees.iter().enumerate() {
            calls.push(TreeCall::Leaf { query, tree, words: t.fiber });
            calls.extend((1..=t.height - t.canopy).scan(calls.len() - 1, |below, level| {
                *below += 1;
                Some(TreeCall::Node { query, tree, level, below: *below - 1, bit: t.shift + level - 1 })
            }));
        }
    }
    (trees, calls)
}

/// The words of a digest of `n` words.
fn digest_words(d: &BinDigest, n: usize) -> impl Iterator<Item = u64> + '_ {
    d.chunks_exact(8).take(n).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes")))
}

/// The permutations of a proof's verifier, by what they are for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Permutations {
    /// The duplex's calls. One that takes words of two parts is of the first.
    pub header: usize,
    pub runs: usize,
    pub claim_batch: usize,
    pub opening: usize,
    pub leaves: usize,
    /// The nodes of the paths, or all of a merged opening's.
    pub nodes: usize,
    pub canopies: usize,
}

impl Permutations {
    pub fn transcript(&self) -> usize {
        self.header + self.runs + self.claim_batch + self.opening
    }

    pub fn trees(&self) -> usize {
        self.leaves + self.nodes + self.canopies
    }

    pub fn total(&self) -> usize {
        self.transcript() + self.trees()
    }

    /// The trees' under `p`. Of a merged opening, for what the proof opened.
    pub fn of_trees(p: &BinPcsParams, opened: Option<&[OpenedCounts]>) -> Self {
        Self::of_trees_over(E::WORDS, p, opened)
    }

    /// The same of a proof whose values are `words` words.
    pub fn of_trees_over(words: usize, p: &BinPcsParams, opened: Option<&[OpenedCounts]>) -> Self {
        let dw = p.digest_width().words();
        let mut out = Self::default();
        let (trees, calls) = tree_calls(words, p, &vec![0; p.fold_schedule.len()]);
        if let Some(opened) = opened {
            for (t, o) in trees.iter().zip(opened) {
                out.leaves += o.fibers * TreeCall::Leaf { query: 0, tree: 0, words: t.fiber }.permutations(dw);
                // Every node takes two digests and leaves one, and the last is the root.
                out.nodes += o.fibers + o.siblings - 1;
            }
            return out;
        }
        for c in &calls {
            let n = c.permutations(dw);
            match c {
                TreeCall::Canopy { .. } => out.canopies += n,
                TreeCall::Leaf { .. } => out.leaves += n,
                TreeCall::Node { .. } => out.nodes += n,
            }
        }
        out
    }
}

impl LastWireProof {
    /// Prove the run `exec` of `program` in a room of the counts `room`.
    pub fn of(program: &'static SemVmProgram, exec: SemExecution, opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32]) -> Result<Self, SemVmError> {
        Self::over(program, exec, opening, room, entropy)
    }
}

impl<F: SemField> LastWireProof<F> {
    /// Prove the run `exec` of `program` in a room of the counts `room`, over `F`.
    pub fn over(program: &'static SemVmProgram, exec: SemExecution, opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32]) -> Result<Self, SemVmError> {
        let (statement, table) = program.assemble_owned_with_room(exec, room)?;
        let proof = program.prove(SemProveInput::PlainTable { statement: &statement, table }, &SemProveOptions::new(opening.policy_over::<F>(), entropy))?;
        Ok(Self { program, statement, proof, opening })
    }

    /// The native verifier's check of the proof.
    pub fn verify(&self) -> Result<(), SemVmError> {
        self.program.verify(&self.statement, &self.proof, &self.opening.policy_over::<F>())
    }

    /// What the native verifier does to the transcript: every word it absorbs, every block it is given to draw from, and its calls. It
    /// accepts the proof.
    pub fn transcript(&self) -> Result<TransparentChildTrace<F>, SemVmError> {
        self.program.record_binpcs_child(&self.statement, &self.opening.policy_over::<F>(), &self.proof)
    }

    /// The opening's parameters.
    pub fn params(&self) -> Result<BinPcsParams, SemVmError> {
        let layout = self.program.build_plain_layout(&self.proof.trace_shape)?;
        self.opening.policy_over::<F>().params(&layout).map_err(SemVmError::Opening)
    }

    pub fn recorded(&self) -> Result<(TransparentChildTrace<F>, dsig_binfield::pcs::BoundStatement, HeaderParts), SemVmError> {
        self.program.record_binpcs_header(&self.statement, &self.opening.policy_over::<F>(), &self.proof, |p, layout, bytes| {
            Form::parts(p, layout, bytes.len())
        })
    }

    /// What the proof's verifier hashes.
    pub fn schedule(&self) -> Result<Schedule, SemVmError> {
        let (t, bound, parts) = self.recorded()?;
        self.schedule_of(&t, bound.params(), &parts)
    }

    fn schedule_of(&self, t: &TransparentChildTrace<F>, p: &BinPcsParams, parts: &HeaderParts) -> Result<Schedule, SemVmError> {
        self.view(t, parts).schedule(p, t.calls.clone())
    }

    pub fn view<'a>(&'a self, t: &'a TransparentChildTrace<F>, parts: &HeaderParts) -> OpeningView<'a, F> {
        OpeningView {
            absorbed: &t.absorbed, squeezed: &t.squeezed, lanes: t.opening_start.absorbed, blocks: t.opening_start.squeeze_blocks,
            header: parts.iter().map(|part| part.1).sum(), root: &self.proof.opening.commitment.root, pcs: &self.proof.opening.pcs,
        }
    }
}

impl<F: SemField> OpeningView<'_, F> {
    pub fn schedule(&self, p: &BinPcsParams, duplex: Vec<(usize, bool)>) -> Result<Schedule, SemVmError> {
        let bad = |what: &str| SemVmError::Opening(what.into());
        if p.encoding != OpeningEncoding::CanopyPaths {
            return Err(bad("what a merged opening hashes is of the places drawn, not of its shape"));
        }
        let dw = p.digest_width().words();
        // The first root ends the header. Another follows the rounds of its stage: four values each, after the lanes'.
        let header = self.header;
        let mut at = self.lanes + 64 * F::WORDS;
        let mut roots = vec![header - dw];
        for k in &p.fold_schedule[..p.fold_schedule.len() - 1] {
            at += 4 * F::WORDS * k;
            roots.push(at);
            at += dw;
        }
        let given = [self.root].into_iter().chain(&self.pcs.inner_roots);
        if self.pcs.inner_roots.len() + 1 != roots.len() || !roots.iter().zip(given).all(|(at, root)| {
            self.absorbed.get(*at..*at + dw).is_some_and(|ws| ws.iter().copied().eq(digest_words(root, dw)))
        }) {
            return Err(bad("the transcript has the roots elsewhere"));
        }
        // A block for the two coins, one a round, and those of the places, whose first word is the grinding's.
        let drawn = self.blocks + 1 + p.word_vars;
        if self.squeezed.len() != drawn + (1 + p.queries).div_ceil(DUPLEX_RATE) {
            return Err(bad("the transcript draws the places elsewhere"));
        }
        let (trees, calls) = tree_calls(F::WORDS, p, &roots);
        Ok(Schedule { duplex, digest: dw, places: (DUPLEX_RATE * drawn + 1, trees[0].height), queries: p.queries, trees, calls })
    }

    /// The fourth stream under `s`, from the proof and what its transcript draws. Every
    /// path ends in the canopy and every canopy in its root.
    pub fn opened(&self, s: &Schedule, p: &BinPcsParams) -> Result<Vec<u64>, SemVmError> {
        let refused = |what: String| SemVmError::Opening(what);
        let (pcs, dw) = (self.pcs, s.digest);
        let hash = BinMerkleHash::turboshake(p.digest_width());
        let coin = |block: usize, at: usize| F::from_words(&self.squeezed[block][at..at + F::WORDS].iter().map(|w| GF2_64(*w)).collect::<Vec<_>>());
        let folds: Vec<(F, F)> = (0..p.total_folds()).map(|i| self.blocks + 1 + i).map(|b| (coin(b, 0), coin(b, F::WORDS))).collect();
        let drawn = self.squeezed.as_flattened();
        let places: Vec<usize> = drawn[s.places.0..][..s.queries].iter().map(|w| (w & ((1 << s.places.1) - 1)) as usize).collect();
        // Each query's fibers, the folded symbols in their places.
        let subspaces = p.subspaces(p.word_vars + 1);
        let fibers = places
            .iter()
            .enumerate()
            .map(|(q, place)| {
                let one: Vec<TreeOpening<F>> = pcs
                    .openings
                    .iter()
                    .map(|o| {
                        let (base, ext) = (o.base_fibers.len() / s.queries, o.ext_fibers.len() / s.queries);
                        TreeOpening { base_fibers: o.base_fibers[q * base..][..base].to_vec(), ext_fibers: o.ext_fibers[q * ext..][..ext].to_vec(), siblings: Vec::new() }
                    })
                    .collect();
                OpenedFibers::rebuild_openings(p, &one, vec![*place], &folds, &subspaces).map_err(|e| refused(format!("query {q}: {e:?}")))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let mut out = Vec::new();
        let mut digests: Vec<BinDigest> = Vec::with_capacity(s.calls.len());
        for c in &s.calls {
            let node = |tree: usize, level: usize, index: usize, l: &BinDigest, r: &BinDigest| {
                let words: Vec<u64> = digest_words(l, dw).chain(digest_words(r, dw)).chain([tree as u64, level as u64, index as u64]).collect();
                (words, hash.hash_node(tree as u64, level as u32, index as u64, l, r))
            };
            let (words, digest) = match *c {
                TreeCall::Canopy { tree, level, index, below } => {
                    let [l, r] = [0, 1].map(|i| below.map_or_else(|| &pcs.canopies[tree][2 * index + i], |b| &digests[b + i]));
                    node(tree, level, index, l, r)
                }
                TreeCall::Leaf { query, tree, .. } => {
                    let at = (places[query] >> s.trees[tree].shift) as u64;
                    let (mut words, digest): (Vec<u64>, _) = if tree == 0 {
                        let n = s.trees[0].fiber;
                        let fiber = &pcs.openings[0].base_fibers[query * n..][..n];
                        (fiber.iter().map(|x| x.0).collect(), hash.hash_field_leaf(0, at, fiber))
                    } else {
                        let fiber = &fibers[query].stages[tree].fibers;
                        (fiber.iter().flat_map(|x| x.words().iter().map(|w| w.0)).collect(), hash.hash_field_leaf(tree as u64, at, fiber))
                    };
                    words.push(bin_leaf_addr(tree as u64, at));
                    (words, digest)
                }
                TreeCall::Node { query, tree, level, below, bit } => {
                    let steps = s.trees[tree].height - s.trees[tree].canopy;
                    let sibling = &pcs.openings[tree].siblings[query * steps + level - 1];
                    let [l, r] = if places[query] >> bit & 1 == 0 { [&digests[below], sibling] } else { [sibling, &digests[below]] };
                    node(tree, level, places[query] >> (bit + 1), l, r)
                }
            };
            let message: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let mut state = [0u8; 8 * DUPLEX_RATE];
            turboshake256(&message, if matches!(c, TreeCall::Leaf { .. }) { DOMAIN_LEAF } else { DOMAIN_NODE }, &mut state);
            if state[..8 * dw] != digest[..8 * dw] {
                return Err(refused("the digest is not of the call's words".into()));
            }
            out.extend(words);
            out.extend(state.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))));
            digests.push(digest);
        }
        // The ends: a canopy's last call is its root, a path's last the canopy's node over it.
        let mut first = 0;
        for (i, tree) in s.trees.iter().enumerate() {
            let root = if tree.canopy == 0 { pcs.canopies[i][0] } else { digests[first + (1 << tree.canopy) - 2] };
            if !digest_words(&root, dw).eq(self.absorbed[tree.root..][..dw].iter().copied()) {
                return Err(refused(format!("the canopy of tree {i} is not its root's")));
            }
            first += (1 << tree.canopy) - 1;
        }
        for (i, c) in s.calls.iter().enumerate().skip(first) {
            let (TreeCall::Leaf { query, tree, .. } | TreeCall::Node { query, tree, .. }) = *c else { continue };
            let last = !matches!(s.calls.get(i + 1), Some(TreeCall::Node { .. }));
            let of = &s.trees[tree];
            if last && digests[i] != pcs.canopies[tree][places[query] >> (of.shift + of.height - of.canopy)] {
                return Err(refused(format!("query {query} of tree {tree} is not under its canopy")));
            }
        }
        Ok(out)
    }

    /// The values the opening's program is given beside the proof's words (`PanZk.Zkvm.TransparentOpeningNative`): the drawn words from the
    /// grinding's on, as many as make whole values, taken apart. First each bit below a place's bits, word after word (Lean `bitAt`), then
    /// of each value of three words its bits at each position above, one a word (`highAt`).
    fn given_at(&self, s: &Schedule, exports: &[u64]) -> Result<Vec<Vec<u64>>, SemVmError> {
        let bits = s.places.1;
        // The grinding word and every query must be drawn. A final
        // *partial* value also loads at most two non-query words. In
        // TransparentMachineChild.descriptor the next cell after the
        // aligned draws starts the exports. Mirror exactly those words.
        let words = given_words(F::WORDS, self.squeezed.as_flattened(), s.places.0, s.queries, exports)?;
        let low = words.iter().flat_map(|w| (0..bits).map(move |i| (0..F::WORDS).map(|l| if l == 0 { w >> i & 1 } else { 0 }).collect()));
        let high = words.chunks_exact(F::WORDS).flat_map(|v| (bits..64).map(move |i| v.iter().map(|w| w >> i & 1).collect::<Vec<_>>()));
        Ok(low.chain(high).collect())
    }

    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn given(&self, s: &Schedule) -> Result<Vec<Vec<u64>>, SemVmError> {
        self.given_at(s, &[])
    }

    fn append_given(&self, exports: &mut Vec<u64>, s: &Schedule) -> Result<(), SemVmError> {
        // The last value's zero word is read by nothing, so it takes no row.
        exports.pop();
        for row in self.given_at(s, exports)?.chunks(STREAM_ROW / F::WORDS) {
            exports.resize(exports.len().next_multiple_of(STREAM_ROW), 0);
            exports.extend(row.iter().flatten());
        }
        Ok(())
    }
}

fn given_words(width: usize, draws: &[u64], first: usize, queries: usize, exports: &[u64]) -> Result<Vec<u64>, SemVmError> {
    let bad = || SemVmError::Opening("a query or its final value is outside the opening streams".into());
    let start = first.checked_sub(1).ok_or_else(bad)?;
    let end = first.checked_add(queries).ok_or_else(bad)?;
    let mut words = draws.get(start..end).ok_or_else(bad)?.to_vec();
    let target = words.len().next_multiple_of(width);
    for i in end..end + (target - words.len()) {
        words.push(if i < draws.len() {
            draws[i]
        } else if i == draws.len() && i % 2 == 1 {
            0
        } else {
            *exports.get(i - draws.len().next_multiple_of(2)).ok_or_else(bad)?
        });
    }
    Ok(words)
}

#[test]
fn last_partial_value_tracks_the_aligned_export_boundary() {
    let draws: Vec<u64> = (1..=34).collect();
    let tail = [81, 91];
    assert_eq!(&given_words(3, &draws, 1, 33, &tail).unwrap()[33..], &[34, 81, 91]);
    assert_eq!(&given_words(3, &draws[..33], 3, 30, &tail).unwrap()[30..], &[33, 0, 81]);
    assert_eq!(&given_words(3, &draws, 1, 31, &tail).unwrap()[31..], &[32, 33]);
    assert!(given_words(3, &draws, 1, 34, &tail).is_err());
    assert!(given_words(3, &draws, 1, 33, &[81]).is_err());
}

impl<F: SemField> LastWireProof<F> {
    /// The four streams the last proof's rows are over: the words the transcript absorbs, from its header on; the words its calls
    /// expose, seventeen for each that is drawn from; what one program hands another; and the trees' calls ([`Schedule::calls`]). The
    /// third has the claims of the runs and of their batch ([`TransparentChildTrace::exports`]), the bits of each word of the statement
    /// that varies, a value each, and from the next row of the table on the values the opening's program is given, eight a row of 25 words.
    pub fn streams(&self) -> Result<[Vec<u64>; 4], SemVmError> {
        let (t, bound, parts) = self.recorded()?;
        let p = bound.params();
        let s = self.schedule_of(&t, p, &parts)?;
        let view = self.view(&t, &parts);
        let trees = view.opened(&s, p)?;
        let mut exports = t.exports().0;
        let at = parts[..4].iter().map(|p| p.1).sum::<usize>() + STATEMENT_AT;
        // The words of every statement, and the step book's arguments and outputs.
        let words = 15 + self.statement.args.len() + self.statement.outs.len();
        for (_, w) in t.absorbed[at..].iter().enumerate().filter(|(i, _)| varies(*i, words)) {
            for b in 0..64 {
                exports.push(w >> b & 1);
                exports.resize(exports.len() + export_words(F::WORDS) - 1, 0);
            }
        }
        view.append_given(&mut exports, &s)?;
        Ok([t.absorbed, t.squeezed.into_flattened(), exports, trees])
    }

    /// The files of [`Room::last_wire_files`], of this proof. After the lines every shape has, `shape.txt` has a line each of
    /// `opening_log_inv_rate`, `opening_grinding_bits`, `opening_queries`, `opening_canopy_depth` (one for all trees), `opening_folds`,
    /// `opening_final_vars` and `opening_digest_words`.
    pub fn files(&self) -> Result<Vec<(&'static str, String)>, SemVmError> {
        let policy = self.opening.policy_over::<F>();
        let (t, bound, form) = self.program.record_binpcs_header(&self.statement, &policy, &self.proof, |p, layout, bytes| {
            Form::render(self.program, &policy, &self.statement, &self.proof.trace_shape, p, layout, bytes)
        })?;
        let p = bound.params();
        self.schedule_of(&t, p, &form.header_parts)?;
        let mut files = form.fixture_files(&t, self.proof.to_bytes().len())?;
        files.push(runs_file(&t));
        opening_shape(&mut files.iter_mut().find(|f| f.0 == "shape.txt").expect("a shape has one").1, p)?;
        Ok(files)
    }

    /// The permutations of the proof's verifier.
    pub fn permutations(&self) -> Result<Permutations, SemVmError> {
        let (t, bound, ()) = self.program.record_binpcs_header(&self.statement, &self.opening.policy_over::<F>(), &self.proof, |_, _, _| ())?;
        let p = bound.params();
        let opened = (self.opening.encoding == OpeningEncoding::Merged).then(|| OpenedCounts::of(p, &self.proof.opening.pcs));
        // The words pending at a cursor are of a call that is not made yet.
        let calls = |c: &RunCursor| c.calls + usize::from(c.pending > 0);
        let runs = calls(t.runs.first().unwrap_or(&t.end));
        let (end, opening) = (calls(&t.end), calls(&t.opening_start));
        Ok(Permutations { header: runs, runs: end - runs, claim_batch: opening - end, opening: t.calls.len() - opening, ..Permutations::of_trees_over(F::WORDS, p, opened.as_deref()) })
    }
}

impl Schedule {
    /// The words of the fourth stream.
    pub fn tree_words(&self) -> usize {
        self.calls.iter().map(|c| c.words(self.digest) + DUPLEX_RATE).sum()
    }
}


fn opening_shape(shape: &mut String, p: &BinPcsParams) -> Result<(), SemVmError> {
    let heights = p.stage_leaf_bits();
    let canopy = p.canopy_depth(heights[0]);
    if heights.iter().any(|&h| p.canopy_depth(h) != canopy) {
        return Err(SemVmError::Opening("a tree lower than its canopy is deep".into()));
    }
    let folds: Vec<String> = p.fold_schedule.iter().map(usize::to_string).collect();
    writeln!(shape, "opening_log_inv_rate {}\nopening_grinding_bits {}\nopening_queries {}\nopening_canopy_depth {canopy}", p.log_inv_rate, p.pow_bits, p.queries).unwrap();
    writeln!(shape, "opening_folds {}\nopening_final_vars {}\nopening_digest_words {}", folds.join(" "), p.final_vars, p.digest_width().words()).unwrap();
    Ok(())
}

use crate::sem_vm::SemField;
pub const STATEMENT_AT: usize = 9;
pub fn runs_file<E: SemField>(trace: &TransparentChildTrace<E>) -> (&'static str, String) {
    let line = |of: String, words: &[u64]| [of].into_iter().chain(words.iter().map(u64::to_string)).collect::<Vec<_>>().join(" ") + "\n";
    let mut runs: String = trace.run_shapes.iter().map(|(run, family, words)| line(format!("{run} {family}"), words)).collect();
    runs += &line("end closing".into(), &trace.closing_parameters());
    ("runs.txt", runs)
}
