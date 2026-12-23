// SPDX-License-Identifier: AGPL-3.0-or-later
//! A span of Samasika blocks as one proof, from blocks anybody can check.
//!
//! **A win is shown.** A producer's key ([`SlotKeys`]) is the root of a tree with one leaf a slot, bound to a span of 64 epochs. The
//! leaf of a slot is `H(rho, w)`: `rho` is the slot's secret and `w` a one-time signing key of 128 hash chains. The output for the
//! slot is `H(rho, H(tag | slot, seed))`. Nobody else can tell whether the producer wins a slot until they make its block, and then
//! they show `rho`, the leaf's path, the key's place in L1's stake table and a signature under `w` of the block's two roots: a
//! [`Seal`], some 5.8 kB. Checking it is about 400 calls of the hash and needs no proof (the indexed VRF of ePrint 2022/993, with its
//! authentication). A slot's leaf is used once, so a key whose secrets for past slots are erased cannot sign for them again.
//!
//! **A span is one run.** The program is Lean's `PanZk.Zkvm.Samasika.Book.samasikaSpanBook`: a lane a block, and the root after one
//! block is the root before the next. Whoever holds the blocks proves any number of them ([`prove`]), and a reader of the proof
//! ([`SpanProof::verify`]) holds the two headers at its ends and the tape: for each block the ledger's root before and after it and
//! the stakes an epoch's first block took in (Lean `samasikaSpan_sound`). Two spans that meet at a header are one span, proved
//! from the blocks of both (Lean `Run.append`).
//!
//! The rule that derives a slot's secrets from a producer's ([`Secret`]) is not the program's: the program reads what a [`Seal`]
//! shows.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinTarget, Destination};
use zeroize::{Zeroize, ZeroizeOnDrop};

use super::{Block, FUEL, Header, Params, SSQ, STAKE_DEPTH, StakeTable, Summary, VRF, VrfPublicKey, ZERO, threshold_check, units};
use crate::solana_squared::step::{Root, h};
use crate::sem_vm::{SemBinPcsPolicy, SemExecution, SemOutcome, SemProveOptions, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement, StateAbi};

/// Levels of a key's tree (Lean `keyDepth`): `2^20` leaves for each of 64 epochs.
pub const KEY_DEPTH: usize = 26;
/// Chains of a one-time key (Lean `wotsChains`): two bits of the message each.
pub const CHAINS: usize = 128;
/// What the digits of a signed message add to (Lean `wotsTarget`).
pub const TARGET: u32 = 192;
/// `"SSQ/WOTS"`.
const WOTS: u64 = u64::from_le_bytes(*b"SSQ/WOTS");
/// Cells of a block's record in the program's heap, and where its parts are (Lean `SamasikaBook.SpanProgram`).
const RECORD: usize = 388;

/// Which span of 64 epochs an epoch is in (Lean `keyPeriod`).
pub fn key_period(epoch: u64) -> u64 {
    epoch >> 6
}

/// The leaf of the slot at place `r` of `epoch` in a key of that span (Lean `keyPlace`).
fn key_place(epoch: u64, r: u64) -> u32 {
    (((epoch & 63) << 20) + r) as u32
}

fn place_of(p: &Params, slot: u64) -> u32 {
    key_place(p.epoch_of(slot), slot % p.slots_per_epoch)
}

/// Lean `walk`: steps `from + 1` to `to` of chain `n`.
fn walk(n: u64, from: u64, to: u64, v: Root) -> Root {
    (from + 1..=to).fold(v, |v, k| h(v, [WOTS, n, k, 0]))
}

/// The digits of a message, lowest first (Lean `digit`, `shr2`).
fn digits(m: &Root) -> [u64; CHAINS] {
    std::array::from_fn(|j| m[j / 32] >> (2 * (j % 32)) & 3)
}

/// The number the lane of chain `j` has for it: the chains still to read.
fn chain_no(j: usize) -> u64 {
    (CHAINS - j) as u64
}

/// The output of a slot's secret under the epoch's `seed` (Lean `vrfOut`).
fn output(rho: &Root, seed: &Root, slot: u64) -> Root {
    h(*rho, h([VRF, u64::from_le_bytes(*b"EVAL\0\0\0\0"), slot, 0], *seed))
}

/// What the stake table commits of a key's tree (Lean `vrfKey`).
fn table_key(root: &Root, period: u64) -> VrfPublicKey {
    VrfPublicKey(h(*root, [VRF, u64::from_le_bytes(*b"KEY\0\0\0\0\0"), period, 0]))
}

// --- A producer's keys ---

/// A producer's secret, from which every slot's are derived. Wiped when dropped, and never printed.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Secret(Root);

impl Secret {
    /// From 32 uniform bytes.
    pub fn new(mut bytes: [u8; 32]) -> Self {
        let key = Secret(std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"))));
        bytes.zeroize();
        key
    }

    /// The slot's secret, whose hash with the seed is the output.
    fn rho(&self, slot: u64) -> Root {
        h(self.0, [VRF, u64::from_le_bytes(*b"RHO\0\0\0\0\0"), slot, 0])
    }

    /// The secret of chain `j` of the slot's one-time key.
    fn chain(&self, slot: u64, j: usize) -> Root {
        h(h(self.0, [WOTS, u64::from_le_bytes(*b"SECRET\0\0"), slot, 0]), [j as u64, 0, 0, 0])
    }

    /// The slot's one-time key (Lean `keyWots`).
    fn one_time_key(&self, slot: u64) -> Root {
        (0..CHAINS).fold(ZERO, |acc, j| h(acc, walk(chain_no(j), 0, 3, self.chain(slot, j))))
    }

    /// The output this producer has for `slot` under `seed`: whether it wins is [`threshold_check`]'s to say, and needs no key tree.
    pub fn output(&self, seed: &Root, slot: u64) -> Root {
        output(&self.rho(slot), seed, slot)
    }
}

/// A producer's key for one span of 64 epochs: a tree of [`KEY_DEPTH`] levels with a leaf for each slot it may lead, an empty
/// place zero.
#[derive(Clone)]
pub struct SlotKeys {
    secret: Secret,
    period: u64,
    /// The nodes of a level that are not empty, from the leaves up, and what an empty one is there.
    levels: Vec<(BTreeMap<u32, Root>, Root)>,
}

impl SlotKeys {
    /// The key that can lead in `slots`, which are of one span of epochs, and in no other.
    pub fn over(p: &Params, secret: &Secret, slots: impl IntoIterator<Item = u64>) -> Option<Self> {
        let mut leaves = BTreeMap::new();
        let mut period = None;
        for slot in slots {
            if *period.get_or_insert(key_period(p.epoch_of(slot))) != key_period(p.epoch_of(slot)) {
                return None;
            }
            leaves.insert(place_of(p, slot), h(secret.rho(slot), secret.one_time_key(slot)));
        }
        let mut levels = vec![(leaves, ZERO)];
        for l in 0..KEY_DEPTH {
            let (nodes, none): &(BTreeMap<u32, Root>, Root) = &levels[l];
            let at = |i: u32| nodes.get(&i).copied().unwrap_or(*none);
            let up = nodes.keys().map(|i| (i / 2, h(at(i & !1), at(i | 1)))).collect();
            let none = h(*none, *none);
            levels.push((up, none));
        }
        Some(SlotKeys { secret: secret.clone(), period: period?, levels })
    }

    fn root(&self) -> Root {
        let (top, none) = self.levels.last().expect("a level");
        top.get(&0).copied().unwrap_or(*none)
    }

    /// What L1's stake table holds for this producer while the key's span of epochs lasts.
    pub fn public(&self) -> VrfPublicKey {
        table_key(&self.root(), self.period)
    }

    fn siblings(&self, place: u32) -> Vec<Root> {
        self.levels[..KEY_DEPTH].iter().enumerate().map(|(l, (nodes, none))| nodes.get(&(place >> l ^ 1)).copied().unwrap_or(*none)).collect()
    }
}

// --- A block ---

/// A slot a producer won: what they need to make its block. It holds their secret.
#[derive(Clone)]
pub struct Lead {
    pub slot: u64,
    pub vrf_out: Root,
    secret: Secret,
    seal: Seal,
}

/// What a producer shows with a block: the slot's secret and one-time key under their key, that key in the stake table, and
/// their signature of the header roots before and after. Nothing in it is secret once the block is out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seal {
    pub rho: Root,
    pub one_time_key: Root,
    pub key_root: Root,
    pub key_siblings: Vec<Root>,
    pub stake: u64,
    pub total: u64,
    pub place: u32,
    pub table: Root,
    pub stake_siblings: Vec<Root>,
    /// The stakes as the parent block leaves them: taken in only by an epoch's first block.
    pub parent_stakes: Root,
    pub nonce: Root,
    pub signature: Vec<Root>,
}

/// Whether the producer at `place` of `table` leads `slot` after the block `parent`. `table` is the one that slot is drawn with
/// ([`Summary::drawn_with`]): `None` for any other, as for a slot that is not won or one the key has no leaf for.
pub fn lead(p: &Params, keys: &SlotKeys, table: &StakeTable, place: u32, parent: &Summary, slot: u64) -> Option<Lead> {
    let (seed, stakes) = parent.drawn_with(p, slot);
    let &(key, stake) = table.get(place)?;
    let rho = keys.secret.rho(slot);
    let vrf_out = output(&rho, &seed, slot);
    let leaf = place_of(p, slot);
    let won = slot > parent.global_slot
        && key_period(p.epoch_of(slot)) == keys.period
        && keys.levels[0].0.contains_key(&leaf)
        && key == keys.public()
        && threshold_check(&vrf_out, stake, table.total())
        && table.commitment() == stakes;
    won.then(|| Lead {
        slot,
        vrf_out,
        secret: keys.secret.clone(),
        seal: Seal {
            rho,
            one_time_key: keys.secret.one_time_key(slot),
            key_root: keys.root(),
            key_siblings: keys.siblings(leaf),
            stake,
            total: table.total(),
            place,
            table: table.root(),
            stake_siblings: table.siblings(place),
            parent_stakes: ZERO,
            nonce: ZERO,
            signature: Vec::new(),
        },
    })
}

impl Lead {
    /// The header of the block of this slot after `parent`, which leaves the ledger under `ledger`, and the producer's seal on it.
    /// `parent_stakes` are L1's now.
    pub fn seal(&self, p: &Params, parent: &Header, ledger: Root, parent_stakes: Root) -> Option<(Header, Seal)> {
        let block = Block { slot: self.slot, vrf_out: self.vrf_out, parent_hash: parent.root(), parent_stakes };
        let next = Header { summary: parent.summary.step(p, &block)?, ledger };
        let base = h(parent.root(), next.root());
        // Only a message whose digits meet the target is signed: about one nonce in thirty.
        let (nonce, d) = (0u64..).find_map(|c| {
            let nonce = [c, self.slot, 0, 0];
            let d = digits(&h(nonce, base));
            (d.iter().sum::<u64>() == TARGET as u64).then_some((nonce, d))
        })?;
        let signature = (0..CHAINS).map(|j| walk(chain_no(j), 0, d[j], self.secret.chain(self.slot, j))).collect();
        Some((next, Seal { parent_stakes, nonce, signature, ..self.seal.clone() }))
    }
}

impl Seal {
    /// The cells the program reads of the block from `parent` to `next` (Lean `stepProg`).
    fn record(&self, parent: &Header, next: &Header) -> Option<Vec<u64>> {
        let slot = next.summary.global_slot;
        let q: u64 = units(self.stake, self.total).try_into().ok()?;
        if self.key_siblings.len() != KEY_DEPTH || self.stake_siblings.len() != STAKE_DEPTH || self.signature.len() != CHAINS {
            return None;
        }
        // The header's first ten blocks come first and its chain of boundary records last.
        let blocks = parent.blocks();
        let (head, boundaries) = blocks.split_at(10);
        let mut a = head.to_vec();
        a.extend([
            next.ledger,
            self.parent_stakes,
            [slot, SSQ.epoch_of(slot), slot % SSQ.slots_per_epoch, 0],
            [self.stake, self.total, q, self.place as u64],
            self.table,
            self.rho,
            self.key_root,
            self.one_time_key,
            self.nonce,
        ]);
        a.extend(&self.stake_siblings);
        a.extend(&self.key_siblings);
        a.extend(&self.signature);
        a.extend(boundaries);
        debug_assert_eq!(a.len() * 2, RECORD);
        Some(a.concat())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let roots = [&[self.rho, self.one_time_key, self.key_root, self.table, self.parent_stakes, self.nonce][..], &self.key_siblings, &self.stake_siblings, &self.signature].concat();
        let words = [&[self.stake, self.total, self.place as u64][..], roots.as_flattened()].concat();
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 8 * (3 + 4 * (6 + KEY_DEPTH + STAKE_DEPTH + CHAINS)) {
            return None;
        }
        let w: Vec<u64> = b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect();
        let r: Vec<Root> = w[3..].chunks(4).map(|c| c.try_into().expect("4 words")).collect();
        Some(Seal {
            rho: r[0],
            one_time_key: r[1],
            key_root: r[2],
            table: r[3],
            parent_stakes: r[4],
            nonce: r[5],
            key_siblings: r[6..6 + KEY_DEPTH].to_vec(),
            stake_siblings: r[6 + KEY_DEPTH..6 + KEY_DEPTH + STAKE_DEPTH].to_vec(),
            signature: r[6 + KEY_DEPTH + STAKE_DEPTH..].to_vec(),
            stake: w[0],
            total: w[1],
            place: u32::try_from(w[2]).ok()?,
        })
    }

    /// Check that `next` is one block after `parent` under [`SSQ`], led by the producer whose seal this is: the program itself, run
    /// on the one block. What is left for the caller is as for a span.
    pub fn verify(&self, parent: &Header, next: &Header) -> Result<Left, SemVmError> {
        let step = [(*next, self.clone())];
        run(parent, &step)?;
        Ok(Left { tape: tape(parent, &step) })
    }
}

// --- Spans ---

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../artifacts/sem_vm/samasika_span.semstate")).expect("the emitted book of a span loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 0, nouts: 4 }));
        b
    })
}

/// What a block adds to the tape (Lean `tapeOf`): the ledger's root before and after it, and at an epoch's first block the stakes it
/// took in and the epoch.
fn tape_of(parent: &Header, next: &Header) -> [Root; 4] {
    let s = &next.summary;
    let taken = if s.epoch != parent.summary.epoch { [s.next_staking_root, [s.epoch, 0, 0, 0]] } else { [ZERO; 2] };
    [parent.ledger, next.ledger, taken[0], taken[1]]
}

/// The tape of the blocks from `first` (Lean `Run`): what a span's proof states of them.
pub fn tape(first: &Header, steps: &[(Header, Seal)]) -> Root {
    let before = std::iter::once(first).chain(steps.iter().map(|s| &s.0));
    before.zip(steps).fold(ZERO, |t, (parent, (next, _))| tape_of(parent, next).into_iter().fold(t, h))
}

/// What a receiver of a span still checks elsewhere, from the blocks its tape is of: that the ledger ran from each root to the next,
/// and that the stakes taken at an epoch's first block are L1's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Left {
    pub tape: Root,
}

/// Run the program on the blocks `steps` after `first`: each is the header a block leaves and its producer's seal.
pub fn run(first: &Header, steps: &[(Header, Seal)]) -> Result<SemExecution, SemVmError> {
    let refuse = |e: &str| SemVmError::Execution(e.into());
    let last = steps.last().ok_or(refuse("a span of no block"))?;
    let mut arena = vec![steps.len() as u64, 2, 0, 0];
    let mut parent = first;
    for (next, seal) in steps {
        arena.extend(seal.record(parent, next).ok_or(refuse("a seal of another form"))?);
        parent = next;
    }
    let exec = book().execute_with_args(0, 0, 0, &[], FUEL, first.root(), arena)?;
    let s = &exec.statement;
    if s.outcome != SemOutcome::Ok || s.settled_root != last.0.root() || s.outs != tape(first, steps) {
        return Err(refuse("the book does not take these blocks"));
    }
    Ok(exec)
}

/// A proof that one header is a run of blocks after another, each led by a producer who won its slot and signed it.
#[derive(Clone, Debug)]
pub struct SpanProof {
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmBinPcsProof,
}

/// A receiver's parameters of a span's proof: nothing in a span is hidden, so the proof is a transparent one. It is over
/// `GF(2^320)`, the one field the products of the threshold's integers are proved over. `dest` says what is dear to the receiver:
/// the prover's time ([`Destination::Offchain`]) or the proof's bytes ([`Destination::Chain`]).
pub fn policy(target: BinTarget, dest: Destination) -> SemBinPcsPolicy {
    SemBinPcsPolicy::new(target, dest)
}

/// Prove the blocks `steps` after `first`, for a receiver with `policy`.
pub fn prove(first: &Header, steps: &[(Header, Seal)], policy: &SemBinPcsPolicy, entropy: [u8; 32]) -> Result<SpanProof, SemVmError> {
    let exec = run(first, steps)?;
    let proof = book().prove(&exec, &SemProveOptions::new(*policy, entropy))?;
    Ok(SpanProof { ret0: exec.statement.ret0, fuel_out: exec.statement.fuel_out, proof })
}

impl SpanProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.ret0.to_le_bytes()[..], &self.fuel_out.to_le_bytes(), &self.proof.to_bytes()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (ret0, rest) = b.split_first_chunk()?;
        let (fuel_out, rest) = rest.split_first_chunk()?;
        Some(SpanProof { ret0: u64::from_le_bytes(*ret0), fuel_out: u64::from_le_bytes(*fuel_out), proof: SemVmBinPcsProof::from_bytes(rest)? })
    }

    /// Check that `last` is a run of blocks after `first` under [`SSQ`] whose tape is `tape` (Lean `samasikaSpan_sound`).
    pub fn verify(&self, first: &Header, last: &Header, tape: &Root, policy: &SemBinPcsPolicy) -> Result<Left, SemVmError> {
        let statement = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: first.root(),
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: last.root(),
            args: Vec::new(),
            outs: tape.to_vec(),
        };
        book().verify(&statement, &self.proof, policy)?;
        Ok(Left { tape: *tape })
    }
}

#[cfg(test)]
#[path = "samasika_span_tests.rs"]
mod tests;
