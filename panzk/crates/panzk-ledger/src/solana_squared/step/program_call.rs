// SPDX-License-Identifier: AGPL-3.0-or-later
//! A transparent program proof brought by a caller. The wire (`SSQPRG01`) carries
//! the verifier's main block, including the descriptor, transcript and registers.
//! For a block that cannot fit literally, SSQPRG02 omits the zero fourth
//! limb of each three-word register. If that is still too large, SSQPRG03
//! also omits empty bit planes in the prefix following the header. The
//! original 32 header words are literal. The exact decoded length is bounded
//! by the verifier room. The credential action exceeds a half-room and
//! carries only its stream words under SSQVC001. That decoder reconstructs
//! registers exclusively from the installed credential descriptor.
//! The shapes of a contract with a bounty and of an agile verifier's account are carried
//! in the same way under SSQSTR01, with the place of the shape in the account's key
//! before the streams ([`streamed`]).
//! The receiver never loads the caller's VM code or interprets its descriptor as a
//! host allocation plan. The same verifier reads the same relative block alone at
//! admission and again inside the closing proof.
//!
//! For shared bound accounts, SSQREG01 prefixes an SSQPRG01, SSQPRG02, SSQPRG03, SSQVC001
//! or SSQSTR01
//! block with a count and the ordered descriptor names. The checked output selects a
//! member. The ledger authenticates the whole list via bound_vk.
//!
//! Two account key kinds are supported:
//! - Unbound `ProvenKey::vk()` (`StateAbi { nargs: 4, nouts: 3 }`, closing lane 14):
//!   state-only user programs; nonzero custody gains are refused here.
//! - Bound `ProvenKey::bound_vk()` (`StateAbi { nargs: 4, nouts: 17 }`, closing lane 18):
//!   custody-port and context-bound programs whose outputs `[3..17)` match the leg's
//!   exact `(tx, nonce, slot, account, instance)` (`Place::outs`).

use std::sync::Arc;

use super::*;
use super::super::super::venue_circuit::general::RIGHTS_MARK;
use super::super::fold::root_room;

/// Installed alongside the root descriptors. Embedding the verifier in
/// this crate would make recording the verifier's inputs depend on itself.
pub(crate) const VERIFIER_BOOK: &str = "verifier/verifier.sembook";

const MAGIC: &[u8; 8] = b"SSQPRG01";
const PACKED: &[u8; 8] = b"SSQPRG02";
const PLANES: &[u8; 8] = b"SSQPRG03";
const CREDENTIAL: &[u8; 8] = b"SSQVC001";
const STREAMS: &[u8; 8] = b"SSQSTR01";
const SHARED: &[u8; 8] = b"SSQREG01";
const MAX_SHAPES: usize = 6; // seal, edit, scoped, trade, mint, move
const OUTS_AT: usize = 19;
const UNBOUND_OUTS: usize = 3;
const BOUND_OUTS: usize = 17;

#[derive(Clone, Debug)]
pub struct ProgramCall {
    block: Arc<[u64]>,
    shapes: Arc<[Root]>,
    // Set only by the decoder of an installed descriptor.
    pinned: Option<Pinned>,
    wire_bytes: usize,
    // Only immutable proof data is cached. Always check the actual claim and instance.
    verified: Arc<OnceLock<Result<[usize; 9], String>>>,
}

/// A program whose proof is carried by its streams alone, since this machine has its verifier and makes the rest itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pinned {
    Action,
    /// The place of its shape in the account's key, and whether it closes directly over the batch ([`ProgramCall::requires_first`]).
    Streamed { at: usize, first: bool },
}

impl Pinned {
    /// The program with the shape at `at` of the key `shapes`, if it is one that is [`streamed`].
    fn at(shapes: &[Root], at: usize) -> Option<Self> {
        streamed(shapes).filter(|k| at < k.names.len()).map(|k| Pinned::Streamed { at, first: k.first })
    }

    fn descriptor(self, shapes: &[Root]) -> Result<&'static Descriptor, String> {
        match self {
            Pinned::Action => registered_action(shapes),
            Pinned::Streamed { at, .. } => streamed(shapes).and_then(|k| k.all.get(at)).ok_or_else(|| "unregistered program".into()),
        }
    }
}

impl ProvenLeg {
    /// The shapes that its key names where they are several, and the verifier's block of its proof.
    fn registered_block(&self) -> Result<(&[Root], Vec<u64>), StepError> {
        let name = self.shape.digest();
        let single = self.key.shapes == [name];
        let rights = self.key.shapes == [name, RIGHTS_MARK] && self.proof.statement.outs.len() == BOUND_OUTS;
        let shapes = if single || rights { &[][..] } else { &self.key.shapes[..] };
        if self.key.terms != self.proof.statement.args.as_slice()
            || (!single && !rights && (self.proof.statement.outs.len() != BOUND_OUTS || !shared(shapes, &name)))
        {
            return Err(StepError::Shape("program registration"));
        }
        Ok((shapes, self.shape.main_block(&self.proof.streams()?)?))
    }

    /// Encode a program proof. Multi-shape registries require the bound ABI. Works for
    /// both unbound `<4, 3>` (`ProvenKey::vk`) and bound `<4, 17>` (`ProvenKey::bound_vk`)
    /// registrations. The descriptor name and terms are recovered from the checked out record;
    /// the asset comes from the account's leg.
    pub fn node_bytes(&self) -> Result<Vec<u8>, StepError> {
        let name = self.shape.digest();
        let (shapes, block) = self.registered_block()?;
        let known = shapes.iter().position(|s| *s == name).and_then(|at| Pinned::at(shapes, at));
        if let Some(pinned) = known.or((block.len() > root_room().arena_words).then_some(Pinned::Action)) {
            let desc = pinned.descriptor(shapes).map_err(|_| StepError::Shape("unregistered large program"))?;
            if self.shape.words() != desc.words() {
                return Err(StepError::Shape("installed program descriptor"));
            }
            let bytes = wrap(encode_pinned(pinned, &block), shapes);
            if bytes.len() > ProgramCall::MAX_BYTES {
                return Err(StepError::Shape("installed program too large"));
            }
            return Ok(bytes);
        }
        let file = register_file_at(&block, block.len()).ok_or(StepError::Shape("program proof too large"))?;
        if block[file..].chunks_exact(4).any(|r| r[3] != 0) {
            return Err(StepError::Shape("program register padding"));
        }
        let bytes = wrap(encode(&block), shapes);
        if bytes.len() > ProgramCall::MAX_BYTES {
            return Err(StepError::Shape("program proof too large"));
        }
        Ok(bytes)
    }
}

// A credential proof travels between nodes, even when made by the batch
// producer. Sending all the verifier's intermediate registers would exceed
// MAX_BYTES. The local, installed descriptor fixes *all* lengths, offsets,
// and computations. No part of the wire is interpreted as a descriptor.
// Activation counts of the nine TransparentMachine regions. The digest
// consumes 16 words per activation. Each segment occupies four cells,
// with three (start, end) ranges of loads, gates and word checks.
pub(super) fn lanes(desc: &Descriptor) -> Option<[usize; 9]> {
    let w = desc.words();
    let span = |first: usize| usize::try_from(w.get(first+1)?.checked_sub(*w.get(first)?)?).ok();
    let segments = span(6)?;
    if segments == 0 || segments % 4 != 0 || w[7] > (w.len()/2) as u64 {
        return None;
    }
    // TransparentMachine.treesSrc consumes 17 words per activation.
    // A full final block still needs its own padding block. The high
    // half of each sponge word is the domain, not part of its length.
    let first = usize::try_from(*w.get(11)?).ok()?;
    let end = usize::try_from(*w.get(12)?).ok()?;
    let trees = w.get(first..end)?.iter().try_fold(0usize, |count, &sponge| {
        count.checked_add(1 + (sponge as u32 as usize) / dsig_field::duplex::DUPLEX_RATE)
    })?;
    let mut n = [1, w.len()/16, span(2)?, trees, segments/4, 0, 0, 0, 3];
    for at in (w[6] as usize..w[7] as usize).step_by(4) {
        for j in 0..3 {
            n[5+j] = n[5+j].checked_add(span(2*at+2*j)?)?;
        }
    }
    Some(n)
}

/// Reserve the companion proof before admitting an action. This closing
/// consumes exactly one bound leg and leaves all its other claims for
/// subsequent closings. Allow eight words per left claim plus the fixed
/// header, names, leg record, terminal, alignment and output allocations.
pub(super) fn action_fits(act: &Descriptor, companion: &Descriptor) -> bool {
    let (Some(a), Some(b)) = (FixedDemand::of(act), FixedDemand::of(companion)) else { return false };
    let cap = super::room();
    a.pair(b, &cap).excess(&cap).is_none()
}

/// The names of the doors' three programs, and the installed verifiers of `[word, act, pass, the credential's own proof]`. An act fits beside a batch's proof in every room. The two others are programs like any.
fn doors_descriptors() -> Result<&'static ([Root; 3], [Descriptor; 4]), String> {
    use super::credential_door::{ACT_SHAPE, CRED_CHILD_SHAPE, PASS_SHAPE, WORD_SHAPE};
    static DOORS: OnceLock<Result<([Root; 3], [Descriptor; 4]), String>> = OnceLock::new();
    DOORS.get_or_init(|| {
        let rooms = std::env::var_os("SSQ_L1_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
            std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/solana_squared_l1"));
        let dir = rooms.parent().ok_or("missing verifier directory")?.join("verifier");
        let all = [descriptor(&dir, WORD_SHAPE)?, descriptor(&dir, ACT_SHAPE)?, descriptor(&dir, PASS_SHAPE)?, descriptor(&dir, CRED_CHILD_SHAPE)?];
        for name in ROOMS {
            let beside = descriptor(&dir, name)?;
            if !action_fits(&all[1], &beside) {
                return Err(format!("credential proof does not fit beside {name}"));
            }
        }
        Ok(([all[0].digest(), all[1].digest(), all[2].digest()], all))
    }).as_ref().map_err(Clone::clone)
}

/// The verifier of one of the programs of the doors' key `shapes`, where this machine has those.
pub(super) fn installed(shapes: &[Root; 3], which: super::credential_door::Which) -> Result<&'static Descriptor, String> {
    let (names, all) = doors_descriptors()?;
    if shapes == names { Ok(&all[which as usize]) } else { Err("this machine has other programs of the doors than the network's".into()) }
}

/// The verifier of the hiding proof that an act and a pass check.
pub(super) fn installed_child(shapes: &[Root; 3]) -> Result<&'static Descriptor, String> {
    installed(shapes, super::credential_door::Which::Word)?;
    Ok(&doors_descriptors()?.1[3])
}

pub(super) fn registered_action(shapes: &[Root]) -> Result<&'static Descriptor, String> {
    if shapes.len() != 3 {
        return Err("credential registry length".into());
    }
    let (names, [_, desc, ..]) = doors_descriptors()?;
    if shapes != names || desc.block_words() <= root_room().arena_words || desc.block_words() > super::room().arena_words {
        return Err("unregistered credential proof".into());
    }
    Ok(desc)
}

/// The key of a kind of account whose programs this machine has the verifiers of: their names in its order, and those.
struct Installed {
    names: Vec<Root>,
    all: Vec<Descriptor>,
    /// Whether one of them is over half a closing's room, so that its kind closes directly over the batch.
    first: bool,
}

/// The programs of the key `shapes` whose proofs travel by their streams: a contract's with a bounty ([`super::super::contract`]) and an agile verifier's ([`super::super::agile_book`]). Their
/// verifiers fit beside a batch's proof in every room, or this machine has none of the kind.
fn streamed(shapes: &[Root]) -> Option<&'static Installed> {
    use super::super::{agile_book::{STEP_SHAPE, UPGRADE_SHAPE}, contract::{BETTER, PLAIN}};
    static KINDS: OnceLock<Vec<Installed>> = OnceLock::new();
    let read = |kind: [&str; 2]| -> Result<Installed, String> {
        let rooms = std::env::var_os("SSQ_L1_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
            std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/solana_squared_l1"));
        let dir = rooms.parent().ok_or("missing verifier directory")?.join("verifier");
        let all = kind.into_iter().map(|name| descriptor(&dir, name)).collect::<Result<Vec<_>, _>>()?;
        for name in ROOMS {
            let beside = descriptor(&dir, name)?;
            if !all.iter().all(|d| action_fits(d, &beside)) {
                return Err(format!("{kind:?} does not fit beside {name}"));
            }
        }
        let first = !all.iter().all(|d| FixedDemand::of(d).is_some_and(|d| d.excess(&root_room()).is_none()));
        Ok(Installed { names: all.iter().map(Descriptor::digest).collect(), all, first })
    };
    KINDS.get_or_init(|| [[PLAIN, BETTER], [STEP_SHAPE, UPGRADE_SHAPE]].into_iter().filter_map(|k| read(k).ok()).collect()).iter().find(|k| k.names == shapes)
}

// Words ABSORBED..COLUMNS contain the four streams in order. The
// transposed columns, packs, outputs and registers are all derived.
fn encode_pinned(pinned: Pinned, block: &[u64]) -> Vec<u8> {
    let mut out = match pinned {
        Pinned::Action => CREDENTIAL.to_vec(),
        Pinned::Streamed { at, .. } => [*STREAMS, (at as u64).to_le_bytes()].concat(),
    };
    for w in &block[block[4] as usize..block[15] as usize] {
        out.extend(w.to_le_bytes());
    }
    out
}

fn decode_pinned(raw: &[u8], desc: &Descriptor) -> Result<Arc<[u64]>, String> {
    let [a, d, e, t, end] = [4, 5, 10, 13, 15].map(|i| desc.words()[i] as usize);
    if !(a == desc.words().len() && a <= d && d <= e && e <= t && t <= end && end <= desc.block_words())
        || raw.len() != (end - a) * 8
    {
        return Err("installed program stream length".into());
    }
    let streams = [(a, d), (d, e), (e, t), (t, end)].map(|(first, last)| {
        raw[8 * (first - a)..8 * (last - a)].chunks_exact(8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect()
    });
    desc.main_block(&streams).map(Into::into).map_err(|e| format!("installed program verifier block: {e:?}"))
}

// Only fixed offsets FILE and STOP are consulted. Bound the expansion
// before allocating. The register tail always takes six bytes per decoded word.
fn register_file_at(head: &[u64], n: usize) -> Option<usize> {
    let file = usize::try_from(*head.get(8)?).ok()?.checked_mul(2)?;
    if n > root_room().arena_words || file < 32 || file > n
        || !file.is_multiple_of(4) || !n.is_multiple_of(4)
    {
        return None;
    }
    Some(file)
}

fn register_file(head: &[u64], n: usize) -> Option<usize> {
    (n > ProgramCall::MAX_WORDS).then(|| register_file_at(head, n)).flatten()
}

pub(super) fn shared(shapes: &[Root], name: &Root) -> bool {
    (2..=MAX_SHAPES).contains(&shapes.len()) && shapes.contains(name)
        && !shapes.contains(&RIGHTS_MARK) && !shapes.contains(&ZERO)
        && shapes.iter().enumerate().all(|(i, d)| !shapes[..i].contains(d))
}

fn wrap(bytes: Vec<u8>, shapes: &[Root]) -> Vec<u8> {
    if shapes.is_empty() { return bytes; }
    let mut b = Vec::with_capacity(16 + shapes.len() * 32 + bytes.len());
    b.extend(SHARED);
    b.extend((shapes.len() as u64).to_le_bytes());
    for x in shapes.as_flattened() {
        b.extend(x.to_le_bytes());
    }
    b.extend(bytes);
    b
}

// Each group of up to eight words has one u64 mask. Bit k is present
// iff some word has bit k set. In increasing k order one nonzero byte
// holds that bit from all eight words, the first word in the low bit.
// Dense transcript data costs at most one extra byte per word.
fn planes(words: &[u64], out: &mut Vec<u8>) {
    for group in words.chunks(8) {
        let mut mask = group.iter().fold(0u64, |v, &x| v | x);
        out.extend(mask.to_le_bytes());
        while mask != 0 {
            let bit = mask.trailing_zeros();
            mask &= mask - 1;
            let mut column = 0u8;
            for (i, x) in group.iter().enumerate() {
                column |= (((x >> bit) & 1) as u8) << i;
            }
            out.push(column);
        }
    }
}

fn read_planes(mut bytes: &[u8], out: &mut [u64]) -> Option<()> {
    for group in out.chunks_mut(8) {
        let (m, rest) = bytes.split_first_chunk::<8>()?;
        let mut mask = u64::from_le_bytes(*m);
        bytes = rest;
        while mask != 0 {
            let bit = mask.trailing_zeros();
            mask &= mask - 1;
            let (&column, rest) = bytes.split_first()?;
            bytes = rest;
            if column == 0 || (column as u16) >> group.len() != 0 {
                return None;
            }
            for (i, x) in group.iter_mut().enumerate() {
                *x |= u64::from((column >> i) & 1) << bit;
            }
        }
    }
    bytes.is_empty().then_some(())
}

// Count the same tag, registry and register tail as wrap/encode. Only
// locally installed descriptors reach here. For planes we already know
// the masks of the whole descriptor (an integral number of groups).
pub(super) fn wire_bounds(desc: &Descriptor, names: usize, credential: bool) -> Option<WireBytes> {
    let prefix = 8 + if names == 0 { 0 } else { 16 + 32 * names };
    let w = desc.words();
    let n = usize::try_from(w[17]).ok()?.checked_mul(2)?;
    if credential {
        let start = usize::try_from(w[4]).ok()?;
        let end = usize::try_from(w[15]).ok()?;
        if start != w.len() || end > n || n > super::room().arena_words { return None; }
        return Some(WireBytes::exact(prefix + 8 * end.checked_sub(start)?));
    }
    let file = register_file_at(w, n)?;
    if file < w.len() { return None; }
    if n <= ProgramCall::MAX_WORDS { return Some(WireBytes::exact(prefix + 8 * n)); }
    let tail = 6 * (n - file);
    if n - (n - file) / 4 <= ProgramCall::MAX_WORDS {
        return Some(WireBytes::exact(prefix + 8 * file + tail));
    }
    let columns: usize = w[32..].chunks(8).map(|g| g.iter().fold(0u64, |m, x| m | x).count_ones() as usize).sum();
    let min = prefix + 32 * 8 + 8 * (file - 32).div_ceil(8) + columns + tail;
    Some(WireBytes { min, max: min + 64 * (file - w.len()).div_ceil(8) })
}

fn encode(block: &[u64]) -> Vec<u8> {
    let packed = block.len() > ProgramCall::MAX_WORDS;
    let file = if packed { 2 * block[8] as usize } else { block.len() };
    let words = block.len() - (block.len() - file) / 4;
    let sparse = words > ProgramCall::MAX_WORDS;
    let mut b = Vec::with_capacity(8 + 8 * words);
    b.extend(if sparse { PLANES } else if packed { PACKED } else { MAGIC });
    let literal = if sparse { 32 } else { file };
    for x in &block[..literal] {
        b.extend(x.to_le_bytes());
    }
    if sparse {
        planes(&block[literal..file], &mut b);
    }
    for r in block[file..].chunks_exact(4) {
        for x in &r[..3] {
            b.extend(x.to_le_bytes());
        }
    }
    b
}

impl ProgramCall {
    /// Check the installed key of three shapes and reserve room for either raw
    /// batch. Call when admitting a credential venue from a manifest.
    pub fn credential_registry(shapes: &[Root]) -> Result<(), String> {
        registered_action(shapes).map(|_| ())
    }

    /// This program needs to close directly against the original batch.
    /// The assembler must reserve that position before certifying the batch.
    pub fn requires_first(&self) -> bool {
        matches!(self.pinned, Some(Pinned::Action | Pinned::Streamed { first: true, .. }))
    }

    // Leave space in a 16 MiB hex request for the other legs and framing.
    const MAX_WORDS: usize = (1 << 20) - 8192;
    pub const MAX_BYTES: usize = 8 + 8 * Self::MAX_WORDS;

    #[cfg(test)]
    pub(super) fn with_changed_absorption(&self) -> Self {
        // ABSORBED is a word address in the expanded block. On an SSQPRG03
        // wire it can lie inside a group of bit planes. Change the word, then
        // use the ordinary encoder and require a successful decode.
        let mut block = self.block.to_vec();
        let at = block[4] as usize;
        block[at] ^= 1;
        let changed = Self::from_node_bytes(&wrap(encode(&block), &self.shapes)).unwrap();
        assert_eq!(&*changed.block, block.as_slice());
        changed
    }

    pub fn from_node_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > Self::MAX_BYTES {
            return Err("program proof length".into());
        }
        let wire_bytes = bytes.len();
        let (shapes, bytes) = if let Some(rest) = bytes.strip_prefix(SHARED) {
            let (count, rest) = rest.split_first_chunk::<8>().ok_or("missing shape count")?;
            let n = u64::from_le_bytes(*count);
            if !(2..=MAX_SHAPES as u64).contains(&n) {
                return Err("program shape count".into());
            }
            let (names, raw) = rest.split_at_checked(32 * n as usize).ok_or("truncated program shapes")?;
            let shapes: Arc<[Root]> = names
                .as_chunks::<32>()
                .0
                .iter()
                .map(|bytes| std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap())))
                .collect();
            (shapes, raw)
        } else {
            (Arc::default(), bytes)
        };
        let (tag, raw) = bytes.split_at_checked(8).ok_or("program proof format")?;
        if raw.len() < 32 * 8 {
            return Err("program proof length".into());
        }
        let mut words = raw.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()));
        let (pinned, streams) = if tag == CREDENTIAL {
            (Some(Pinned::Action), raw)
        } else if tag == STREAMS {
            let (at, streams) = raw.split_first_chunk::<8>().ok_or("program proof length")?;
            let at = usize::try_from(u64::from_le_bytes(*at)).map_err(|_| "program shape")?;
            (Some(Pinned::at(&shapes, at).ok_or("unregistered program shape")?), streams)
        } else {
            (None, raw)
        };
        let block: Arc<[u64]> = if let Some(p) = pinned {
            decode_pinned(streams, p.descriptor(&shapes)?)?
        } else if tag == PACKED || tag == PLANES {
            let head: [u64; 32] = std::array::from_fn(|_| words.next().unwrap());
            let n = usize::try_from(head[17]).ok().and_then(|v| v.checked_mul(2)).ok_or("program proof length")?;
            let file = register_file(&head, n).ok_or("program register file bounds")?;
            let sparse = n - (n - file) / 4 > Self::MAX_WORDS;
            if sparse != (tag == PLANES) {
                return Err("noncanonical program proof format".into());
            }
            let tail = raw.len().checked_sub(6 * (n - file)).ok_or("short register file")?;
            let min = 256 + 8 * (file - 32).div_ceil(8);
            if (sparse && tail < min) || (!sparse && tail != 8 * file) {
                return Err("program register file length".into());
            }
            let mut out = Vec::with_capacity(n);
            out.extend(head);
            if sparse {
                out.resize(file, 0);
                read_planes(&raw[256..tail], &mut out[32..]).ok_or("program proof bit planes")?;
            } else {
                out.extend(words.by_ref().take(file - head.len()));
            }
            for r in raw[tail..].chunks_exact(24) {
                out.extend(r.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())));
                out.push(0);
            }
            out.into()
        } else if tag == MAGIC && raw.len().is_multiple_of(16) {
            let block: Arc<[u64]> = words.collect();
            let file = register_file_at(&block, block.len()).ok_or("program register file bounds")?;
            if block[file..].chunks_exact(4).any(|r| r[3] != 0) {
                return Err("program register padding".into());
            }
            block
        } else {
            return Err("program proof format".into());
        };
        Self::of_block(block, shapes, pinned, wire_bytes)
    }

    /// The proof of a leg on the machine that made it and closes over it: what [`Self::from_node_bytes`] has of [`ProvenLeg::node_bytes`], but no wire
    /// has to hold it.
    pub(super) fn here(leg: &ProvenLeg) -> Result<Self, String> {
        let (shapes, block) = leg.registered_block().map_err(|e| format!("{e:?}"))?;
        Self::of_block(block.into(), shapes.into(), None, 0)
    }

    fn of_block(block: Arc<[u64]>, shapes: Arc<[Root]>, pinned: Option<Pinned>, wire_bytes: usize) -> Result<Self, String> {
        // Descriptor.head STOP, in cells. No trailing arena, including zeros.
        if block[17] != (block.len() / 2) as u64 {
            return Err("program proof block length".into());
        }
        let call = Self { block, shapes, pinned, wire_bytes, verified: Default::default() };
        let out = call.record()?;
        // 4 name words + 15 statement words + 4 terms + 17 outputs = 40 words.
        // This extent is already register aligned. The pinned descriptor
        // fixes the split between terms and outputs.
        if !call.shapes.is_empty()
            && (out.len() != 4 + OUTS_AT + BOUND_OUTS || !shared(&call.shapes, out[..4].try_into().unwrap()))
        {
            return Err("unregistered program shape".into());
        }
        Ok(call)
    }

    pub fn node_bytes(&self) -> Vec<u8> {
        wrap(self.pinned.map_or_else(|| encode(&self.block), |p| encode_pinned(p, &self.block)), &self.shapes)
    }

    /// The shapes named by the account's key (`ProvenKey::shapes`).
    pub fn shapes(&self) -> Result<Vec<Root>, String> {
        let name: Root = self.record()?[..4].try_into().unwrap();
        Ok(if self.shapes.is_empty() { vec![name] } else { self.shapes.to_vec() })
    }

    fn record(&self) -> Result<&[u64], String> {
        // Descriptor.head OUT (word 9) through FILE (word 8), both in cells.
        // Four descriptor-name words followed by the statement words (at least through outs[2]).
        let out = usize::try_from(self.block[9]).ok().and_then(|p| p.checked_mul(2))
            .ok_or_else(|| "program statement offset overflow".to_string())?;
        let file = usize::try_from(self.block[8]).ok().and_then(|p| p.checked_mul(2))
            .ok_or_else(|| "program register file offset overflow".to_string())?;
        if out >= file || file > self.block.len() || file - out < 4 + OUTS_AT + UNBOUND_OUTS {
            return Err("program statement outside block".into());
        }
        Ok(&self.block[out..file])
    }

    fn verify(&self) -> Result<[usize; 9], String> {
        static BOOK: OnceLock<Result<SemVmProgram, String>> = OnceLock::new();
        let vm = BOOK.get_or_init(|| {
            let rooms = std::env::var_os("SSQ_L1_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
                std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/solana_squared_l1"));
            let file = rooms.parent().ok_or("missing verifier directory")?.join(VERIFIER_BOOK);
            let b = std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            SemVmProgram::from_lean_book_bytes(&b).map_err(|e| format!("{}: {e:?}", file.display()))
        }).as_ref().map_err(Clone::clone)?;
        // Ordinary programs reserve half the lanes for the batch. Locally
        // pinned actions have already been sized beside each raw room.
        // The closing still checks the combined execution against room().
        let room = program_plan::program_room(self.requires_first());
        let lanes = &room.activations[..9];
        let exec = vm.execute(0, 0, 0, lanes.iter().sum::<usize>() as u64, ZERO, self.block.to_vec())
            .map_err(|e| format!("program verifier: {e:?}"))?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.ret0 != self.block[9] {
            return Err("program proof refused or too large for a closing".into());
        }
        exec.activation_counts.try_into().map_err(|_| "program verifier region count".into())
    }

    // The caller's block is never a host descriptor. Reuse exactly the
    // counts of the run that checked it, including on a cache hit.
    pub(super) fn measured(&self) -> Result<(FixedDemand, WireBytes), String> {
        let lanes = self.verified.get_or_init(|| self.verify()).clone()?;
        Ok((FixedDemand { lanes, arena_words: self.block.len() }, WireBytes::exact(self.wire_bytes)))
    }

    pub(in crate::solana_squared::step) fn registration(&self, inst: &Root, claim: &Claim) -> Result<(ProvenKey, bool), String> {
        let Claim::Leg { tx, key: acct, commitment, moves, before, vk, nonce, slot } = claim else {
            return Err("a program only proves a leg".into());
        };
        let (name, s) = self.record()?.split_at(4);
        let mut pkey = ProvenKey { shapes: vec![name.try_into().unwrap()], terms: s[15..19].try_into().unwrap(), asset: moves.asset };
        // A marked key has exactly one descriptor and the rights marker.
        // The ledger selects the form, never a flag supplied by the caller.
        if !self.shapes.is_empty() {
            pkey.shapes = self.shapes.to_vec();
            if pkey.bound_vk() != *vk {
                return Err("another bound registry".into());
            }
        } else if pkey.bound_vk() != *vk && pkey.vk() != *vk {
            pkey.shapes.push(RIGHTS_MARK);
            if pkey.bound_vk() != *vk {
                return Err("unregistered bound program".into());
            }
        }
        let cash = moves.lamports as u64;
        let amount = moves.amount as u64;
        if &s[4..8] != before || &s[11..15] != commitment || s[OUTS_AT + 1] != cash || s[OUTS_AT + 2] != amount {
            return Err("program proof does not authorize this leg".into());
        }
        let bound = if pkey.bound_vk() == *vk {
            if s.len() < OUTS_AT + BOUND_OUTS || (!self.shapes.is_empty() && s.len() != OUTS_AT + BOUND_OUTS) {
                return Err("bound program proof missing place outputs".into());
            }
            let place = Place { tx: *tx, nonce: *nonce, slot: *slot, key: *acct, inst: *inst };
            if &s[OUTS_AT + 3..OUTS_AT + BOUND_OUTS] != place.outs().as_slice() {
                return Err("bound program proof place mismatch".into());
            }
            if (moves.asset == 0 && amount != 0)
                || [cash, amount].iter().any(|x| x.wrapping_add(LIMIT) >= 2 * LIMIT)
            {
                return Err("bound program proof invalid custody gains".into());
            }
            true
        } else if pkey.vk() == *vk {
            if moves.lamports != 0 || moves.amount != 0 {
                return Err("unbound program proof cannot move custody value".into());
            }
            false
        } else {
            return Err("program proof does not authorize this leg".into());
        };
        let (demand, _) = self.measured()?;
        if let Some(e) = demand.excess(&program_plan::program_room(self.requires_first())) {
            return Err(ProgramRefusal::Limit(Scope::Program, e).to_string());
        }
        Ok((pkey, bound))
    }

    /// Check that this transmitted proof authorizes `claim` on ledger `inst`.
    pub fn check_node(&self, inst: &Root, claim: &Claim) -> Result<(), String> {
        self.registration(inst, claim).map(|_| ())
    }

    pub(super) fn append(&self, inst: &Root, heap: &mut Vec<u64>, claim: &Claim) -> Result<(u64, [Root; 9]), StepError> {
        let (k, bound) = self.registration(inst, claim).map_err(|_| StepError::Refused)?;
        let Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. } = claim else {
            return Err(StepError::Refused);
        };
        let name: &Root = self.record().map_err(|_| StepError::Refused)?[..4].try_into().unwrap();
        let index = k.shapes.iter().position(|d| d == name).ok_or(StepError::Refused)?;
        let base = put(heap, self.block.iter().copied());
        let at = put(heap, k.shapes.iter().flatten().copied());
        let tag = if bound { BOUND } else { PROVED };
        Ok((tag, [*tx, *key, *commitment, moves.words(), *before, [*nonce, *slot, 0, 0],
            chain(&k.shapes), k.terms, [base, index as u64, at, k.shapes.len() as u64]]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn program_call_wire_framing_and_bounds() {
        assert!(ProgramCall::from_node_bytes(b"WRONGMAG").is_err());
        let mut block = vec![0u64; 64];
        block[9] = 16; // OUT = cell 16 (word 32)
        block[8] = 30; // FILE = cell 30 (word 60) -> 28 words >= 26
        block[17] = 32; // STOP = 32 cells = 64 words
        let bytes = encode(&block);
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        assert_eq!(call.node_bytes(), bytes);
        assert_eq!(call.record().unwrap().len(), 28);
        let mut multi = block.clone();
        multi.resize(80, 0);
        multi[8] = 36;
        multi[17] = 40;
        multi[32..36].fill(2);
        let shapes = [[1; 4], [2; 4]];
        for file in [34, 35, 37, 38] {
            let mut wrong = multi.clone();
            wrong[8] = file;
            assert!(ProgramCall::from_node_bytes(&wrap(encode(&wrong), &shapes)).is_err());
        }
        let encoded = wrap(encode(&multi), &shapes);
        let call = ProgramCall::from_node_bytes(&encoded).unwrap();
        assert_eq!(call.node_bytes(), encoded);
        assert_eq!(call.record().unwrap().len(), 4 + OUTS_AT + BOUND_OUTS);
        assert_eq!(&*call.shapes, &shapes);
        for bad in [[[1; 4], [3; 4]], [[2; 4]; 2], [ZERO, [2; 4]], [RIGHTS_MARK, [2; 4]]] {
            assert!(ProgramCall::from_node_bytes(&wrap(encode(&multi), &bad)).is_err());
        }
        for n in [0u64, 1, MAX_SHAPES as u64 + 1, u64::MAX] {
            let mut bad = encoded.clone();
            bad[8..16].copy_from_slice(&n.to_le_bytes());
            assert!(ProgramCall::from_node_bytes(&bad).is_err());
        }
        for end in 0..encoded.len() {
            assert!(ProgramCall::from_node_bytes(&encoded[..end]).is_err());
        }
        // Trailing bytes / truncated bytes refused.
        assert!(ProgramCall::from_node_bytes(&bytes[..bytes.len() - 1]).is_err());
        assert!(ProgramCall::from_node_bytes(&[&bytes[..], &[0; 16]].concat()).is_err());
        // OUT..FILE too short or inverted refused.
        let mut bad = block.clone();
        bad[8] = 20; // 8 words < 26
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());
        bad[8] = 16; // OUT == FILE
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());
        bad[8] = 33; // FILE > STOP
        assert!(ProgramCall::from_node_bytes(&encode(&bad)).is_err());
        // SSQPRG01 register file alignment and unused 4th-word padding checks.
        let mut padded = block.clone();
        padded[63] = 1; // 4th word of register 0
        assert!(ProgramCall::from_node_bytes(&encode(&padded)).is_err());
        let mut odd_file = block.clone();
        odd_file[8] = 29; // FILE = 58 words (not 4-word register aligned)
        assert!(ProgramCall::from_node_bytes(&encode(&odd_file)).is_err());
        let mut odd_stop = vec![0u64; 62];
        odd_stop[9] = 16;
        odd_stop[8] = 30;
        odd_stop[17] = 31; // STOP = 62 words (partial register)
        assert!(ProgramCall::from_node_bytes(&encode(&odd_stop)).is_err());

        let mut big = vec![0; ProgramCall::MAX_WORDS + 4];
        big[..32].copy_from_slice(&block[..32]);
        big[8] = 32;
        big[17] = (big.len() / 2) as u64;
        big[64..68].copy_from_slice(&[4, 2, 7, 0]);
        let wire = encode(&big);
        assert_eq!(&wire[..8], PACKED);
        let restored = ProgramCall::from_node_bytes(&wire).unwrap();
        let mut shared_big = big.clone();
        shared_big[8] = 36;
        shared_big[32..36].fill(2);
        let wrapped = wrap(encode(&shared_big), &shapes);
        assert_eq!(ProgramCall::from_node_bytes(&wrapped).unwrap().node_bytes(), wrapped);
        assert!(ProgramCall::from_node_bytes(&wrap(wrapped, &shapes)).is_err());
        // Registry prefix overhead (16 + 32*n bytes) counts toward MAX_BYTES.
        let mut at_limit = vec![0u64; ProgramCall::MAX_WORDS];
        at_limit[..32].copy_from_slice(&multi[..32]);
        at_limit[8] = 36;
        at_limit[17] = (at_limit.len() / 2) as u64;
        at_limit[32..36].fill(2);
        let bare_limit = encode(&at_limit);
        assert_eq!(bare_limit.len(), ProgramCall::MAX_BYTES);
        assert!(ProgramCall::from_node_bytes(&bare_limit).is_ok());
        assert!(ProgramCall::from_node_bytes(&wrap(bare_limit, &shapes)).is_err());
        // Packed block that fits alone, but overflows MAX_BYTES once prefixed.
        let packed_n = 4 * ((ProgramCall::MAX_WORDS - 72) / 3) + 72;
        let mut packed_limit = vec![0u64; packed_n];
        packed_limit[..32].copy_from_slice(&multi[..32]);
        packed_limit[8] = 36;
        packed_limit[17] = (packed_limit.len() / 2) as u64;
        packed_limit[32..36].fill(2);
        let bare_packed = encode(&packed_limit);
        assert_eq!(&bare_packed[..8], PACKED);
        assert!(bare_packed.len() <= ProgramCall::MAX_BYTES);
        assert!(ProgramCall::from_node_bytes(&bare_packed).is_ok());
        let wrapped_packed = wrap(bare_packed, &shapes);
        assert!(wrapped_packed.len() > ProgramCall::MAX_BYTES);
        assert!(ProgramCall::from_node_bytes(&wrapped_packed).is_err());
        assert_eq!(&*restored.block, &big);
        assert_eq!(restored.node_bytes(), wire);
        assert!(ProgramCall::from_node_bytes(&wire[..wire.len() - 8]).is_err());
        for (index, value) in [(8, 0), (8, 33), (8, u64::MAX), (17, 32), (17, u64::MAX)] {
            let mut broken = wire.clone();
            broken[8 + index * 8..16 + index * 8].copy_from_slice(&value.to_le_bytes());
            assert!(ProgramCall::from_node_bytes(&broken).is_err());
        }

        // Moving FILE by one register crosses the format threshold
        // without changing the expanded length.
        big[8] = ((ProgramCall::MAX_WORDS - 12) / 2) as u64;
        let mut exact = encode(&big);
        assert_eq!(&exact[..8], PACKED);
        assert_eq!(exact.len(), ProgramCall::MAX_BYTES);
        assert_eq!(ProgramCall::from_node_bytes(&exact).unwrap().node_bytes(), exact);
        exact.push(0);
        assert!(ProgramCall::from_node_bytes(&exact).is_err());
        big[8] += 2;
        let mut next = encode(&big);
        assert_eq!(&next[..8], PLANES);
        assert_eq!(&*ProgramCall::from_node_bytes(&next).unwrap().block, &big);
        next[..8].copy_from_slice(PACKED);
        assert!(ProgramCall::from_node_bytes(&next).is_err());

        // The sizes of the joined vault. A partial final group and all
        // 64 planes exercise the tail alignment and high bit.
        let mut vault = vec![0; 1_334_868];
        let file = 422_540;
        vault[..32].copy_from_slice(&block[..32]);
        vault[8] = (file / 2) as u64;
        vault[17] = (vault.len() / 2) as u64;
        vault[32] = u64::MAX;
        vault[39] = 1 << 63;
        vault[file - 1] = 1;
        vault[file..file + 4].copy_from_slice(&[4, 2, 7, 0]);
        let wire = encode(&vault);
        assert_eq!(&wire[..8], PLANES);
        let restored = ProgramCall::from_node_bytes(&wire).unwrap();
        assert_eq!(&*restored.block, &vault);
        assert_eq!(restored.node_bytes(), wire);
        // SSQREG01 wrapping an SSQPRG03 (PLANES) block with exact 40-word bound record.
        let mut shared_planes = vault.clone();
        shared_planes[9] = (file / 2 - 20) as u64;
        shared_planes[file - 40..file - 36].fill(2);
        let wrapped_planes = wrap(encode(&shared_planes), &shapes);
        assert_eq!(&wrapped_planes[16 + 64..16 + 72], PLANES);
        let restored_planes = ProgramCall::from_node_bytes(&wrapped_planes).unwrap();
        assert_eq!(&*restored_planes.block, &shared_planes);
        assert_eq!(restored_planes.node_bytes(), wrapped_planes);
        let tail = wire.len() - 6 * (vault.len() - file);
        for (at, v) in [(264 + 8, 0), (tail - 1, 16)] {
            let mut bad = wire.clone();
            bad[at] = v;
            assert!(ProgramCall::from_node_bytes(&bad).is_err());
        }
        assert!(ProgramCall::from_node_bytes(&wire[..wire.len() - 1]).is_err());
        let mut extra = wire.clone();
        extra.push(0);
        assert!(ProgramCall::from_node_bytes(&extra).is_err());
        extra[..8].copy_from_slice(PACKED);
        assert!(ProgramCall::from_node_bytes(&extra).is_err());
        extra[..8].copy_from_slice(PLANES);
        extra[8 + 17 * 8..8 + 18 * 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(ProgramCall::from_node_bytes(&extra).is_err());
    }
}
