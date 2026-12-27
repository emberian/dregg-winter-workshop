// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch made again, and what is signed of the state after it.
//!
//! No message between nodes has the ledger's state. A node that has the state before a batch makes the one after it by the batch's [`Script`]: what the batch did in public, what its sealed
//! orders held, and what each check in it came to. So what a certified batch brings a node is as long as the batch, however long the network has lived
//! (`docs/guide/consensus.md`; Lean `BoundedMessages`).
//!
//! Nobody is trusted for a script. A state has the digest of every script and header that it came of ([`DeskState::made`](crate::book::DeskState::made)), and the members of the committee sign that
//! digest with each header ([`After`]).
//!
//! Whoever has no state to go on from takes one whole. At every [`EVERY`]th number what the members sign has the root of the state's bytes, in parts of [`PART`] bytes ([`Whole`]). Each part comes with
//! what shows it under the root, from whoever has it, and one that is there and good need not be asked for again.

use std::num::NonZeroU64;

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::keccak::HostKeccak256;
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::Payload;
use panzk_zkvm::solana_squared::step::Root;

use panzk_zkvm::solana_squared::shielded_amm::FlowPaid;

use crate::book::{DeskState, PublicPart, Unsealed};
use crate::wire::{BatchNotes, BinReader, BinWriter, read_sealed_order, write_sealed_order};

/// Like digest50_framed, with a length known before each streaming write.
/// The first length frames the label itself. Keep the original domain.
pub(crate) struct Transcript(dsig_field::keccak::TurboShake256);

impl Transcript {
    pub(crate) fn new(label: &[u8]) -> Self {
        let mut h = Self(dsig_field::keccak::TurboShake256::new(dsig_field::keccak::DOMAIN_IDEAL_ORACLE));
        h.part(label);
        h
    }

    fn part(&mut self, bytes: &[u8]) {
        self.0.absorb_u64(bytes.len() as u64).absorb(bytes);
    }

    pub(crate) fn json(&mut self, value: &impl serde::Serialize) {
        self.0.absorb_u64(crate::book::json_size(value).expect("JSON size") as u64);
        serde_json::to_writer(self, value).expect("JSON transcript");
    }

    pub(crate) fn finish(mut self) -> Digest {
        let mut digest = [0; 50];
        self.0.squeeze(&mut digest);
        digest
    }
}

impl std::io::Write for Transcript {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.absorb(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The numbers whose states may be had whole are its multiples, if the manifest has no other ([`whole_every`](crate::config::NetworkManifest::whole_every)).
pub const EVERY: NonZeroU64 = NonZeroU64::new(64).unwrap();
/// Bytes of a part of a state.
pub const PART: usize = 1 << 20;
/// The most bytes of one field of a script.
const MOST: usize = 64 << 20;

/// What makes a batch again from the state before it ([`crate::book::again`]).
#[derive(Clone, Debug)]
pub struct Script {
    /// Public actions, with a receipt in place of each unpaid Flow order.
    pub public: Vec<u8>,
    pub opened: Vec<Unsealed>,
    /// The draw of the block before, where the network has blocks.
    pub drawn: Option<Root>,
    /// What came of each check of a proof, and of the room that is left, in the order in which they are made.
    pub checks: Vec<bool>,
    /// One outcome per forced epoch envelope, in inbox order. Only a
    /// certified script can supply these during replay after erasure.
    pub epoch_openings: Vec<Option<Vec<u8>>>,
}

impl Script {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(4 + self.public.len() + 9 + self.checks.len());
        w.bytes(&self.public);
        self.write_tail(&mut w);
        w.finish()
    }

    fn write_tail(&self, w: &mut BinWriter) {
        w.u32(self.opened.len() as u32);
        for o in &self.opened {
            write_sealed_order(w, &o.order);
            w.opt(o.holds.as_ref(), |w, p| w.bytes(&p.to_bytes()));
            w.bool(o.void);
        }
        w.opt(self.drawn.as_ref(), |w, d| w.root(d));
        w.bytes(&self.checks.iter().map(|c| u8::from(*c)).collect::<Vec<_>>());
        // No extension for a batch without epoch envelopes.
        if !self.epoch_openings.is_empty() {
            w.u32(self.epoch_openings.len() as u32);
        }
        for outcome in &self.epoch_openings {
            w.opt(outcome.as_ref(), |w, bytes| w.bytes(bytes));
        }
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let one = |r: &mut BinReader<'_>| Some(Unsealed { order: read_sealed_order(r)?, holds: r.opt(|r| Payload::from_bytes(r.slice(MOST)?))?, void: r.bool()? });
        let mut s = Script {
            public: r.vec(MOST)?,
            opened: (0..r.u32()?).map(|_| one(&mut r)).collect::<Option<_>>()?,
            drawn: r.opt(BinReader::root)?,
            checks: r.slice(MOST)?.iter().map(|c| (*c < 2).then_some(*c == 1)).collect::<Option<_>>()?,
            epoch_openings: vec![],
        };
        if !r.is_empty() {
            // Clock-window entries may hold more than a legacy epoch envelope.
            use dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD;
            let n = r.u32()? as usize;
            if n == 0 || n > crate::book::script_deposits(&s.public)? {
                return None;
            }
            s.epoch_openings = (0..n).map(|_| r.opt(|r| r.vec(MAX_INBOX_V3_PAYLOAD))).collect::<Option<_>>()?;
        }
        r.is_empty().then_some(s)
    }

    /// [`DeskState::made`] after the batch with the header `h`, where it was `before`. `flow`: the digest of the orders that the batch summed and of what their sum opened to, where it was opened.
    ///
    /// A locked batch is opened by whoever holds its lock, each with the shares of the members that answered it first, and each proves with its own randomness how the orders are paid. So it is of what
    /// was opened and paid, and not of whose shares opened it nor of the proof's bytes: nodes that used others sign the same state. Everything that the state after the batch depends on is in it.
    pub fn follows(&self, before: &Digest, h: &Header, flow: Option<&Digest>) -> Digest {
        let (_, bytes) = crate::book::script_parts(&self.public);
        let part = PublicPart::from_bytes(bytes).ok();
        self.follows_public(before, h, flow, part.as_ref().map(|p| p.with_items(&p.items)))
    }

    pub(crate) fn follows_public<T: serde::Serialize>(&self, before: &Digest, h: &Header, flow: Option<&Digest>, part: Option<crate::book::PublicView<'_, T>>) -> Digest {
        // The script is one framed part, containing a u32-prefixed public
        // field and the ordinary script tail. Never join those in memory here.
        let mut tail = BinWriter::new();
        self.write_tail(&mut tail);
        let tail = tail.finish();
        let begin = |label: &[u8], len: usize| {
            let mut t = Transcript::new(label);
            t.part(before);
            t.part(&h.to_bytes());
            t.0.absorb_u64((4 + len + tail.len()) as u64).absorb_u32(len as u32);
            t
        };
        let Some(mut p) = part.filter(|p| !p.flow_shares_hex.is_empty() || p.flow_clearing_hex.is_some() || p.flow_paid_hex.is_some()) else {
            let mut t = begin(b"solana-squared.made/v1", self.public.len());
            t.0.absorb(&self.public).absorb(&tail);
            return t.finish();
        };
        let mut w = BinWriter::new();
        // How the orders are paid stays as it came where it does not read: it pays nobody then.
        p.flow_shares_hex = &[];
        p.flow_clearing_hex = None;
        if let Some(f) = p.flow_paid_hex.and_then(|x| FlowPaid::from_bytes(x.strict()?)) {
            p.flow_paid_hex = None;
            w.bytes(&f.clear.to_bytes());
            w.opt(f.pool_paid.as_ref(), |w, n| w.u64(*n));
            w.bytes(f.notes.as_flattened().as_flattened());
            w.bytes(f.amounts.as_flattened().as_flattened());
            w.u32(f.runs.len() as u32);
            f.runs.iter().map(|r| &r.0).chain([&f.waiting_crossed]).flatten().for_each(|n| w.u64(*n));
            w.bytes(f.waiting_escrows.as_flattened());
        }
        let (receipts, _) = crate::book::script_parts(&self.public);
        let len = receipts.len() + crate::book::json_size(&p).expect("a public part is JSON");
        let mut t = begin(b"solana-squared.made/v2", len);
        t.0.absorb(receipts);
        serde_json::to_writer(&mut t, &p).expect("a public part is JSON");
        t.0.absorb(&tail);
        t.part(&w.finish());
        t.part(flow.map_or(&[], |d| d));
        t.finish()
    }
}

/// A state in parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Whole {
    pub bytes: u64,
    pub root: Digest,
}

impl Whole {
    pub fn parts(&self) -> u64 {
        self.bytes.div_ceil(PART as u64)
    }

    /// Whether `part` is the part of number `i`, as `path` shows.
    pub fn has(&self, i: u64, part: &[u8], path: &[Digest]) -> bool {
        let (n, from) = (self.parts(), i.saturating_mul(PART as u64));
        if i >= n || part.len() as u64 != (self.bytes - from).min(PART as u64) {
            return false;
        }
        let (mut at, mut width, mut d, mut path) = (i, n, leaf(i, part), path.iter());
        while width > 1 {
            // The last of an odd row goes up as it is.
            if at ^ 1 < width {
                let Some(other) = path.next() else { return false };
                d = if at & 1 == 0 { node(&d, other) } else { node(other, &d) };
            }
            (at, width) = (at / 2, width.div_ceil(2));
        }
        d == self.root && path.next().is_none()
    }
}

fn leaf(i: u64, part: &[u8]) -> Digest {
    digest50_framed(b"solana-squared.state-part/v1", &[&i.to_le_bytes(), part])
}

fn node(l: &Digest, r: &Digest) -> Digest {
    digest50_framed(b"solana-squared.state-parts/v1", &[l, r])
}

/// The digests over the parts of a state.
pub struct Parts {
    bytes: u64,
    rows: Vec<Vec<Digest>>,
}

impl Parts {
    pub fn of(state: &[u8]) -> Self {
        let mut rows = vec![(0..).zip(state.chunks(PART)).map(|(i, p)| leaf(i, p)).collect::<Vec<_>>()];
        while rows.last().is_some_and(|r| r.len() > 1) {
            let up = rows.last().expect("a row").chunks(2).map(|c| if let [l, r] = c { node(l, r) } else { c[0] }).collect();
            rows.push(up);
        }
        Parts { bytes: state.len() as u64, rows }
    }

    pub fn whole(&self) -> Whole {
        Whole { bytes: self.bytes, root: self.rows.last().and_then(|r| r.first()).copied().unwrap_or([0; 50]) }
    }

    /// What shows the part of number `i`.
    pub fn path(&self, i: u64) -> Vec<Digest> {
        self.rows.iter().enumerate().filter_map(|(up, r)| r.get((i as usize >> up) ^ 1)).copied().collect()
    }
}

/// What the members sign of the state after a batch, beside the batch's header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct After {
    pub made: Digest,
    /// Of the records of the notes that the batch made ([`records_digest`]).
    pub records: Digest,
    /// At every [`EVERY`]th number.
    pub whole: Option<Whole>,
}

/// The digest of a batch's records.
pub fn records_digest(l: &BatchNotes) -> Digest {
    let mut t = Transcript::new(b"solana-squared.note-records/v1");
    t.json(l);
    t.finish()
}

impl After {
    /// What is signed of `s`, and its bytes where it may be had whole.
    pub fn of(s: &DeskState, every: NonZeroU64) -> (Self, Option<Vec<u8>>) {
        let bytes = s.seq.is_multiple_of(every.get()).then(|| s.to_bytes());
        (After { made: s.made, records: records_digest(&s.records), whole: bytes.as_ref().map(|b| Parts::of(b).whole()) }, bytes)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.fixed(&self.made);
        w.fixed(&self.records);
        w.opt(self.whole.as_ref(), |w, x| {
            w.u64(x.bytes);
            w.fixed(&x.root);
        });
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let a = After { made: r.fixed()?, records: r.fixed()?, whole: r.opt(|r| Some(Whole { bytes: r.u64()?, root: r.fixed()? }))? };
        r.is_empty().then_some(a)
    }

    /// What a member's key signs of the state after the batch with the header `h`.
    pub fn message(&self, h: &Header) -> Digest {
        digest50_framed(b"solana-squared.state-after/v1", &[&h.digest(&HostKeccak256), &self.to_bytes()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_script_framing_matches_the_original_digest() {
        let header = Header::from_bytes(&[0; dsig_solana_wire::bridge_vault::HEADER_BYTES]);
        let before = [2; 50];
        let flow = [3; 50];
        let mut part = PublicPart {
            deposits: vec![vec![1; 37].into()], keys: vec![vec![2; 4097].into()],
            opened_ggm_hex: vec![vec![4; 32768].into()], ..Default::default()
        };
        let mut script = Script {
            public: part.to_bytes(), opened: vec![], drawn: Some([1; 4]), checks: vec![false, true],
            epoch_openings: vec![Some(vec![5; 7])],
        };
        let expected = digest50_framed(b"solana-squared.made/v1", &[&before, &header.to_bytes(), &script.to_bytes()]);
        assert_eq!(script.follows(&before, &header, Some(&flow)), expected);
        // A payment that doesn't parse remains in the transcript.
        part.flow_paid_hex = Some(vec![9; 11].into());
        script.public = part.to_bytes();
        let expected = digest50_framed(b"solana-squared.made/v2", &[&before, &header.to_bytes(), &script.to_bytes(), &[], &flow]);
        part.flow_shares_hex.push(vec![9; 4096].into());
        script.public = part.to_bytes();
        assert_eq!(script.follows(&before, &header, Some(&flow)), expected);
        // The state transcript historically used strict hex even when
        // payment admission trimmed whitespace. A parseable payment in a
        // padded string therefore stays in the public field.
        let paid = FlowPaid {
            clear: panzk_zkvm::solana_squared::flow_keeper::FlowClear {
                tick: 0, price: 1, size: 1, k_buy: 1, k_sell: 1,
            },
            pool_paid: None, notes: vec![], amounts: vec![], runs: vec![],
            waiting_crossed: [0, 0], waiting_escrows: vec![],
        }.to_bytes();
        assert!(FlowPaid::from_bytes(&paid).is_some());
        part.flow_shares_hex.clear();
        part.flow_paid_hex = Some(serde_json::from_value(serde_json::json!(format!(" {} ", hex::encode(paid)))).unwrap());
        script.public = part.to_bytes();
        let padded = digest50_framed(b"solana-squared.made/v2", &[&before, &header.to_bytes(), &script.to_bytes(), &[], &flow]);
        assert_eq!(script.follows(&before, &header, Some(&flow)), padded);

        let inputs = part.inputs();
        assert!(part.matches_inputs(&inputs));
        assert!(!part.matches_inputs(&inputs[1..]));
        assert!(!part.matches_inputs(&[inputs.as_slice(), b" "].concat()));
    }

    #[test]
    fn a_part_is_shown_at_its_place_and_nowhere_else() {
        for n in [1usize, PART - 1, PART, PART + 1, 3 * PART, 5 * PART + 7] {
            let state: Vec<u8> = (0..n).map(|i| (i / 3) as u8 ^ (i >> 16) as u8).collect();
            let parts = Parts::of(&state);
            let whole = parts.whole();
            assert_eq!(whole.parts(), state.chunks(PART).count() as u64);
            for (i, p) in (0..).zip(state.chunks(PART)) {
                let path = parts.path(i);
                assert!(whole.has(i, p, &path), "part {i} of {n} bytes");
                assert!(!whole.has(i + 1, p, &path) && !whole.has(i ^ 1, p, &path));
                let mut other = p.to_vec();
                other[p.len() / 2] ^= 1;
                assert!(!whole.has(i, &other, &path) && !whole.has(i, &p[1..], &path));
                assert!(!whole.has(i, p, &[&path[..], &[[0; 50]]].concat()));
            }
        }
    }
}
