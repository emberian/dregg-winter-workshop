// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch header, checked as a light client of SolanaSquared checks one (`solana_squared::batch::light_header`): the hand-offs lead
//! from the pinned committee to the header's, a quorum of that committee signed the header (by its stake, where the pinned entry names stakes), and a sample of the batch's data opens
//! under the header's 144 bytes. What the batch did is the committee's word.

use dsig_binfield::zoda::verify_zoda_mle;
use dsig_binfield::poly::mle_eval_gf64;
use dsig_binfield::{BinExt, BinTranscript, GF2_64, TensorZodaPlan, ZodaCommitment, ZodaSampleProof, ZodaSecurityTarget};
use dsig_solana_wire::bridge_vault::{
    HANDOFF_BODY, HANDOFF_BYTES, HANDOFF_TAG, HEADER_BYTES, Handoff, Header, MAX_MEMBERS, V_DEPOSITS, V_LAST_BATCH, V_SEQ, V_STATE, VAULT_SEED, VAULT_SPACE, cert_message,
};
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::keccak::HostKeccak256;

use crate::engine::operator::{Certificate, Step, certified, follow};
use crate::json::{Bytes, Hex, Num};

#[path = "../../../../../panzk/crates/solana-squared-runtime/src/l1_snapshot_proof.rs"]
mod proof;

record! {
    pub told struct Row {
        pub seq: Num,
        pub data_hex: Bytes,
    }
}

record! {
    pub told struct Snapshot {
        pub settled: Num,
        pub from: Num,
        pub vault_hex: Bytes,
        pub records: Vec<Row>,
        pub inbox: Vec<Row>,
        pub witness_hex: Bytes,
        pub light_hex: Bytes,
    }
}

pub fn snapshot(anchor: &[u8; ANCHOR_BYTES], vault: &[u8; 32], now: u64, s: Snapshot) -> Result<Settled, String> {
    let roster = entry(anchor)?;
    if &roster.instance != vault { return Err("The committee is for a different vault.".into()) }
    let rows = |list: Vec<Row>| list.into_iter().map(|r| (r.seq.0, r.data_hex.0)).collect();
    let data = &s.vault_hex.0;
    let head = proof::verify(&roster, now, data, &rows(s.inbox), &rows(s.records), &s.witness_hex.0)?;
    if head.settled != s.settled.0 || head.first != s.from.0 {
        return Err("Wrong snapshot range.".into());
    }
    if head.clean || head.settled == 0 {
        if !s.light_hex.0.is_empty() { return Err("Unexpected batch evidence.".into()) }
        return Ok(Settled { settled: Num(head.settled), deposits: Num(head.deposits) });
    }
    settled(anchor, &s.light_hex.0, data)
}

/// A hand-off entry, whole ([`Handoff::to_bytes`]): what a wallet pins.
pub const ANCHOR_BYTES: usize = HANDOFF_BYTES;
/// The largest published data a sample is checked of: 2^20 words, eight megabytes.
const MAX_WORD_VARS: u8 = 20;

record! {
    #[derive(Debug)]
    pub struct Anchor {
        pub instance: Hex<32>,
        pub epoch: Num,
        pub members_root: Hex<32>,
        pub committee_size: u32,
        pub fault_bound: u32,
        pub quorum: u32,
    }
}

pub(crate) fn entry(b: &[u8; ANCHOR_BYTES]) -> Result<Handoff, String> {
    let body = b[40..].try_into().expect("the body");
    let h = Handoff::from_body(b[8..40].try_into().expect("32 bytes"), body);
    if b[..8] != HANDOFF_TAG[..] || !h.numbers_sound() { Err("Not a committee's entry.".into()) } else { Ok(h) }
}

pub fn anchor(b: &[u8; ANCHOR_BYTES]) -> Result<Anchor, String> {
    let h = entry(b)?;
    Ok(Anchor {
        instance: Hex(h.instance),
        epoch: Num(h.epoch),
        members_root: Hex(h.members_root),
        committee_size: h.committee_size,
        fault_bound: h.fault_bound,
        quorum: h.quorum,
    })
}

record! {
    /// A header that checked, and what it says.
    #[derive(Debug)]
    pub struct Checked {
        pub instance: Hex<32>,
        pub epoch: Num,
        pub seq: Num,
        /// Of the header: what Solana knows the batch by.
        pub digest: Hex<32>,
        pub prev_state: Hex<50>,
        pub post_state: Hex<50>,
        pub zoda: Hex<144>,
        pub inbox: Num,
        pub exits_root: Hex<32>,
        pub exits_total: Num,
        /// Members whose signatures were counted, and hand-offs walked.
        pub signers: usize,
        pub handoffs: usize,
        /// Rows and columns of the data that opened, and the bits of soundness of the sample.
        pub sampled: [usize; 2],
        pub soundness_bits: u32,
    }
}

/// What a page gives to show a header: hand-offs, the header, its certificate, and a sample of its data.
#[derive(Clone, Debug)]
pub struct Package {
    pub walk: Vec<Step>,
    pub header: Header,
    pub cert: Certificate,
    pub word_vars: u8,
    /// The digest of the published bytes.
    pub published: [u8; 50],
    pub plan: TensorZodaPlan,
    pub sample: ZodaSampleProof,
}

pub(crate) struct Reader<'a>(pub(crate) &'a [u8]);

impl<'a> Reader<'a> {
    fn take<const N: usize>(&mut self) -> Option<&'a [u8; N]> {
        let (a, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(a)
    }

    fn u8(&mut self) -> Option<u8> {
        self.take::<1>().map(|b| b[0])
    }

    pub(crate) fn cert(&mut self) -> Option<Certificate> {
        let [n, k] = *self.take::<2>()?;
        if n as usize > MAX_MEMBERS || k > n {
            return None;
        }
        let members = (0..n).map(|_| self.take::<32>().copied()).collect::<Option<_>>()?;
        let stakes = match self.u8()? {
            0 => vec![],
            1 => (0..n).map(|_| self.take::<8>().map(|b| u64::from_le_bytes(*b))).collect::<Option<_>>()?,
            _ => return None,
        };
        let signatures = (0..k).map(|_| Some((self.u8()? as u32, *self.take::<64>()?))).collect::<Option<_>>()?;
        Some(Certificate { members, stakes, signatures })
    }

    fn walk(&mut self) -> Option<Vec<Step>> {
        (0..self.u8()?)
            .map(|_| {
                let next = entry(self.take::<{ 40 + HANDOFF_BODY }>()?).ok()?;
                Some(Step { next, closing: *self.take()?, cert: self.cert()? })
            })
            .collect()
    }
}

/// The committee's entry that `handoffs` lead to from the pinned one: `count ‖ (next entry ‖ closing batch ‖ certificate)*`, as in [`Package::to_bytes`].
pub fn leads_to(anchor: &[u8; ANCHOR_BYTES], handoffs: &[u8]) -> Result<Handoff, String> {
    let mut r = Reader(handoffs);
    let walk = r.walk().filter(|_| r.0.is_empty()).ok_or("Invalid hand-off encoding.")?;
    follow(&entry(anchor)?, &walk).ok_or("The hand-offs do not lead from the pinned committee.".into())
}

fn write_cert(out: &mut Vec<u8>, c: &Certificate) {
    out.extend([c.members.len() as u8, c.signatures.len() as u8]);
    out.extend(c.members.as_flattened());
    out.push(!c.stakes.is_empty() as u8);
    c.stakes.iter().for_each(|s| out.extend(s.to_le_bytes()));
    c.signatures.iter().for_each(|(i, s)| {
        out.push(*i as u8);
        out.extend(s);
    });
}

fn plan_of(word_vars: u8) -> Option<TensorZodaPlan> {
    TensorZodaPlan::for_word_table(word_vars as usize, 2, ZodaSecurityTarget::Das128).ok().filter(|_| word_vars <= MAX_WORD_VARS)
}

impl Package {
    /// `count ‖ (next entry ‖ closing batch ‖ certificate)* ‖ header ‖ certificate ‖ word_vars ‖ published ‖ sample`, a certificate being
    /// `members ‖ signers ‖ keys ‖ staked ‖ stakes ‖ (place ‖ signature)*` with its two counts in a byte each. `staked` is one where the members vote for stake, and then each has eight bytes of it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![self.walk.len() as u8];
        for s in &self.walk {
            out.extend(s.next.to_bytes());
            out.extend(s.closing);
            write_cert(&mut out, &s.cert);
        }
        out.extend(self.header.to_bytes());
        write_cert(&mut out, &self.cert);
        out.push(self.word_vars);
        out.extend(self.published);
        out.extend(self.sample.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let walk = r.walk()?;
        let (header, cert) = (Header::from_bytes(r.take::<HEADER_BYTES>()?), r.cert()?);
        let (word_vars, published) = (r.u8()?, *r.take()?);
        let plan = plan_of(word_vars)?;
        let sample = ZodaSampleProof::from_bytes(&plan, r.0)?;
        Some(Package { walk, header, cert, word_vars, published, plan, sample })
    }

    /// The sample opens under the header (`Availability::evaluation`): the evaluation of the data that it shows, and its point.
    fn sampled(&self) -> Option<(BinExt, Vec<BinExt>)> {
        let mut t = BinTranscript::new(b"solana-squared/availability/v1");
        t.absorb_header(b"header", &self.header.to_bytes());
        t.absorb_header(b"published", &self.published);
        let col: Vec<_> = (0..self.plan.col_vars).map(|_| t.challenge_ext()).collect();
        let row: Vec<_> = (0..self.plan.row_vars).map(|_| t.challenge_ext()).collect();
        let v = verify_zoda_mle(&self.plan, &ZodaCommitment::from_bytes(&self.header.zoda), &row, &col, &self.sample, &mut t).ok()?;
        Some((v, [col, row].concat()))
    }

    /// The header commits to `data` (`Availability::binds`).
    fn binds(&self, data: &[u8]) -> bool {
        let mut words = vec![GF2_64(data.len() as u64)];
        words.extend(data.chunks(8).map(|c| {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            GF2_64(u64::from_le_bytes(w))
        }));
        let vars = (words.len().next_power_of_two().ilog2() as usize).max(8);
        words.resize(1 << vars, GF2_64(0));
        vars == self.word_vars as usize
            && self.published == digest50_framed(b"solana-squared.published/v1", &[data])
            && self.sampled().is_some_and(|(v, at)| v == mle_eval_gf64(&words, &at))
    }
}

pub fn verify(anchor: &[u8; ANCHOR_BYTES], package: &[u8]) -> Result<Checked, String> {
    check(anchor, &Package::from_bytes(package).ok_or("Not a header with its evidence.")?)
}

/// [`verify`], and that `data` is what the batch published.
pub fn verify_published(anchor: &[u8; ANCHOR_BYTES], package: &[u8], data: &[u8]) -> Result<Checked, String> {
    let p = Package::from_bytes(package).ok_or("Not a header with its evidence.")?;
    let checked = check(anchor, &p)?;
    if p.binds(data) { Ok(checked) } else { Err("The published data is not what the header commits to.".into()) }
}

record! {
    /// The vault's account on L1, as somebody showed it who is not L1.
    #[derive(Debug)]
    pub struct Settled {
        /// Batches settled, and entries of its queue.
        pub settled: Num,
        pub deposits: Num,
    }
}

/// The vault's account `data`, which came from a node and not from L1, by the header of the last batch that it says it settled, in `package`: a quorum of the pinned committee signed that header, the
/// vault has the state after it, and the trail of all batches up to it. That L1 has settled that batch by now is the node's word, and so is what waits in the queue. A vault that has settled nothing
/// comes with no header.
pub fn settled(anchor: &[u8; ANCHOR_BYTES], package: &[u8], data: &[u8]) -> Result<Settled, String> {
    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().expect("8 bytes"));
    if data.len() != VAULT_SPACE || !data.starts_with(VAULT_SEED) {
        return Err("Not a vault of this version.".into());
    }
    let seq = word(V_SEQ);
    if seq != 0 {
        let p = Package::from_bytes(package).ok_or("Not a header with its evidence.")?;
        let h = check(anchor, &p)?;
        if !proof::matches_header(data, &p.header) || h.seq.0.checked_add(1) != Some(seq) || h.post_state.0[..] != data[V_STATE..V_LAST_BATCH] || p.header.leaves(&HostKeccak256)[..] != data[V_LAST_BATCH..V_SEQ] {
            return Err("The node shows a settlement on Solana that the committee did not certify.".into());
        }
    }
    Ok(Settled { settled: Num(seq), deposits: Num(word(V_DEPOSITS)) })
}

fn check(anchor: &[u8; ANCHOR_BYTES], p: &Package) -> Result<Checked, String> {
    let anchor = entry(anchor)?;
    let roster = follow(&anchor, &p.walk).ok_or("The hand-offs do not lead from the pinned committee.")?;
    let h = &p.header;
    if h.instance != anchor.instance || h.epoch != roster.epoch {
        return Err("The header is of another instance or epoch.".into());
    }
    if !certified(&roster, &cert_message(&h.digest(&HostKeccak256)), &p.cert) {
        return Err("No quorum of the committee signed the header.".into());
    }
    if p.sampled().is_none() {
        return Err("The sampled data does not open under the header.".into());
    }
    Ok(Checked {
        instance: Hex(h.instance),
        epoch: Num(h.epoch),
        seq: Num(h.seq),
        digest: Hex(h.digest(&HostKeccak256)),
        prev_state: Hex(h.prev_state),
        post_state: Hex(h.post_state),
        zoda: Hex(h.zoda),
        inbox: Num(h.inbox),
        exits_root: Hex(h.exits_root),
        exits_total: Num(h.exits_total),
        signers: p.cert.signatures.len(),
        handoffs: p.walk.len(),
        sampled: [p.sample.x_rows.len(), p.sample.y_cols.len()],
        soundness_bits: p.plan.soundness_bits as u32,
    })
}

/// The committee behind the locally pinned entry also signs a complete
/// payment archive. Check the clock, roster, stake and exact message.
pub(crate) fn note_archive(anchor: &[u8; ANCHOR_BYTES], now: u64, wire: &[u8], message: impl FnOnce(u64) -> Vec<u8>) -> Option<[u8; 32]> {
    let roster = entry(anchor).ok()?;
    let mut r = Reader(wire);
    let minute = u64::from_le_bytes(*r.take::<8>()?);
    let cert = r.cert()?;
    let msg = message(minute);
    (r.0.is_empty() && cert.signatures.windows(2).all(|w| w[0].0 < w[1].0) && (now / 60).abs_diff(minute) <= 1 && certified(&roster, &msg, &cert)).then_some(roster.instance)
}

impl<'a> Reader<'a> {
    pub(crate) fn length(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(*self.take()?) as usize)
    }

    pub(crate) fn frame(&mut self) -> Option<&'a [u8]> {
        let n = self.length()?;
        let (b, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(b)
    }
}

pub(crate) fn certified_stripes<'a>(anchor: &Handoff, seq: u64, prev: &[u8; 50], trail: &[u8; 32], b: &'a [u8]) -> Option<(Header, &'a [u8])> {
    let mut r = Reader(b);
    let mut steps = Reader(r.frame()?);
    let walk = steps.walk()?;
    let h = Header::from_bytes(r.take()?);
    if !steps.0.is_empty() || h.instance != anchor.instance || h.seq != seq || h.prev_state != *prev || h.trail != *trail { return None }
    let cert = r.cert()?;
    let roster = follow(anchor, &walk)?;
    (h.epoch == roster.epoch && certified(&roster, &cert_message(&h.digest(&HostKeccak256)), &cert)).then_some((h, r.0))
}
