//! The Merkle-root escrow relation: "a leaf under this meter-signed root is a telemetry batch
//! outside the envelope".
//!
//! A meter reports, per interval, board power and interconnect utilisation, one byte each
//! (aikwua's telemetry format). A batch of `S` samples is the byte string
//! `"AKW1" || meter id (u32 LE) || epoch (u64 LE) || power_0 || link_0 || ...`. The meter
//! commits to `2^depth` batches with an RFC 6962 Merkle tree over SHA-256 (leaf hash
//! `SHA-256(0x00 || batch)`, node hash `SHA-256(0x01 || left || right)`) and signs the root;
//! the encryptor checks that signature before encrypting, outside the statement.
//!
//! The envelope is aikwua's `Within` (lean/Aikwua/Envelope.lean): every power is at most
//! `power_cap`, and every window of `max_run + 1` consecutive samples holds one whose
//! utilisation is at most `link_high`. The statement holds exactly when some leaf is a batch of
//! this meter and epoch that is not `Within`.

use crate::bqs::Bqs;
use crate::circuit::{Builder, Lin};
use crate::sha256::{self, Word};
use anyhow::{ensure, Result};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Envelope {
    pub power_cap: u8,
    pub link_high: u8,
    pub max_run: usize,
}

/// aikwua's demonstration parameters (`demoParams`).
pub const DEMO_ENVELOPE: Envelope = Envelope { power_cap: 200, link_high: 64, max_run: 4 };

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    pub power: u8,
    pub link: u8,
}

/// The public statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub root: [u8; 32],
    pub depth: usize,
    pub meter_id: u32,
    pub epoch: u64,
    /// Samples per batch.
    pub samples: usize,
    pub envelope: Envelope,
}

/// The decryptor's evidence: a leaf position, the batch there and its authentication path
/// (siblings from the leaf level up).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub index: u64,
    pub batch: Vec<Sample>,
    pub path: Vec<[u8; 32]>,
}

pub fn batch_bytes(meter_id: u32, epoch: u64, batch: &[Sample]) -> Vec<u8> {
    let mut v = b"AKW1".to_vec();
    v.extend(meter_id.to_le_bytes());
    v.extend(epoch.to_le_bytes());
    for s in batch {
        v.push(s.power);
        v.push(s.link);
    }
    v
}

pub fn leaf_hash(batch: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update([0u8]);
    h.update(batch);
    h.finalize().into()
}

pub fn node_hash(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update([1u8]);
    h.update(l);
    h.update(r);
    h.finalize().into()
}

/// Every level of the tree over `leaves` (a power of two of them), leaves first.
pub fn levels(leaves: &[[u8; 32]]) -> Vec<Vec<[u8; 32]>> {
    assert!(leaves.len().is_power_of_two());
    let mut out = vec![leaves.to_vec()];
    while out.last().unwrap().len() > 1 {
        let up = out.last().unwrap().chunks(2).map(|p| node_hash(&p[0], &p[1])).collect();
        out.push(up);
    }
    out
}

pub fn path(levels: &[Vec<[u8; 32]>], index: u64) -> Vec<[u8; 32]> {
    (0..levels.len() - 1).map(|d| levels[d][((index >> d) ^ 1) as usize]).collect()
}

/// aikwua's `Within`, natively.
pub fn within(env: &Envelope, batch: &[Sample]) -> bool {
    batch.iter().all(|s| s.power <= env.power_cap)
        && batch.windows(env.max_run + 1).all(|w| w.iter().any(|s| s.link <= env.link_high))
}

/// Whether `ev` is a witness of `st`, natively.
pub fn holds(st: &Statement, ev: &Evidence) -> bool {
    if ev.batch.len() != st.samples || ev.path.len() != st.depth || ev.index >> st.depth != 0 {
        return false;
    }
    let mut cur = leaf_hash(&batch_bytes(st.meter_id, st.epoch, &ev.batch));
    for (d, sib) in ev.path.iter().enumerate() {
        cur = if (ev.index >> d) & 1 == 1 { node_hash(sib, &cur) } else { node_hash(&cur, sib) };
    }
    cur == st.root && !within(&st.envelope, &ev.batch)
}

/// `[x > c]` for an 8-bit form `x` and a public `c`: a fresh bit `b` and eight fresh bits `d`
/// with `x - (c + 1) + 256 (1 - b) = sum 2^k d_k`. If `b = 1` this says `x >= c + 1`; if
/// `b = 0`, `x <= c`; values stay within `(-512, 512)`, so the equation holds over `F_q`
/// exactly as over the integers and determines `b`.
fn greater_than(b: &mut Builder, x: &[Lin], c: u8) -> Lin {
    assert_eq!(x.len(), 8);
    let xv = x.iter().enumerate().fold(Lin::default(), |acc, (k, f)| acc.add(&f.scale(1 << k)));
    if c == u8::MAX {
        return Lin::default();
    }
    let v = b.val(&xv);
    let gt = b.fresh(v.map(|v| v > c as i128));
    let diff = v.map(|v| v - (c as i128 + 1) + if v > c as i128 { 0 } else { 256 });
    let d: Vec<Lin> = (0..8).map(|k| b.fresh(diff.map(|t| (t >> k) & 1 == 1))).collect();
    let lhs = xv.sub(&Lin::constant(c as i128 + 1)).add(&Lin::constant(256)).sub(&gt.scale(256));
    let rhs = d.iter().enumerate().fold(Lin::default(), |acc, (k, f)| acc.add(&f.scale(1 << k)));
    b.linear(lhs, rhs);
    gt
}

/// The statement as a system, with the witness when `ev` is given.
pub fn build(st: &Statement, ev: Option<&Evidence>) -> Result<(Bqs, Option<Vec<u8>>)> {
    ensure!(st.depth >= 1 && st.depth <= 32, "depth");
    ensure!(st.samples >= 1, "samples");
    if let Some(ev) = ev {
        ensure!(ev.batch.len() == st.samples && ev.path.len() == st.depth && ev.index >> st.depth == 0, "evidence shape");
    }
    let mut b = Builder::new(ev.is_some());
    // The batch: constant header, then the samples as fresh bits.
    let mut msg = sha256::const_bytes(&[0u8]);
    msg.extend(sha256::const_bytes(&batch_bytes(st.meter_id, st.epoch, &[])));
    let raw: Option<Vec<u8>> = ev.map(|e| e.batch.iter().flat_map(|s| [s.power, s.link]).collect());
    let sample_bits = sha256::fresh_bytes(&mut b, 2 * st.samples, raw.as_deref());
    msg.extend(sample_bits.iter().cloned());
    let mut cur: Vec<Lin> = sha256::words_to_bits(&sha256::digest(&mut b, &msg));
    // The path, from the leaf level up; the top node is compared with the root.
    for d in 0..st.depth {
        let bit = b.fresh(ev.map(|e| (e.index >> d) & 1 == 1));
        let sib = sha256::fresh_bytes(&mut b, 32, ev.map(|e| &e.path[d][..]));
        // left = cur + bit (sib - cur): one product per bit; right = cur + sib - left.
        let mut left = Vec::with_capacity(256);
        let mut right = Vec::with_capacity(256);
        for (c, s) in cur.iter().zip(&sib) {
            let v = b.bitval(&bit).map(|x| if x { b.bitval(s).unwrap() } else { b.bitval(c).unwrap() });
            let l = b.fresh(v);
            b.quadratic(vec![(bit.clone(), s.sub(c))], l.sub(c));
            right.push(c.add(s).sub(&l));
            left.push(l);
        }
        let mut node = sha256::const_bytes(&[1u8]);
        node.extend(left);
        node.extend(right);
        if d + 1 == st.depth {
            sha256::digest_eq(&mut b, &node, &st.root);
        } else {
            let words: Vec<Word> = sha256::digest(&mut b, &node);
            cur = sha256::words_to_bits(&words);
        }
    }
    // The envelope fails: some power above the cap, or a window of max_run + 1 high samples.
    let mut flags = vec![];
    let mut high = vec![];
    for k in 0..st.samples {
        let power: Vec<Lin> = (0..8).rev().map(|i| sample_bits[16 * k + i].clone()).collect();
        let link: Vec<Lin> = (0..8).rev().map(|i| sample_bits[16 * k + 8 + i].clone()).collect();
        flags.push(greater_than(&mut b, &power, st.envelope.power_cap));
        high.push(greater_than(&mut b, &link, st.envelope.link_high));
    }
    let m = st.envelope.max_run;
    for j in 0..(st.samples + 1).saturating_sub(m + 1) {
        let mut run = high[j].clone();
        for h in &high[j + 1..=j + m] {
            run = b.and(&run, h);
        }
        flags.push(run);
    }
    // ok = prod (1 - flag) must be 0.
    let mut ok = Lin::constant(1);
    for f in &flags {
        ok = b.and(&ok, &Lin::constant(1).sub(f));
    }
    b.assert_bit(&ok, false);
    Ok(b.finish())
}
