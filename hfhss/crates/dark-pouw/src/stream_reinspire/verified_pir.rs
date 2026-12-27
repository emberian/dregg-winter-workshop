// SPDX-License-Identifier: AGPL-3.0-or-later
//! One packed Standard128 Galois key for 16 one-hot reads. This profile
//! assumes privacy of the joint query and self-switching key (KDM). It is
//! separate from the acyclic BSGS profile. Only public A's are seeded.
//!
//! The client fixes *both* masks and every b* before releasing the challenge.
//! The independent read quorum recomputes the product from the query and its
//! own snapshot. A preannounced projection, or a mirror signing its own
//! projection, would not work. There is no method to change a fixed answer.
use super::*;

pub const BATCH: usize = 16;
pub const PROBES: usize = 4;
const KEY_BITS: u32 = 45;
const MASK_BITS: u32 = 29;
const OUTPUT_BITS: u32 = 18;
const SCALE: u32 = 50;
const LAYER: u64 = 3;
const MAGIC: &[u8; 8] = b"SSQPIR02";

/// Only the shape and a certified archive commitment. No client weight or hint.
#[derive(Clone, Copy)]
pub struct Shape {
    pin: Digest,
    layer: PackedStreamLayerParams,
    query_bits: u32,
}

fn compress(xs: &[u64], bits: u32) -> Vec<u8> {
    let high: Vec<_> = xs.iter().map(|x| x >> (STREAM_Q_BITS - bits)).collect();
    pack_bits(&high, bits)
}

fn expand(bytes: &[u8], bits: u32, count: usize) -> Result<Vec<u64>, StreamError> {
    let mut xs = unpack_bits(bytes, bits, count).ok_or(StreamError::Shape)?;
    for x in &mut xs {
        *x <<= STREAM_Q_BITS - bits;
        if *x >= Q_STREAM { return Err(StreamError::Shape); }
    }
    Ok(xs)
}

impl Shape {
    pub fn new(pin: Digest, k: usize, n_cols: usize) -> Result<Self, StreamError> {
        if !(1..=1 << 20).contains(&k) || !(1..=1 << 17).contains(&n_cols)
            || k.checked_mul(n_cols).is_none_or(|v| v > 1 << 27) {
            return Err(StreamError::Shape);
        }
        let params = StreamReinsPireProfile::Standard128.params();
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(MAGIC).absorb(&pin).absorb_u64(k as u64).absorb_u64(n_cols as u64);
        let seed = h.digest();
        let query_bits = 29 + k.next_power_of_two().ilog2().saturating_sub(12);
        // An absolute bound, allowing full alignment of every error term.
        // Each of the two Horner chains has n/2 steps, each gadget digit
        // has n terms of magnitude <= 128. Truncation is always down.
        let n = params.n as u64;
        let eta = u64::from(params.cbd_eta());
        let bound = n*n*params.ell as u64*128*(eta + (1 << (58-KEY_BITS)))
            + k as u64*64*(eta + (1 << (58-query_bits)))
            + 2*n*u64::from(STREAM_SECRET_CBD_ETA)*(1 << (58-MASK_BITS))
            + (1 << (58-OUTPUT_BITS));
        if bound + (1 << 28) >= 1 << (SCALE-1) || (65u64 << SCALE) >= Q_STREAM/2 {
            return Err(StreamError::Params);
        }
        let block_cols = (params.n / BATCH).min(k);
        let entries = BATCH * n_cols;
        let (delta_bits, msg_abs_max, noise_bound) =
            params.window(64, k as u64 * 4096, entries).ok_or(StreamError::Params)?;
        // The ordinary query encrypts zero. The one-hot offset is applied
        // below at 2^50. The old, narrower window only governs the zero
        // encryption and first rounding. No split-key rounding is involved.
        let layer = PackedStreamLayerParams {
            base: StreamLayerParams {
                params, seed, layer: LAYER, k, n_cols, delta_bits, msg_abs_max,
                col_l1_max: k as u64 * 64, col_l2sq_max: k as u64 * 4096, max_rows: BATCH,
                w_digest: pin, mask_digest: [0; 32], noise_bound,
            },
            packed_rows: BATCH, block_cols, k_tiles: k.div_ceil(block_cols),
            out_blocks: entries.div_ceil(params.n),
        };
        layer.check_ranges()?;
        Ok(Self { pin, layer, query_bits })
    }

    pub fn reply_len(&self) -> usize {
        let p = &self.layer.base;
        (2*self.layer.out_blocks*p.params.n*MASK_BITS as usize + BATCH*p.n_cols*OUTPUT_BITS as usize) / 8
    }

    pub fn query_len(&self) -> usize {
        let p = &self.layer.base;
        MAGIC.len() + 32 + p.params.n*p.params.ell*KEY_BITS as usize/8
            + BATCH*p.k*self.query_bits as usize/8
    }

    pub fn ask(self, picks: &[usize; BATCH], entropy: &SeedSource) -> Result<(Vec<u8>, Read), StreamError> {
        let p = &self.layer.base;
        if matches!(entropy, SeedSource::FixedForBenchmark(_)) { return Err(StreamError::Params); }
        if picks.iter().any(|&i| i >= p.k) { return Err(StreamError::Shape); }
        let session = StreamSession::new_single(&p.params, &p.seed, entropy)?;
        let (q, _) = session.query_packed_rows(&self.layer, &vec![0; BATCH*p.k], BATCH)?;
        let mut wire = Vec::with_capacity(self.query_len());
        wire.extend(MAGIC);
        wire.extend(self.pin);
        wire.extend(compress(&session.upload()[0].flatten_gadget_major(), KEY_BITS));
        let b: Vec<_> = q.b_packed.iter().enumerate().map(|(i, &v)| {
            let offset = u64::from(i % p.k == picks[i / p.k]) << SCALE;
            addq(res_q(v as i128), offset)
        }).collect();
        wire.extend(compress(&b, self.query_bits));
        let id = self.id(&wire);
        let coins = entropy.draw(b"SSQPIR02/reader-probes");
        Ok((wire, Read { shape: self, session, id, coins }))
    }

    fn id(&self, query: &[u8]) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"SSQPIR02/query").absorb(&self.layer.digest()).absorb(query);
        h.digest()
    }

    /// Only call with the local canonical weight of the pinned snapshot.
    pub fn answer(&self, w: &IntWeight, wire: &[u8]) -> Result<Vec<u8>, StreamError> {
        let p = &self.layer.base;
        if w.k != p.k || w.n != p.n_cols || w.w.len() != w.k*w.n
            || w.w.iter().any(|&v| !(-64..64).contains(&v))
            || wire.len() != self.query_len() || !wire.starts_with(MAGIC)
            || wire[8..40] != self.pin {
            return Err(StreamError::Shape);
        }
        let count = p.params.n * p.params.ell;
        let (key, b) = wire[40..].split_at(count * KEY_BITS as usize / 8);
        let key = expand(key, KEY_BITS, count)?;
        let ksk = KskUpload { b: key.chunks_exact(p.params.n).map(<[u64]>::to_vec).collect() };
        let q = PackedStreamBatchQuery {
            layer: LAYER, packed_rows: BATCH, k: p.k, block_cols: self.layer.block_cols,
            ring_n: p.params.n, k_tiles: self.layer.k_tiles,
            b_packed: expand(b, self.query_bits, BATCH*p.k)?.into_iter().map(center_q).collect(),
        };
        let server = PackedStreamServerLayer { public: self.layer };
        let (answer, _, mask) = server.respond_packed_rows(w, &q, &ksk).ok_or(StreamError::Shape)?;
        let mut out = compress(&mask.a1.concat(), MASK_BITS);
        out.extend(compress(&mask.a2.concat(), MASK_BITS));
        out.extend(compress(&answer.b_star, OUTPUT_BITS));
        Ok(out)
    }

    fn parse(&self, wire: &[u8]) -> Result<Vec<u64>, StreamError> {
        let p = &self.layer.base;
        let m = 2*self.layer.out_blocks*p.params.n;
        let (ab, b) = wire.split_at_checked(m*MASK_BITS as usize/8).ok_or(StreamError::Shape)?;
        let mut words = expand(ab, MASK_BITS, m)?;
        words.extend(expand(b, OUTPUT_BITS, BATCH*p.n_cols)?);
        Ok(words)
    }

    /// The mirror retains only public data until the challenge arrives.
    pub fn ticket(&self, wire: &[u8]) -> Digest { self.id(wire) }

    /// Expected statement for the collector. This grants no signing authority.
    pub fn project(&self, id: &Digest, challenge: &Digest, reply: &[u8]) -> Result<Digest, StreamError> {
        Ok(statement(id, challenge, &self.parse(reply)?))
    }

    /// Statement for an independent signer. Compute from local rows, never
    /// from an answer or statement supplied by the caller.
    pub fn attest(&self, w: &IntWeight, wire: &[u8], challenge: &Digest) -> Result<Digest, StreamError> {
        let reply = self.answer(w, wire)?;
        Ok(statement(&self.id(wire), challenge, &self.parse(&reply)?))
    }
}

fn statement(id: &Digest, challenge: &Digest, words: &[u64]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"SSQPIR02/statement").absorb(id).absorb(challenge);
    for i in 0..PROBES {
        let mut probe = Ts::new(ds::FREIVALDS);
        probe.absorb(b"SSQPIR02/rho").absorb(id).absorb(challenge).absorb_u64(i as u64);
        let mut stream = probe.reader();
        let dot = words.iter().fold(0u64, |sum, &v| addq(sum, mulq(v, stream.next_below(Q_STREAM))));
        h.absorb_u64(dot);
    }
    h.digest()
}

pub struct Read {
    shape: Shape,
    session: StreamSession,
    id: Digest,
    coins: Digest,
}

pub struct Fixed {
    read: Read,
    words: Vec<u64>,
    statement: Digest,
}

impl Read {
    /// The challenge leaves the reader only after ownership of the entire
    /// decoded answer has passed to a single-use verifier.
    pub fn fix(self, wire: &[u8]) -> Result<([u8; 64], Fixed), StreamError> {
        let words = self.shape.parse(wire)?;
        let statement = statement(&self.id, &self.coins, &words);
        let mut challenge = [0; 64];
        challenge[..32].copy_from_slice(&self.id);
        challenge[32..].copy_from_slice(&self.coins);
        Ok((challenge, Fixed { read: self, words, statement }))
    }
}

impl Fixed {
    /// The callback must verify a fresh read quorum certificate for this
    /// statement under the wallet's pinned roster. No secret use on failure.
    pub fn finish(self, certified: impl FnOnce(&Digest) -> bool) -> Result<Vec<i64>, StreamReject> {
        let Read { shape, session, .. } = self.read;
        if !certified(&self.statement) {
            assert_eq!(session.sk_reads(), 0);
            return Err(StreamReject::Direct);
        }
        let p = &shape.layer.base;
        let m = shape.layer.out_blocks*p.params.n;
        let polys = |xs: &[u64]| xs.chunks_exact(p.params.n).map(<[u64]>::to_vec).collect();
        let mask = StreamMaskPublic { a1: polys(&self.words[..m]), a2: polys(&self.words[m..2*m]) };
        let mut out = session.decrypt_packed_verified(&shape.layer, &self.words[2*m..], &mask, 0, BATCH);
        let shift = SCALE - p.delta_bits;
        for x in &mut out { *x = (*x + (1 << (shift-1))) >> shift; }
        Ok(out)
    }
}
