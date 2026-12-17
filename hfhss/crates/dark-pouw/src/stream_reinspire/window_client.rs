// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-use, buyer-local windows of a BSGS layer. The buyer first checks
//! the worker's prepared correction against the private adjoint (no request
//! and no decryption). Only then can it compute v*A_pub and discard A_pub.
//! Retain just the designated product slots, secret probes and small tags.
//! Each encrypted reply must still pass its own check before phase use.
use super::*;

/// A public correction slice in row-major order for one local session.
/// The caller, not the worker, chooses the slot range and key.
pub struct BsgsWindowPlan<'p, 's> {
    pub key: &'p BsgsCheckKey<'s>,
    pub first: usize,
    pub rows: usize,
    pub correction: &'p [u64],
}

// Only the buyer changes representations. Each stored vector is independently
// byte-aligned so dropping a consumed row does not retain its neighbours.
#[derive(Default)]
enum Words {
    Wide(Zeroizing<Vec<u64>>),
    Packed(Zeroizing<Vec<u8>>),
    #[default]
    Spent,
}
impl Words {
    fn new(v: Vec<u64>) -> Self {
        Self::Wide(Zeroizing::new(v))
    }

    fn wide_mut(&mut self) -> &mut Vec<u64> {
        match self {
            Self::Wide(v) => v,
            _ => unreachable!("only unprepared words are writable"),
        }
    }

    fn pack(&mut self) {
        *self = Self::Packed(Zeroizing::new(pack_bits(self.wide_mut(), STREAM_Q_BITS)));
    }

    fn bytes(&self) -> usize {
        match self {
            Self::Wide(v) => v.len() * 8,
            Self::Packed(v) => v.len(),
            Self::Spent => 0,
        }
    }

    fn with<T>(&self, count: usize, f: impl FnOnce(&[u64]) -> T) -> T {
        match self {
            Self::Wide(v) => f(v),
            Self::Packed(bytes) => {
                let v = Zeroizing::new(
                    unpack_bits(bytes, STREAM_Q_BITS, count)
                        .expect("private in-memory packing has a fixed length"),
                );
                f(&v)
            }
            Self::Spent => unreachable!("slot already consumed"),
        }
    }
}
#[derive(Default)]
enum Phase {
    Wide(Zeroizing<Vec<u64>>),
    Short(Zeroizing<Vec<u32>>),
    #[default]
    Spent,
}
impl Phase {
    fn bytes(&self) -> usize {
        match self {
            Self::Wide(v) => v.len() * 8,
            Self::Short(v) => v.len() * 4,
            Self::Spent => 0,
        }
    }
}
struct Row {
    input: Words,
    phase: Phase,
    tags: Words,
}

enum Probes {
    Wide(BsgsSubringProbes),
    Seeded {
        seed: Zeroizing<Digest>,
        images: Vec<Words>,
        max: u16,
    },
}
impl Probes {
    fn count(&self) -> usize {
        match self {
            Self::Wide(p) => p.rho.len(),
            Self::Seeded { images, .. } => images.len(),
        }
    }

    fn with_lane(&self, lp: &BsgsSubringLayerParams, pt: usize, f: impl FnOnce(&[u64], &[u64])) {
        match self {
            Self::Wide(p) => f(&p.rho[pt], &p.u[pt]),
            Self::Seeded { seed, images, .. } => {
                let rho = Zeroizing::new(lp.expand_probe(seed, pt));
                images[pt].with(lp.k, |u| f(&rho, u));
            }
        }
    }
}
struct Window<'s> {
    session: &'s BsgsSubringSession,
    first: usize,
    slots: Vec<Row>,
}

/// Consume an independently authenticated record once. Provision all sessions
/// sharing its probes together. A failed check destroys this entire group.
/// Applications must also prevent reuse across restarts and account for
/// their chosen key's total sample budget. No cross-process ledger is implied.
pub struct BsgsWindowClient<'s> {
    lp: BsgsSubringLayerParams,
    probes: Option<Probes>,
    windows: Vec<Window<'s>>,
    pending: Option<(usize, BsgsSubringPending)>,
}

impl<'s> BsgsWindowClient<'s> {
    pub fn prepare(
        record: BsgsSketchRecord,
        plans: &[BsgsWindowPlan<'_, 's>],
    ) -> Result<Self, StreamReject> {
        Self::prepare_inner(record, plans, None)
    }

    /// Opt in only with an authenticated v2 seeded record, a fixed public
    /// input bound and the Everyday80 noise model for at most 2^30 cells.
    /// An unsupported record fails before any destination phase is computed.
    pub fn prepare_compact(
        record: BsgsSketchRecord,
        plans: &[BsgsWindowPlan<'_, 's>],
        input_abs_max: u16,
    ) -> Result<Self, StreamReject> {
        Self::prepare_inner(record, plans, Some(input_abs_max))
    }

    fn prepare_inner(
        mut record: BsgsSketchRecord,
        plans: &[BsgsWindowPlan<'_, 's>],
        compact: Option<u16>,
    ) -> Result<Self, StreamReject> {
        let lp = record.layer;
        let cfg = &lp.config;
        if plans.is_empty() || record.is_degenerate() || record.sketch.is_retired() {
            return Err(StreamReject::Shape);
        }
        lp.check_ranges().map_err(|_| StreamReject::Shape)?;
        if let Some(max) = compact {
            if !phase32::eligible(&lp, max) {
                return Err(StreamReject::Shape);
            }
            let g = record
                .sketch
                .probes_inner
                .get_mut()
                .unwrap_or_else(|e| e.into_inner());
            let seed = g.seed.as_ref().ok_or(StreamReject::Shape)?;
            for (pt, r) in g.rho.iter().enumerate() {
                let expanded = Zeroizing::new(lp.expand_probe(seed, pt));
                if **expanded != **r {
                    return Err(StreamReject::Shape);
                }
            }
        }
        epoch_client::check_mask(&lp, &record.mask)?;
        let tau = record.sketch.probes();
        let mut windows = Vec::with_capacity(plans.len());
        let mut diff = 0;
        for (index, p) in plans.iter().enumerate() {
            if p.first >= cfg.t_slots()
                || p.rows == 0
                || p.rows > cfg.t_slots() - p.first
                || p.correction.len() != p.rows * lp.n_cols
                || p.correction.iter().any(|&a| a >= Q_STREAM)
                || plans[..index]
                    .iter()
                    .any(|other| std::ptr::eq(other.key.session, p.key.session))
            {
                return Err(StreamReject::Shape);
            }
            // Setting b=0 in the check verifies M alone. No encryption is
            // generated, so none of the planned query slots are consumed.
            let table = p.key.table(&record)?;
            let g = record
                .sketch
                .probes_inner
                .read()
                .unwrap_or_else(|e| e.into_inner());
            let mut slots = Vec::with_capacity(p.rows);
            for (dr, m) in p.correction.chunks_exact(lp.n_cols).enumerate() {
                let t = (p.first + dr) * tau;
                let tags = &table.tags[t..t + tau];
                for (r, &tag) in g.rho.iter().zip(tags) {
                    diff |= dot_q(r, m) ^ tag;
                }
                slots.push(Row {
                    input: Words::new(Vec::with_capacity(lp.k)),
                    phase: if compact.is_some() {
                        Phase::Short(Zeroizing::new(Vec::with_capacity(lp.n_cols)))
                    } else {
                        Phase::Wide(Zeroizing::new(Vec::with_capacity(lp.n_cols)))
                    },
                    tags: Words::new(tags.to_vec()),
                });
            }
            windows.push(Window {
                session: p.key.session,
                first: p.first,
                slots,
            });
        }
        // All keys and all rows pass or none get a decryption-key read.
        if std::hint::black_box(diff) != 0 {
            return Err(StreamReject::Direct);
        }
        let inner = record
            .sketch
            .probes_inner
            .get_mut()
            .unwrap_or_else(|e| e.into_inner());
        // Leave c0 in the original record so that Drop zeroizes it.
        let probes = if let Some(max) = compact {
            let seed = inner.seed.take().ok_or(StreamReject::Shape)?;
            let images = inner
                .u
                .iter()
                .map(|u| Words::Packed(Zeroizing::new(pack_bits(u, STREAM_Q_BITS))))
                .collect();
            Probes::Seeded { seed, images, max }
        } else {
            Probes::Wide(BsgsSubringProbes {
                seed: None,
                rho: std::mem::take(&mut inner.rho),
                u: std::mem::take(&mut inner.u),
                c0: Vec::new(),
            })
        };
        drop(record.sketch);
        let d = cfg.d_feat;
        for w in &mut windows {
            epoch_client::products(
                &w.session.s,
                lp.k_tiles,
                |i| expand_bsgs_a_block(&lp.seed, cfg, lp.layer, i),
                |b, sa| {
                    let count = d.min(lp.k - b * d);
                    for (i, row) in w.slots.iter_mut().enumerate() {
                        let start = (w.first + i) * d;
                        row.input
                            .wide_mut()
                            .extend_from_slice(&sa[start..start + count]);
                    }
                },
            );
            for (i, row) in w.slots.iter_mut().enumerate() {
                let mut noise = w.session.query_noise(lp.layer, w.first + i);
                for a in row.input.wide_mut().iter_mut() {
                    *a = subq(*a, res_small(cbd_with_eta(&mut noise, cfg.cbd_eta())));
                }
                if compact.is_some() {
                    row.input.pack();
                    row.tags.pack();
                }
            }
            w.session.phase_products(&record.mask, |b, phase| {
                let count = d.min(lp.n_cols - b * d);
                for (i, row) in w.slots.iter_mut().enumerate() {
                    let start = (w.first + i) * d;
                    let v = &phase[start..start + count];
                    match &mut row.phase {
                        Phase::Wide(dest) => dest.extend_from_slice(v),
                        Phase::Short(dest) => dest.extend(v.iter().copied().map(phase32::pack)),
                        Phase::Spent => unreachable!(),
                    }
                }
            });
        }
        Ok(Self {
            lp,
            probes: Some(probes),
            windows,
            pending: None,
        })
    }

    pub fn layer(&self) -> &BsgsSubringLayerParams {
        &self.lp
    }
    pub fn is_retired(&self) -> bool {
        self.probes.is_none()
    }

    /// Live arithmetic payload. Excludes session keys, ledger, allocation
    /// metadata, transport and pending ciphertext copies.
    pub fn payload_bytes(&self) -> usize {
        let Some(p) = &self.probes else { return 0 };
        let probes = match p {
            Probes::Wide(g) => 8 * g.rho.len() * (self.lp.n_cols + self.lp.k),
            Probes::Seeded { seed, images, .. } => {
                seed.len() + images.iter().map(Words::bytes).sum::<usize>()
            }
        };
        let rows = self
            .windows
            .iter()
            .flat_map(|w| &w.slots)
            .map(|r| r.input.bytes() + r.phase.bytes() + r.tags.bytes())
            .sum::<usize>();
        probes + rows
    }

    /// Index is the position in the authenticated local plan list.
    /// Serial use per layer. The client holds the pending request internally.
    pub fn query_slice_i16(
        &mut self,
        index: usize,
        x: &[i16],
        first: usize,
        rows: usize,
    ) -> Result<BsgsSubringBatchQuery, StreamError> {
        if self.is_retired() || self.pending.is_some() {
            return Err(StreamError::Params);
        }
        let lp = &self.lp;
        let w = self.windows.get_mut(index).ok_or(StreamError::Shape)?;
        let offset = first.checked_sub(w.first).ok_or(StreamError::Shape)?;
        if rows == 0
            || offset >= w.slots.len()
            || rows > w.slots.len() - offset
            || x.len() != rows * lp.k
        {
            return Err(StreamError::Shape);
        }
        if let Some(Probes::Seeded { max, .. }) = &self.probes {
            if x.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0) > *max {
                return Err(StreamError::MessageRange);
            }
        }
        lp.check_window_i16(x)?;
        w.session.reserve_slots(lp.layer, first, rows)?;
        let mut b = vec![0i64; x.len()];
        let zero = vec![0i64; lp.k];
        for (i, r) in w.slots[offset..offset + rows].iter_mut().enumerate() {
            let slice = i * lp.k..(i + 1) * lp.k;
            r.input.with(lp.k, |input| {
                i16::encrypt_slot_center(
                    input,
                    &zero,
                    &x[slice.clone()],
                    lp.delta_bits,
                    &mut b[slice],
                )
            });
            // Dropping a Zeroizing allocation releases the slot immediately.
            drop(std::mem::take(&mut r.input));
        }
        self.pending = Some((
            index,
            BsgsSubringPending {
                session_id: Arc::clone(&w.session.session_id),
                layer: lp.layer,
                row_offset: first,
                active_rows: rows,
                k: lp.k,
                b_packed: b.clone(),
                context: lp.query_context(),
            },
        ));
        Ok(BsgsSubringBatchQuery {
            layer: lp.layer,
            row_offset: first,
            active_rows: rows,
            k: lp.k,
            b_packed: b,
        })
    }

    pub fn verify_and_decrypt(
        &mut self,
        resp: &BsgsSubringResponse,
    ) -> Result<Vec<i64>, StreamReject> {
        let (index, p) = self.pending.take().ok_or(StreamReject::Shape)?;
        let lp = &self.lp;
        let w = &mut self.windows[index];
        let result = w.session.check_reply_shape(&p, lp, resp).and_then(|_| {
            let g = self.probes.as_ref().ok_or(StreamReject::Direct)?;
            let offset = p.row_offset - w.first;
            let slots = &mut w.slots[offset..offset + p.active_rows];
            let mut diff = 0;
            // Expand a lane once for the entire batch. No phase may be
            // read until every checked equation on every row has passed.
            let tau = g.count();
            for pt in 0..tau {
                g.with_lane(lp, pt, |rho, u| {
                    for (dr, row) in slots.iter().enumerate() {
                        let b = &p.b_packed[dr * lp.k..(dr + 1) * lp.k];
                        let y = &resp.b_star[dr * lp.n_cols..(dr + 1) * lp.n_cols];
                        let tag = row.tags.with(tau, |tags| tags[pt]);
                        diff |= dot_q(rho, y) ^ addq(dot_q_signed(u, b), tag);
                    }
                });
            }
            if std::hint::black_box(diff) != 0 {
                return Err(StreamReject::Direct);
            }
            let mut out = vec![0; resp.b_star.len()];
            for (i, r) in slots.iter_mut().enumerate() {
                let start = i * lp.n_cols;
                let y = &resp.b_star[start..start + lp.n_cols];
                let dst = &mut out[start..start + lp.n_cols];
                match std::mem::take(&mut r.phase) {
                    Phase::Wide(phase) => {
                        ntt_q_simd::decrypt_round_shift(&phase, y, lp.delta_bits, dst)
                    }
                    Phase::Short(phase) => {
                        for ((value, &h), &reply) in dst.iter_mut().zip(phase.iter()).zip(y) {
                            *value = phase32::recover(h, reply);
                        }
                    }
                    Phase::Spent => unreachable!("slot already consumed"),
                }
                drop(std::mem::take(&mut r.tags));
            }
            Ok(out)
        });
        if result.is_err() {
            self.probes = None;
            self.windows.clear();
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture(cfg: BsgsSubringConfig) -> (IntWeight, BsgsSubringServerLayer, BsgsPublicMask) {
        let weights = (0..37 * 43).map(|i| (i * 13 % 35) as i8 - 17).collect();
        let w = IntWeight::from_integers(37, 43, weights).unwrap();
        let (server, mask) = BsgsSubringServerLayer::setup(&cfg, &[31; 32], 7, &w).unwrap();
        (w, server, mask)
    }
    fn session(cfg: &BsgsSubringConfig, b: u8) -> BsgsSubringSession {
        BsgsSubringSession::new(cfg, &[31; 32], &SeedSource::FixedForBenchmark(&[b; 32])).unwrap()
    }
    fn select(bank: &BsgsPrestagedMasks, t: usize, count: usize) -> Vec<u64> {
        let mut m = Vec::new();
        for slot in t..t + count {
            for j in 0..bank.n_cols {
                m.push(bank.m_blocks[j / bank.d_feat][slot * bank.d_feat + j % bank.d_feat]);
            }
        }
        m
    }
    fn record(
        w: &IntWeight,
        s: &BsgsSubringServerLayer,
        mask: &BsgsPublicMask,
    ) -> BsgsSketchRecord {
        let sk = s.build_sketch(w, &SeedSource::OsEntropy, 3).unwrap();
        BsgsSketchRecord::new(s.public, mask.clone(), sk).unwrap()
    }
    #[test]
    fn exact_ciphertext_and_output_across_windows() {
        for cfg in [
            BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap(),
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let (w, s, mask) = fixture(cfg);
            let original = session(&cfg, 1);
            // Only an equivalence test: both clients encrypt identical inputs
            // with identical coins, no distinct plaintext ever reuses a mask.
            let parallel = session(&cfg, 1);
            let b = s.prestage_ksk(original.ksk()).unwrap();
            let key = BsgsCheckKey::new(&parallel).unwrap();
            let start = cfg.t_slots() - 4;
            let plan = BsgsWindowPlan {
                key: &key,
                first: start,
                rows: 4,
                correction: &select(&b, start, 4),
            };
            let mut c = BsgsWindowClient::prepare(record(&w, &s, &mask), &[plan]).unwrap();
            assert_eq!(parallel.sk_reads(), 1);
            let r = record(&w, &s, &mask);
            let mut full = BsgsEpochClient::new(&original, &r).unwrap();
            full.stage_inputs(start + 1).unwrap();
            assert_eq!(
                c.query_slice_i16(0, &[1; 37], start - 1, 1).err(),
                Some(StreamError::Shape)
            );
            let mut live = c.payload_bytes();
            for (t, count) in [(start, 3), (start + 3, 1)] {
                let x: Vec<_> = (0..count * w.k)
                    .map(|j| if j % 2 == 0 { 511i16 } else { -511 })
                    .collect();
                let q = c.query_slice_i16(0, &x, t, count).unwrap();
                assert!(c.query_slice_i16(0, &x, t, count).is_err());
                let (other, p) = full.query_slice_i16(&x, t, count).unwrap();
                assert_eq!(q.b_packed, other.b_packed);
                let a = s.respond_slice(&w, &q, &b).unwrap();
                let y = c.verify_and_decrypt(&a).unwrap();
                assert_eq!(y, full.verify_and_decrypt_slice(p, &a).unwrap());
                for (row, out) in x.chunks_exact(w.k).zip(y.chunks_exact(w.n)) {
                    for (j, &v) in out.iter().enumerate() {
                        let dot: i64 = row
                            .iter()
                            .enumerate()
                            .map(|(k, &x)| x as i64 * w.w[k * w.n + j] as i64)
                            .sum();
                        assert_eq!(dot, v);
                    }
                }
                live -= 8 * count * (w.k + w.n + 3);
                assert_eq!(c.payload_bytes(), live);
                assert!(c.verify_and_decrypt(&a).is_err());
                assert_eq!(
                    parallel.query_slice_i16(&s.public, &x, t, count).err(),
                    Some(StreamError::SecretReuse)
                );
            }
            assert_eq!(parallel.sk_reads(), 1);
            assert_eq!(live, 8 * 3 * (w.n + w.k));
        }
    }
    #[test]
    fn seeded_record_matching_and_phase_gate() {
        let cfg = BsgsSubringConfig::everyday80();
        let (w, s, mask) = fixture(cfg);
        let coins = SeedSource::FixedForBenchmark(&[47; 32]);
        let rec = |sk| BsgsSketchRecord::new(s.public, mask.clone(), sk).unwrap();
        let mut v2 = rec(s.build_seeded_sketch(&w, &coins, 3).unwrap())
            .encode()
            .unwrap();
        let v1 = rec(s.build_sketch(&w, &coins, 3).unwrap())
            .encode()
            .unwrap();
        assert_eq!(&v1[..8], BSGS_SKETCH_RECORD_MAGIC);
        assert_eq!(&v2[..8], BSGS_SEEDED_MAGIC);
        assert!(v2.len() < v1.len());
        let mut restored = BsgsSketchRecord::decode(&v2).unwrap();
        assert_eq!(restored.encode().unwrap(), v2);
        // Removing only the private generator restores every v1 byte.
        restored.sketch.probes_inner.get_mut().unwrap().seed = None;
        assert_eq!(restored.encode().unwrap(), v1);
        let seed_byte = v2
            .iter()
            .zip(v1.iter())
            .skip(8)
            .position(|(a, b)| a != b)
            .unwrap()
            + 8;
        v2[seed_byte] ^= 1;
        assert!(BsgsSketchRecord::decode(&v2).is_err());
        v2[seed_byte] ^= 1;
        let decode = || BsgsSketchRecord::decode(&v2).unwrap();

        // Equivalence control: both local clients have identical benchmark
        // coins and see identical inputs. Only one query is dispatched.
        let u = session(&cfg, 91);
        let v = session(&cfg, 91);
        let uk = BsgsCheckKey::new(&u).unwrap();
        let vk = BsgsCheckKey::new(&v).unwrap();
        let b = s.prestage_ksk(u.ksk()).unwrap();
        let corr = select(&b, 3, 5);
        let plans = [BsgsWindowPlan {
            key: &uk,
            first: 3,
            rows: 5,
            correction: &corr,
        }];
        let wide_plan = [BsgsWindowPlan {
            key: &vk,
            first: 3,
            rows: 5,
            correction: &corr,
        }];
        assert!(BsgsWindowClient::prepare_compact(restored, &plans, 511).is_err());
        let mut bad_seed = decode();
        bad_seed
            .sketch
            .probes_inner
            .get_mut()
            .unwrap()
            .seed
            .as_mut()
            .unwrap()[0] ^= 1;
        assert!(BsgsWindowClient::prepare_compact(bad_seed, &plans, 511).is_err());
        let mut wrong_corr = corr.clone();
        wrong_corr[w.n - 1] = addq(wrong_corr[w.n - 1], 1);
        let wrong = [BsgsWindowPlan {
            key: &uk,
            first: 3,
            rows: 5,
            correction: &wrong_corr,
        }];
        assert_eq!(
            BsgsWindowClient::prepare_compact(decode(), &wrong, 511).err(),
            Some(StreamReject::Direct)
        );
        assert_eq!(u.sk_reads(), 0);
        assert!(!phase32::eligible(&s.public, 0));
        let mut lp = s.public;
        lp.col_l2sq_max = 17408 * 128 * 128;
        lp.col_l1_max = 1365687;
        assert!(phase32::eligible(&lp, 511));
        assert!(!phase32::eligible(&lp, 512));
        lp.col_l2sq_max = u64::MAX;
        assert!(!phase32::eligible(&lp, 511));
        lp = s.public;
        lp.delta_bits -= 1;
        assert!(!phase32::eligible(&lp, 511));
        lp = s.public;
        lp.config = BsgsSubringConfig::standard128();
        assert!(!phase32::eligible(&lp, 511));

        let mut compact = BsgsWindowClient::prepare_compact(decode(), &plans, 511).unwrap();
        let mut wide =
            BsgsWindowClient::prepare(BsgsSketchRecord::decode(&v1).unwrap(), &wide_plan).unwrap();
        let per_row = (w.k * 58).div_ceil(8) + w.n * 4 + 22;
        let base = 32 + 3 * (w.k * 58).div_ceil(8);
        assert_eq!(compact.payload_bytes(), base + 5 * per_row);
        for invalid in [i16::MIN, -512, 512, i16::MAX] {
            assert_eq!(
                compact.query_slice_i16(0, &vec![invalid; w.k], 3, 1).err(),
                Some(StreamError::MessageRange)
            );
        }
        for (first, rows) in [(3, 3), (6, 1), (7, 1)] {
            let x: Vec<i16> = (0..rows * w.k)
                .map(|i| [-511, 0, 511, 1, -8][i % 5])
                .collect();
            let q = compact.query_slice_i16(0, &x, first, rows).unwrap();
            let refq = wide.query_slice_i16(0, &x, first, rows).unwrap();
            assert_eq!(q.b_packed, refq.b_packed);
            let mut response = s.respond_slice(&w, &q, &b).unwrap();
            let full = wide.verify_and_decrypt(&response).unwrap();
            if first == 7 {
                *response.b_star.last_mut().unwrap() = addq(*response.b_star.last().unwrap(), 1);
                assert_eq!(
                    compact.verify_and_decrypt(&response),
                    Err(StreamReject::Direct)
                );
                assert!(compact.is_retired() && compact.payload_bytes() == 0);
            } else {
                let out = compact.verify_and_decrypt(&response).unwrap();
                assert_eq!(out, full);
                for (t, row) in x.chunks_exact(w.k).enumerate() {
                    for j in 0..w.n {
                        let expected: i64 = row
                            .iter()
                            .enumerate()
                            .map(|(k, &a)| a as i64 * w.w[k * w.n + j] as i64)
                            .sum();
                        assert_eq!(out[t * w.n + j], expected);
                    }
                }
                assert_eq!(compact.payload_bytes(), base + (8 - first - rows) * per_row);
                assert_eq!(
                    compact.query_slice_i16(0, &x, first, rows).err(),
                    Some(StreamError::SecretReuse)
                );
            }
        }
        assert_eq!(u.sk_reads(), 1);
    }

    #[test]
    fn compressed_phase_requires_canonical_replies() {
        let cfg = BsgsSubringConfig::everyday80();
        let (w, s, mask) = fixture(cfg);
        for i in 0..2 {
            let client = session(&cfg, 104 + i);
            let key = BsgsCheckKey::new(&client).unwrap();
            let bank = s.prestage_ksk(client.ksk()).unwrap();
            let sk = s
                .build_seeded_sketch(&w, &SeedSource::OsEntropy, 3)
                .unwrap();
            let rec = BsgsSketchRecord::new(s.public, mask.clone(), sk).unwrap();
            let plans = [BsgsWindowPlan {
                key: &key,
                first: 0,
                rows: 2,
                correction: &select(&bank, 0, 2),
            }];
            let mut c = BsgsWindowClient::prepare_compact(rec, &plans, 511).unwrap();
            let q = c.query_slice_i16(0, &[511; 74], 0, 2).unwrap();
            let mut r = s.respond_slice(&w, &q, &bank).unwrap();
            let last = r.b_star.last_mut().unwrap();
            *last = if i == 0 { *last + Q_STREAM } else { u64::MAX };
            assert_eq!(c.verify_and_decrypt(&r), Err(StreamReject::Shape));
            assert!(c.is_retired() && c.payload_bytes() == 0);
        }
    }

    #[test]
    fn preflight_and_group_retirement() {
        let cfg = BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap();
        let (w, s, mask) = fixture(cfg);
        for case in 0..5 {
            let a = session(&cfg, 2 + 2 * case);
            let b = session(&cfg, 3 + 2 * case);
            let ka = BsgsCheckKey::new(&a).unwrap();
            let kb = BsgsCheckKey::new(&b).unwrap();
            let ma = s.prestage_ksk(a.ksk()).unwrap();
            let mb = s.prestage_ksk(b.ksk()).unwrap();
            let mut bank = select(&mb, 4, 2);
            if case == 0 {
                bank[w.n] = addq(bank[w.n], 1);
            }
            let plans = [
                BsgsWindowPlan {
                    key: &ka,
                    first: 2,
                    rows: 2,
                    correction: &select(&ma, 2, 2),
                },
                BsgsWindowPlan {
                    key: if case == 1 { &ka } else { &kb },
                    first: 4,
                    rows: 2,
                    correction: &bank,
                },
            ];
            let c = BsgsWindowClient::prepare(record(&w, &s, &mask), &plans);
            if case <= 1 {
                assert_eq!(
                    c.err(),
                    Some(if case == 0 {
                        StreamReject::Direct
                    } else {
                        StreamReject::Shape
                    })
                );
                assert_eq!((a.sk_reads(), b.sk_reads()), (0, 0));
                continue;
            }
            let mut c = c.unwrap();
            // Consumption through the uncached path rules out a later
            // overlapping request, but does not burn an adjacent free slot.
            let _ = a.query_slice_i16(&s.public, &[1; 37], 3, 1).unwrap();
            assert_eq!(
                c.query_slice_i16(0, &[1; 74], 2, 2).err(),
                Some(StreamError::SecretReuse)
            );
            let q = c.query_slice_i16(0, &[1; 37], 2, 1).unwrap();
            let mut r = s
                .respond_slice(&w, &q, if case == 2 { &mb } else { &ma })
                .unwrap();
            if case == 3 {
                r.b_star.pop();
            }
            if case == 4 {
                r.b_star[0] = addq(r.b_star[0], 1);
            }
            assert_eq!(
                c.verify_and_decrypt(&r).err(),
                Some(if case == 3 {
                    StreamReject::Shape
                } else {
                    StreamReject::Direct
                })
            );
            assert!(c.is_retired());
            assert_eq!(c.payload_bytes(), 0);
            assert!(c.query_slice_i16(1, &[1; 37], 4, 1).is_err());
            assert_eq!((a.sk_reads(), b.sk_reads()), (1, 1));
        }
    }
    #[test]
    fn registered_blocks_require_expected_model_and_mask() {
        let (w, s, mask) = fixture(BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap());
        let (t, m) =
            BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, s.blocks().to_vec())
                .unwrap();
        assert_eq!(s.public, t.public);
        assert_eq!(m, mask);
        let mut wrong = s.blocks().to_vec();
        wrong[0].a_pub[0] = addq(wrong[0].a_pub[0], 1);
        assert!(BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, wrong).is_err());
        assert!(BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, vec![]).is_err());
        let mut other = s.public;
        other.layer += 1;
        assert!(
            BsgsSubringServerLayer::from_trusted_blocks(&other, &w, s.blocks().to_vec()).is_err()
        );
    }
}
