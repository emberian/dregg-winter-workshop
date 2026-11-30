//! Three parties on three threads joined by in-process channels. The harness plays the client (it shares
//! inputs and reconstructs outputs) and the trusted preprocessing dealer; each party's protocol code sees only
//! its own state, its preprocessing and the messages it receives.

use crate::rss::{local_own_seed, local_pair_seeds, reconstruct, share_plain, PartyCtx, RssVec, RssWord};
use crate::scan::{AccessKind, AccessPrep, DpfRam, RamError, RssMem, ScanConfig, TrustedDealer};
use dark_nonlin::dpf_dkg3::{mem_mesh, MemChan};

/// One party: its RAM share and its network context.
pub struct Party {
    pub ram: DpfRam,
    pub ctx: PartyCtx,
}

pub struct Cluster {
    pub parties: [Party; 3],
    pub dealer: TrustedDealer,
    pub n_bits: usize,
    pub w: usize,
    /// Bytes of preprocessing sent by the dealer, per party.
    pub dealer_bytes: [u64; 3],
    /// Preprocessing source: the trusted dealer (`false`) or the custodians' own DPF generation (`true`).
    pub dealer_free: bool,
    rng: u64,
}

impl Cluster {
    /// An all-zero memory of `2^n_bits` records of `w` words.
    pub fn new(n_bits: usize, w: usize, cfg: ScanConfig, seed: u64) -> Self {
        assert!((crate::dpf::LEAF_BITS..=crate::dpf::MAX_DOMAIN_BITS).contains(&n_bits), "memory of 2^{n_bits} records: the DPF domain is 2^3..2^35");
        let seeds = local_pair_seeds(seed);
        let parties = std::array::from_fn(|me| Party { ram: DpfRam::new(RssMem::zeros(me, n_bits, w), cfg), ctx: PartyCtx::new(me, seeds[me], local_own_seed(seed, me)) });
        Self { parties, dealer: TrustedDealer::new(seed), n_bits, w, dealer_bytes: [0; 3], dealer_free: false, rng: seed ^ 0x5851_f42d_4c95_7f2d }
    }

    /// The client's randomness for input sharing.
    pub fn rnd(&mut self) -> u64 {
        self.rng = self.rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Share a plaintext memory (record-major, `2^n_bits * w` words) into the parties.
    pub fn load(&mut self, plain: &[u64]) {
        assert_eq!(plain.len(), (1usize << self.n_bits) * self.w);
        let s = share_plain(plain, || self.rnd());
        for (p, sh) in self.parties.iter_mut().zip(s) {
            p.ram.mem.a = sh.a;
            p.ram.mem.b = sh.b;
        }
    }

    /// Reconstruct the whole memory, checking every replica.
    pub fn open_memory_checked(&self) -> Result<Vec<u64>, crate::rss::ReplicaMismatch> {
        let s: [RssVec; 3] = std::array::from_fn(|j| RssVec { a: self.parties[j].ram.mem.a.clone(), b: self.parties[j].ram.mem.b.clone() });
        reconstruct(&s)
    }

    /// Share words held by the client.
    pub fn share_words(&mut self, v: &[u64]) -> [Vec<RssWord>; 3] {
        let s = share_plain(v, || self.rnd());
        std::array::from_fn(|j| (0..v.len()).map(|i| s[j].word(i)).collect())
    }

    pub fn share_vec(&mut self, v: &[u64]) -> [RssVec; 3] {
        share_plain(v, || self.rnd())
    }

    fn deal(&mut self, count: usize, kind: AccessKind) -> Result<[Vec<AccessPrep>; 3], RamError> {
        let t0 = self.parties[0].ram.t;
        assert!(self.parties.iter().all(|p| p.ram.t == t0), "parties disagree on the access counter");
        if self.dealer_free {
            let (n_bits, w) = (self.n_bits, self.w);
            let [a, b, c] = self.run3([(), (), ()], |p, ch, ()| {
                if p.ram.is_poisoned() {
                    return Err(RamError::Aborted);
                }
                let r = crate::dkg::access_preps(&mut p.ctx, ch, &p.ram.g, t0, count, n_bits, w, kind);
                if r.is_err() {
                    p.ram.poison_and_abort(&mut p.ctx, ch);
                }
                r
            });
            return Ok([a?, b?, c?]);
        }
        let mut out: [Vec<AccessPrep>; 3] = Default::default();
        for i in 0..count {
            let d = self.dealer.deal(t0 + i as u64, self.n_bits, self.w, kind);
            for (p, x) in d.into_iter().enumerate() {
                self.dealer_bytes[p] += x.bytes() as u64;
                out[p].push(x);
            }
        }
        Ok(out)
    }

    /// Run `f` on all three parties concurrently with a fresh in-process mesh.
    pub fn run3<I: Send, R: Send>(&mut self, inputs: [I; 3], f: impl Fn(&mut Party, &mut MemChan, I) -> R + Sync) -> [R; 3] {
        let chans = mem_mesh();
        let f = &f;
        std::thread::scope(|sc| {
            // Each thread hands its channel back, so no endpoint closes while a peer may still send to it (an abort
            // marker after this party has finished); the channels are dropped once all three have returned.
            let hs: Vec<_> = self
                .parties
                .iter_mut()
                .zip(chans)
                .zip(inputs)
                .map(|((p, mut ch), inp)| {
                    sc.spawn(move || {
                        let r = f(p, &mut ch, inp);
                        (r, ch)
                    })
                })
                .collect();
            let done: Vec<(R, MemChan)> = hs.into_iter().map(|h| h.join().expect("party thread panicked")).collect();
            let mut it = done.into_iter().map(|(r, _ch)| r);
            [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
        })
    }

    /// Batched reads at shared indices; returns each party's replicated output shares.
    pub fn read_batch_shared(&mut self, idx: [Vec<RssWord>; 3]) -> Result<[Vec<RssVec>; 3], RamError> {
        let preps = self.deal(idx[0].len(), AccessKind::Read)?;
        let inputs: [(Vec<RssWord>, Vec<AccessPrep>); 3] = {
            let mut i = idx.into_iter().zip(preps);
            std::array::from_fn(|_| i.next().unwrap())
        };
        let r = self.run3(inputs, |p, ch, (ix, pr)| p.ram.read_batch(&mut p.ctx, ch, &ix, &pr));
        let [a, b, c] = r;
        Ok([a?, b?, c?])
    }

    /// Batched additive updates at shared indices.
    pub fn add_batch_shared(&mut self, idx: [Vec<RssWord>; 3], delta: [Vec<RssVec>; 3]) -> Result<(), RamError> {
        let preps = self.deal(idx[0].len(), AccessKind::Modify)?;
        let inputs: [(Vec<RssWord>, Vec<RssVec>, Vec<AccessPrep>); 3] = {
            let mut ish = idx.into_iter();
            let mut d = delta.into_iter();
            let mut pr = preps.into_iter();
            std::array::from_fn(|_| (ish.next().unwrap(), d.next().unwrap(), pr.next().unwrap()))
        };
        let [a, b, c] = self.run3(inputs, |p, ch, (ix, d, pr)| p.ram.add_batch(&mut p.ctx, ch, &ix, &d, &pr));
        a?;
        b?;
        c
    }

    /// Overwrite at a shared index with a shared value.
    pub fn write_shared(&mut self, idx: [RssWord; 3], val: [RssVec; 3]) -> Result<(), RamError> {
        let preps = self.deal(1, AccessKind::Modify)?;
        let inputs: [(RssWord, RssVec, AccessPrep); 3] = {
            let mut v = val.into_iter();
            let mut pr = preps.into_iter();
            std::array::from_fn(|j| (idx[j], v.next().unwrap(), pr.next().unwrap().pop().unwrap()))
        };
        let [a, b, c] = self.run3(inputs, |p, ch, (ix, v, pr)| p.ram.write(&mut p.ctx, ch, ix, &v, &pr));
        a?;
        b?;
        c
    }

    /// Tensor reads at plaintext `(row, column)` indices; preprocessing from `dealer` or, with `dealer_free`, the
    /// custodians' DKG. Outputs reconstructed.
    pub fn read_batch_tensor(&mut self, shape: crate::tensor::TensorShape, idx: &[(u64, u64)], dealer: &mut crate::tensor::TensorDealer) -> Result<Vec<Vec<u64>>, RamError> {
        let t0 = self.parties[0].ram.t;
        let hs = self.share_words(&idx.iter().map(|x| x.0).collect::<Vec<_>>());
        let ls = self.share_words(&idx.iter().map(|x| x.1).collect::<Vec<_>>());
        let mut preps: [Vec<crate::tensor::TensorPrep>; 3] = Default::default();
        if self.dealer_free {
            let count = idx.len();
            let [a, b, c] = self.run3([(), (), ()], |p, ch, ()| {
                if p.ram.is_poisoned() {
                    return Err(RamError::Aborted);
                }
                let r = crate::dkg::tensor_preps(&mut p.ctx, ch, &p.ram.g, t0, count, shape);
                if r.is_err() {
                    p.ram.poison_and_abort(&mut p.ctx, ch);
                }
                r
            });
            preps = [a?, b?, c?];
        } else {
            for i in 0..idx.len() {
                for (p, x) in dealer.deal(t0 + i as u64, shape).into_iter().enumerate() {
                    self.dealer_bytes[p] += x.keys.iter().flatten().map(|k| k.to_bytes().len() as u64).sum::<u64>() + 32;
                    preps[p].push(x);
                }
            }
        }
        let inputs: [(Vec<crate::tensor::RssIndex2>, Vec<crate::tensor::TensorPrep>); 3] = {
            let mut pr = preps.into_iter();
            std::array::from_fn(|j| ((0..idx.len()).map(|i| crate::tensor::RssIndex2 { h: hs[j][i], l: ls[j][i] }).collect(), pr.next().unwrap()))
        };
        let [a, b, c] = self.run3(inputs, |p, ch, (ix, pr)| p.ram.read_batch_tensor(&mut p.ctx, ch, shape, &ix, &pr));
        let (a, b, c) = (a?, b?, c?);
        (0..idx.len()).map(|i| reconstruct(&[a[i].clone(), b[i].clone(), c[i].clone()]).map_err(|m| RamError::ReplicaMismatch { component: m.component })).collect()
    }

    /// Replica check run by the parties ([`DpfRam::check_replicas`]).
    pub fn check_replicas(&mut self) -> Result<(), RamError> {
        let r: [([u8; 16], [u8; 16]); 3] = std::array::from_fn(|_| ((self.rnd() as u128 | (self.rnd() as u128) << 64).to_le_bytes(), (self.rnd() as u128 | (self.rnd() as u128) << 64).to_le_bytes()));
        let [a, b, c] = self.run3(r, |p, ch, (coin, salt)| p.ram.check_replicas(&mut p.ctx, ch, coin, salt));
        a?;
        b?;
        c
    }
}

impl crate::RamBackend for Cluster {
    fn n_bits(&self) -> usize {
        self.n_bits
    }
    fn w(&self) -> usize {
        self.w
    }
    fn load(&mut self, plain: &[u64]) {
        Cluster::load(self, plain)
    }
    fn open_memory(&self) -> Result<Vec<u64>, RamError> {
        self.open_memory_checked().map_err(|m| RamError::ReplicaMismatch { component: m.component })
    }
    fn share_words(&mut self, v: &[u64]) -> [Vec<RssWord>; 3] {
        Cluster::share_words(self, v)
    }
    fn share_vec(&mut self, v: &[u64]) -> [RssVec; 3] {
        Cluster::share_vec(self, v)
    }
    fn read_batch_shared(&mut self, idx: [Vec<RssWord>; 3]) -> Result<[Vec<RssVec>; 3], RamError> {
        Cluster::read_batch_shared(self, idx)
    }
    fn add_batch_shared(&mut self, idx: [Vec<RssWord>; 3], delta: [Vec<RssVec>; 3]) -> Result<(), RamError> {
        Cluster::add_batch_shared(self, idx, delta)
    }
    fn write_shared(&mut self, idx: [RssWord; 3], val: [RssVec; 3]) -> Result<(), RamError> {
        Cluster::write_shared(self, idx, val)
    }
    fn cost(&self) -> crate::CostReport {
        crate::CostReport {
            online_bytes: std::array::from_fn(|j| self.parties[j].ctx.stats.sent_bytes),
            rounds: self.parties[0].ctx.stats.rounds,
            dealer_bytes: self.dealer_bytes,
        }
    }
}
