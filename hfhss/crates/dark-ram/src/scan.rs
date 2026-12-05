//! Backend (a): DPF scan reads and DPF write-back over replicated shares (a Duoram-style distributed ORAM).
//!
//! ## State
//! Memory of `N = 2^n` records of `W` words, replicated-shared ([`crate::rss`]): party `j` stores the two
//! components `X_{j+1}, X_{j+2}`, `2 N W` words. Nothing else persists between accesses.
//!
//! ## One access
//! Roles rotate with the access counter `t`: `A = t mod 3`, `B = t + 1`, `H = t + 2`. `X_h` is held by `A, B`,
//! `X_a` by `B, H`, `X_b` by `A, H`. Two DPF pairs `alpha`, `beta` share `e_{r_alpha}` and `e_{r_beta}` at
//! independent uniform points; `A` holds `a^alpha, a^beta`, `B` holds `b^alpha, b^beta`, and `H` holds a copy of
//! `a^alpha` and of `b^beta`. Every party holds at most one key of each pair, so no party learns `r_alpha` or
//! `r_beta`. The shifts `s_k = i - r_k mod 2^n` are opened to all three, and every DPF vector is used rotated:
//! the value at memory position `x` is the key's evaluation at `x - s_k`, a share of `e_i`.
//!
//! - **Read.** `A: <X_h, a^alpha> + <X_b, a^beta>`, `B: <X_h + X_a, b^alpha>`, `H: <X_a, a^alpha> + <X_b, b^beta>`.
//!   Each component is dotted with both keys of one pair (`X_h`: `alpha` at `A, B`; `X_a`: `alpha` at `B, H`;
//!   `X_b`: `beta` at `A, H`), so the three outputs sum to `X_0[i] + X_1[i] + X_2[i] = D[i]`. The outputs are then
//!   reshared to replicated form.
//! - **Add `Delta` at `i`.** The keys carry payload `(1, beta_1, .., beta_W)`: shares of `t = e_r` and
//!   `u_w = beta_w e_r`. The parties open `c_{k,w} = Delta_w - beta_{k,w}` (uniform because `beta` is) and set
//!   `v^k_w = u^k_w + c_{k,w} t^k`, shares of `Delta_w e_i`. Then `X_b += a^alpha_v` (at `A` and `H`),
//!   `X_a += b^beta_v` (at `B` and `H`), and `X_h += a^beta_v - a^alpha_v` at `A`, `X_h += b^alpha_v - b^beta_v`
//!   at `B`. The two `X_h` increments are equal because `a^k_v + b^k_v = Delta e_i` for both `k`, so the
//!   replicas stay equal, and the three increments sum to `b^beta_v + a^beta_v = Delta e_i`.
//! - **Write `M` at `i`** is a read of the old value followed by an add of `M - old`; the `c` opening uses the
//!   unreshared read outputs, so a write is two rounds.
//!
//! This is Duoram's protocol (Vadapalli, Henry, Goldberg, USENIX Security 2023) with its blinded copies
//! recognised as replicated shares (`X_2 = D_0 + D~_1 + zeta_0`, `X_1 = -zeta_0`, `X_0 = -zeta_1` in its notation)
//! and two DPF pairs per access instead of three.
//!
//! ## Security model
//! Semi-honest, one corrupt custodian out of three. No custodian can deal the preprocessing (keys, `r`- and
//! `beta`-shares), because every DPF pair is evaluated by all three. Two sources exist: [`TrustedDealer`], an
//! ideal functionality for tests and benchmarks, and [`crate::dkg::access_preps`], where `A` and `B` generate each
//! pair jointly with `H`'s commodity randomness (semi-honest too: a malicious `H` can make the keys wrong).
//! [`DpfRam::check_replicas`] compares the two copies of every component; it catches a custodian whose stored copy
//! diverged and who reports it (a fault or a wrong write increment), not a malicious one that keeps an honest copy
//! for the check. Read outputs and opened contributions are not authenticated, so no security against a malicious
//! custodian is claimed.
//!
//! ## Engine
//! Memory is visited in chunks of `C = 2^(sub + 3)` records. For a key with shift `s`, chunk `[c0, c0 + C)` needs
//! DPF points `[c0 - s, c0 - s + C)`, which lie in two consecutive aligned DPF blocks; each key keeps a window of
//! two blocks and evaluates one new block per chunk, so a pass evaluates each DPF block once plus one extra block
//! at the start of each thread's range, and reads every memory chunk once for all the keys of a batch. Indices are
//! taken mod `2^n` (the opened shift is reduced mod `2^n`).

use crate::dpf::{self, block_points, DpfKey, DpfScratch, LEAF_BITS};
use crate::rss::{PartyCtx, RssVec, RssWord};
use dark_nonlin::aes_ggm::AesGgm;
use dark_nonlin::dpf_dkg3::Chan3;
use rayon::prelude::*;

/// The abort marker: one byte. Every protocol message is a whole number of words or at least 33 bytes long (DKG
/// level and opening messages), so no legitimate message can equal it.
pub const ABORT_MARKER: [u8; 1] = [0xa5];

pub(crate) fn send_abort_markers(ctx: &PartyCtx, chan: &mut impl Chan3) {
    let (n, p) = (ctx.next(), ctx.prev());
    chan.send(n, ABORT_MARKER.to_vec());
    chan.send(p, ABORT_MARKER.to_vec());
}

/// Role of a party in one access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    A,
    B,
    H,
}

/// Parties playing `A`, `B`, `H` in access number `t`.
pub fn roles(t: u64) -> [usize; 3] {
    let a = (t % 3) as usize;
    [a, (a + 1) % 3, (a + 2) % 3]
}

pub fn role_of(t: u64, me: usize) -> Role {
    let r = roles(t);
    if r[0] == me {
        Role::A
    } else if r[1] == me {
        Role::B
    } else {
        Role::H
    }
}

/// What an access may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessKind {
    /// Payload `(1)`.
    Read,
    /// Payload `(1, beta_1..beta_W)`: read, add or write.
    Modify,
}

/// One party's preprocessing for one access.
#[derive(Clone, Debug)]
pub struct AccessPrep {
    pub t: u64,
    pub kind: AccessKind,
    /// `A: [a^alpha, a^beta]`, `B: [b^alpha, b^beta]`, `H: [a^alpha, b^beta]`.
    pub keys: [DpfKey; 2],
    /// Additive shares of `r_alpha`, `r_beta`.
    pub r_share: [u64; 2],
    /// Additive shares of `beta_alpha`, `beta_beta` (`W` words each; empty for [`AccessKind::Read`]).
    pub beta_share: [Vec<u64>; 2],
}

impl AccessPrep {
    /// Bytes this party receives from the dealer.
    pub fn bytes(&self) -> usize {
        self.keys.iter().map(|k| k.to_bytes().len()).sum::<usize>() + 16 + 8 * (self.beta_share[0].len() + self.beta_share[1].len())
    }
}

/// Ideal preprocessing functionality (see the module's security model).
pub struct TrustedDealer {
    g: AesGgm,
    /// ChaCha20 keyed from the seed: a custodian that sees some of the dealer's words cannot predict the others.
    rng: rand_chacha::ChaCha20Rng,
}

impl TrustedDealer {
    pub fn new(seed: u64) -> Self {
        Self { g: AesGgm::new(), rng: rand::SeedableRng::seed_from_u64(seed ^ 0x6a09_e667_f3bc_c908) }
    }

    fn rnd(&mut self) -> u64 {
        rand::RngCore::next_u64(&mut self.rng)
    }

    fn seed(&mut self) -> [u8; 16] {
        let (x, y) = (self.rnd(), self.rnd());
        ((x as u128) | ((y as u128) << 64)).to_le_bytes()
    }

    fn split3(&mut self, v: u64) -> [u64; 3] {
        let (x, y) = (self.rnd(), self.rnd());
        [x, y, v.wrapping_sub(x).wrapping_sub(y)]
    }

    /// Preprocessing of access `t` for parties `[P0, P1, P2]`.
    pub fn deal(&mut self, t: u64, n_bits: usize, w: usize, kind: AccessKind) -> [AccessPrep; 3] {
        let mask = (1u64 << n_bits) - 1;
        let [pa, pb, ph] = roles(t);
        let mut keys_a = Vec::new();
        let mut keys_b = Vec::new();
        let mut r_sh = [[0u64; 3]; 2];
        let mut b_sh: [[Vec<u64>; 3]; 2] = Default::default();
        for k in 0..2 {
            // Shares of r are uniform over Z_{2^64}; the DPF point is r mod 2^n. The opened shift i - r is then
            // uniform over the ring, so its bits above n do not reveal whether i >= r mod 2^n.
            let r = self.rnd();
            let beta: Vec<u64> = match kind {
                AccessKind::Read => vec![],
                AccessKind::Modify => (0..w).map(|_| self.rnd()).collect(),
            };
            let mut payload = vec![1u64];
            payload.extend_from_slice(&beta);
            let (s0, s1) = (self.seed(), self.seed());
            let (ka, kb) = dpf::gen(&self.g, n_bits, r & mask, &payload, s0, s1);
            keys_a.push(ka);
            keys_b.push(kb);
            r_sh[k] = self.split3(r);
            for wi in 0..beta.len() {
                let s = self.split3(beta[wi]);
                for p in 0..3 {
                    b_sh[k][p].push(s[p]);
                }
            }
        }
        let keys_of = |p: usize| -> [DpfKey; 2] {
            if p == pa {
                [keys_a[0].clone(), keys_a[1].clone()]
            } else if p == pb {
                [keys_b[0].clone(), keys_b[1].clone()]
            } else {
                debug_assert_eq!(p, ph);
                [keys_a[0].clone(), keys_b[1].clone()]
            }
        };
        std::array::from_fn(|p| AccessPrep { t, kind, keys: keys_of(p), r_share: [r_sh[0][p], r_sh[1][p]], beta_share: [b_sh[0][p].clone(), b_sh[1][p].clone()] })
    }
}

/// One party's share of the memory.
#[derive(Clone, Debug)]
pub struct RssMem {
    pub me: usize,
    pub n_bits: usize,
    pub w: usize,
    /// `X_{me+1}`, record-major (`a[x * W + j]`).
    pub a: Vec<u64>,
    /// `X_{me+2}`.
    pub b: Vec<u64>,
}

impl RssMem {
    pub fn zeros(me: usize, n_bits: usize, w: usize) -> Self {
        assert!(me < 3, "party {me}");
        assert!((LEAF_BITS..=crate::dpf::MAX_DOMAIN_BITS).contains(&n_bits), "memory of 2^{n_bits} records: the DPF domain is 2^3..2^35");
        assert!(w >= 1, "records need at least one word");
        let n = (1usize << n_bits) * w;
        Self { me, n_bits, w, a: vec![0; n], b: vec![0; n] }
    }

    pub fn records(&self) -> usize {
        1usize << self.n_bits
    }

    /// Component `X_k` (must be one this party holds).
    fn comp(&self, k: usize) -> &[u64] {
        if k == (self.me + 1) % 3 {
            &self.a
        } else {
            assert_eq!(k, (self.me + 2) % 3, "party {} does not hold X_{k}", self.me);
            &self.b
        }
    }
}

/// What a party does with one key during a pass.
#[derive(Clone, Debug)]
enum Use {
    /// `out[slot] += <X_comp, t>` (W words).
    Dot { comp: usize, slot: usize },
    /// `X_comp += sign * (u + c t)` per word.
    Add { comp: usize, neg: bool, c: Vec<u64> },
}

struct Job<'k> {
    key: &'k DpfKey,
    shift: u64,
    uses: Vec<Use>,
}

/// Two consecutive aligned DPF blocks of one key.
struct Window {
    first: usize,
    lo: Vec<u64>,
    hi: Vec<u64>,
}

/// Engine settings.
#[derive(Clone, Copy, Debug)]
pub struct ScanConfig {
    /// DPF block / memory chunk is `2^(sub_depth + 3)` records.
    pub sub_depth: usize,
    /// Threads per pass (`1` = run on the caller's thread).
    pub threads: usize,
}

impl Default for ScanConfig {
    fn default() -> Self {
        Self { sub_depth: 9, threads: 1 }
    }
}

/// Chunk-wise pass over the memory: dot products into `outs` (one `W`-word accumulator per slot) and/or additive
/// updates of the components. Chunks are split among threads in contiguous ranges.
fn pass(g: &AesGgm, mem: &mut RssMem, jobs: &[Job], n_slots: usize, cfg: ScanConfig, pool: Option<&rayon::ThreadPool>) -> Vec<u64> {
    let n_bits = mem.n_bits;
    let w = mem.w;
    let n = 1usize << n_bits;
    let sub = cfg.sub_depth.min(n_bits - LEAF_BITS);
    let span = block_points(sub);
    let n_chunks = n / span;
    let threads = cfg.threads.max(1).min(n_chunks);
    let per = n_chunks.div_ceil(threads);
    let me = mem.me;
    let comp_index = |k: usize| -> usize {
        if k == (me + 1) % 3 {
            0
        } else {
            assert_eq!(k, (me + 2) % 3, "party {me} does not hold X_{k}");
            1
        }
    };
    let any_add = jobs.iter().any(|j| j.uses.iter().any(|u| matches!(u, Use::Add { .. })));
    let any_dot = jobs.iter().any(|j| j.uses.iter().any(|u| matches!(u, Use::Dot { .. })));
    assert!(!(any_add && any_dot), "a pass either reads or writes");
    let mask = (n - 1) as u64;

    // Each thread works on a disjoint record range of both components.
    let (a, b) = (&mut mem.a, &mut mem.b);
    let a_chunks: Vec<&mut [u64]> = a.chunks_mut(per * span * w).collect();
    let b_chunks: Vec<&mut [u64]> = b.chunks_mut(per * span * w).collect();
    let work = |(ti, (ca, cb)): (usize, (&mut [u64], &mut [u64]))| -> Vec<u64> {
        let mut out = vec![0u64; n_slots * w];
        let mut sc = DpfScratch::new();
        let mut wins: Vec<Option<Window>> = (0..jobs.len()).map(|_| None).collect();
        let first_chunk = ti * per;
        let last_chunk = ((ti + 1) * per).min(n_chunks);
        for ch in first_chunk..last_chunk {
            let c0 = ch * span;
            let local = (ch - first_chunk) * span * w;
            for (ji, job) in jobs.iter().enumerate() {
                let l = job.key.payload_len;
                let base = ((c0 as u64).wrapping_sub(job.shift) & mask) as usize;
                let q = base / span;
                let o = base - q * span;
                let nblocks = n_chunks;
                let need_hi = (q + 1) % nblocks;
                let win = &mut wins[ji];
                let reuse = matches!(win, Some(wn) if (wn.first + 1) % nblocks == q);
                if reuse {
                    let wn = win.as_mut().unwrap();
                    std::mem::swap(&mut wn.lo, &mut wn.hi);
                    wn.first = q;
                    dpf::eval_subtree_into(g, job.key, sub, need_hi, &mut wn.hi, &mut sc);
                } else {
                    let mut lo = vec![0u64; span * l];
                    let mut hi = vec![0u64; span * l];
                    dpf::eval_subtree_into(g, job.key, sub, q, &mut lo, &mut sc);
                    dpf::eval_subtree_into(g, job.key, sub, need_hi, &mut hi, &mut sc);
                    *win = Some(Window { first: q, lo, hi });
                }
                let wn = win.as_ref().unwrap();
                // Point for record c0 + j is base + j: lo[o + j] for j < span - o, then hi[j - (span - o)].
                let split = span - o;
                for u in &job.uses {
                    match u {
                        Use::Dot { comp, slot } => {
                            let src: &[u64] = if comp_index(*comp) == 0 { &ca[local..local + span * w] } else { &cb[local..local + span * w] };
                            let acc = &mut out[slot * w..(slot + 1) * w];
                            dot_window(&wn.lo[o..span], &src[..split * w], w, acc);
                            dot_window(&wn.hi[..o], &src[split * w..], w, acc);
                        }
                        Use::Add { comp, neg, c } => {
                            let dst: &mut [u64] = if comp_index(*comp) == 0 { &mut ca[local..local + span * w] } else { &mut cb[local..local + span * w] };
                            let (d0, d1) = dst.split_at_mut(split * w);
                            add_window(&wn.lo, o, span, d0, w, *neg, c);
                            add_window(&wn.hi, 0, span, d1, w, *neg, c);
                        }
                    }
                }
            }
        }
        out
    };
    let parts: Vec<Vec<u64>> = match pool {
        Some(pool) if threads > 1 => pool.install(|| a_chunks.into_par_iter().zip(b_chunks).enumerate().map(work).collect()),
        _ => a_chunks.into_iter().zip(b_chunks).enumerate().map(work).collect(),
    };
    let mut out = vec![0u64; n_slots * w];
    for p in parts {
        for (o, x) in out.iter_mut().zip(p) {
            *o = o.wrapping_add(x);
        }
    }
    out
}

/// `acc[j] += sum_x t[x] * rec[x * w + j]`.
#[inline]
fn dot_window(t: &[u64], rec: &[u64], w: usize, acc: &mut [u64]) {
    debug_assert_eq!(t.len() * w, rec.len());
    if w == 1 {
        let mut s = 0u64;
        for (x, y) in t.iter().zip(rec) {
            s = s.wrapping_add(x.wrapping_mul(*y));
        }
        acc[0] = acc[0].wrapping_add(s);
    } else {
        for (x, r) in t.iter().zip(rec.chunks_exact(w)) {
            for j in 0..w {
                acc[j] = acc[j].wrapping_add(x.wrapping_mul(r[j]));
            }
        }
    }
}

/// `dst[x * w + j] += (+-)(u_j[o + x] + c_j t[o + x])` for the records in `dst`, from one component-major block.
#[inline]
fn add_window(blk: &[u64], o: usize, span: usize, dst: &mut [u64], w: usize, neg: bool, c: &[u64]) {
    let cnt = dst.len() / w;
    let t = &blk[o..o + cnt];
    for j in 0..w {
        let u = &blk[(1 + j) * span + o..(1 + j) * span + o + cnt];
        let cj = c[j];
        for x in 0..cnt {
            let v = u[x].wrapping_add(cj.wrapping_mul(t[x]));
            let d = &mut dst[x * w + j];
            *d = if neg { d.wrapping_sub(v) } else { d.wrapping_add(v) };
        }
    }
}

/// Errors of the scan backend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RamError {
    /// Preprocessing for a different access number, memory shape or kind.
    PrepMismatch(&'static str),
    /// Two holders of a component disagree after the replica check.
    ReplicaMismatch { component: usize },
    /// A peer's coin contribution does not match its commitment.
    CoinMismatch,
    /// A peer's message has the wrong length or encoding.
    Malformed(&'static str),
    /// A backend ran out of a bounded resource (a tree ORAM's stash) and aborted without losing data.
    StashOverflow(&'static str),
    /// The shared state is inconsistent (a block not found, an opened value out of range).
    Corrupt(&'static str),
    /// This party aborted an earlier operation (its own error or a peer's abort marker); the session is over.
    Aborted,
    /// A peer's replica sketch opening does not match the commitment it sent as itself.
    DigestCommitMismatch { peer: usize },
}

/// One party's DPF-scan RAM.
pub struct DpfRam {
    pub mem: RssMem,
    pub g: AesGgm,
    pub cfg: ScanConfig,
    /// Next access number (all three parties advance it together).
    pub t: u64,
    /// Worker pool for passes with `cfg.threads > 1`, built once per thread count.
    pool: Option<(usize, rayon::ThreadPool)>,
    /// Test-only deviation in [`DpfRam::check_replicas`]: echo the peers' messages instead of sketching.
    #[doc(hidden)]
    pub fault_echo_replica: bool,
    /// Set when an operation failed; every later operation is refused.
    poisoned: bool,
}

impl DpfRam {
    pub fn new(mem: RssMem, cfg: ScanConfig) -> Self {
        Self { mem, g: AesGgm::new(), cfg, t: 0, pool: None, fault_echo_replica: false, poisoned: false }
    }

    /// Run one protocol operation. A poisoned party refuses it and re-sends its abort markers. If it fails, this
    /// party is poisoned and sends each peer [`ABORT_MARKER`]: a peer waiting on this party's next message (in this
    /// operation, or the first message of a later one) receives the marker instead, fails its length check, and
    /// aborts in turn, so no honest party waits forever. What an abort does not give: agreement on the outcome. One
    /// bad link can let some parties finish the operation (an add applied to one replica and not another) while
    /// others abort, so after any abort the session's state is discarded or restored from a checkpoint; nothing is
    /// retried (a retry with the same access number would reuse masks and pads).
    pub(crate) fn guarded<C: Chan3, T>(&mut self, ctx: &mut PartyCtx, chan: &mut C, f: impl FnOnce(&mut Self, &mut PartyCtx, &mut C) -> Result<T, RamError>) -> Result<T, RamError> {
        if self.poisoned {
            // Refuse, and tell the peers again: a peer that did not see the earlier marker (it finished that
            // operation) is now waiting on this party's first message of a new operation, on a new channel.
            send_abort_markers(ctx, chan);
            return Err(RamError::Aborted);
        }
        let r = f(self, ctx, chan);
        if r.is_err() {
            self.poison_and_abort(ctx, chan);
        }
        r
    }

    /// Mark this party aborted and tell both peers.
    pub fn poison_and_abort(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3) {
        if !self.poisoned {
            self.poisoned = true;
            send_abort_markers(ctx, chan);
        }
    }

    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    pub(crate) fn pool_threads(&self) -> Option<usize> {
        self.pool.as_ref().map(|p| p.0)
    }
    pub(crate) fn build_pool(&mut self, th: usize) {
        self.pool = Some((th, rayon::ThreadPoolBuilder::new().num_threads(th).build().expect("thread pool")));
    }
    pub(crate) fn pool_ref(&self) -> Option<&rayon::ThreadPool> {
        self.pool.as_ref().map(|p| &p.1)
    }

    /// One pass with this party's pool.
    fn run_pass(&mut self, jobs: &[Job], n_slots: usize) -> Vec<u64> {
        let th = self.cfg.threads.max(1);
        if th > 1 && self.pool.as_ref().map(|p| p.0) != Some(th) {
            self.pool = Some((th, rayon::ThreadPoolBuilder::new().num_threads(th).build().expect("thread pool")));
        }
        let pool = self.pool.as_ref().map(|p| &p.1);
        pass(&self.g, &mut self.mem, jobs, n_slots, self.cfg, pool)
    }

    fn check_prep(&self, p: &AccessPrep, t: u64, need: AccessKind) -> Result<(), RamError> {
        if p.t != t {
            return Err(RamError::PrepMismatch("access number"));
        }
        if need == AccessKind::Modify && p.kind != AccessKind::Modify {
            return Err(RamError::PrepMismatch("read-only preprocessing for a modifying access"));
        }
        for k in &p.keys {
            if k.domain_bits != self.mem.n_bits {
                return Err(RamError::PrepMismatch("key domain differs from the memory size"));
            }
            let want_l = if p.kind == AccessKind::Read { 1 } else { 1 + self.mem.w };
            if k.payload_len != want_l {
                return Err(RamError::PrepMismatch("key payload length"));
            }
        }
        if p.kind == AccessKind::Modify && p.beta_share.iter().any(|b| b.len() != self.mem.w) {
            return Err(RamError::PrepMismatch("beta shares"));
        }
        Ok(())
    }

    /// Open `s_k = i - r_k mod 2^n` for every access and both pairs (one round).
    fn open_shifts(&self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], preps: &[AccessPrep]) -> Result<Vec<[u64; 2]>, RamError> {
        let msg: Vec<u64> = idx.iter().zip(preps).flat_map(|(i, p)| [i.a.wrapping_sub(p.r_share[0]), i.a.wrapping_sub(p.r_share[1])]).collect();
        let s = ctx.open_masked(chan, &msg)?;
        let mask = (1u64 << self.mem.n_bits) - 1;
        Ok(s.chunks_exact(2).map(|c| [c[0] & mask, c[1] & mask]).collect())
    }

    /// The dot products of this party's read share for access `t` (slot `slot`).
    fn read_jobs<'k>(&self, t: u64, prep: &'k AccessPrep, s: [u64; 2], slot: usize, jobs: &mut Vec<Job<'k>>) {
        let [a, b, h] = roles(t);
        match role_of(t, self.mem.me) {
            Role::A => {
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Dot { comp: h, slot }] });
                jobs.push(Job { key: &prep.keys[1], shift: s[1], uses: vec![Use::Dot { comp: b, slot }] });
            }
            Role::B => {
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Dot { comp: h, slot }, Use::Dot { comp: a, slot }] });
            }
            Role::H => {
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Dot { comp: a, slot }] });
                jobs.push(Job { key: &prep.keys[1], shift: s[1], uses: vec![Use::Dot { comp: b, slot }] });
            }
        }
    }

    /// The increments of this party for access `t` with opened `c` (`c[k]` has `W` words).
    fn add_jobs<'k>(&self, t: u64, prep: &'k AccessPrep, s: [u64; 2], c: [Vec<u64>; 2], jobs: &mut Vec<Job<'k>>) {
        let [a, b, h] = roles(t);
        let [ca, cb] = c;
        match role_of(t, self.mem.me) {
            Role::A => {
                // X_b += a^alpha_v; X_h += a^beta_v - a^alpha_v.
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Add { comp: b, neg: false, c: ca.clone() }, Use::Add { comp: h, neg: true, c: ca }] });
                jobs.push(Job { key: &prep.keys[1], shift: s[1], uses: vec![Use::Add { comp: h, neg: false, c: cb }] });
            }
            Role::B => {
                // X_a += b^beta_v; X_h += b^alpha_v - b^beta_v.
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Add { comp: h, neg: false, c: ca }] });
                jobs.push(Job { key: &prep.keys[1], shift: s[1], uses: vec![Use::Add { comp: a, neg: false, c: cb.clone() }, Use::Add { comp: h, neg: true, c: cb }] });
            }
            Role::H => {
                // X_b += a^alpha_v; X_a += b^beta_v.
                jobs.push(Job { key: &prep.keys[0], shift: s[0], uses: vec![Use::Add { comp: b, neg: false, c: ca }] });
                jobs.push(Job { key: &prep.keys[1], shift: s[1], uses: vec![Use::Add { comp: a, neg: false, c: cb }] });
            }
        }
    }

    /// This party's local read pass for accesses `self.t ..` with opened shifts: its additive output share
    /// (`W` words per access). No communication; the protocol wraps it with the shift opening and the reshare.
    pub fn read_pass(&mut self, preps: &[AccessPrep], shifts: &[[u64; 2]]) -> Vec<u64> {
        let mut jobs = Vec::new();
        for (i, p) in preps.iter().enumerate() {
            self.read_jobs(self.t + i as u64, p, shifts[i], i, &mut jobs);
        }
        self.run_pass(&jobs, preps.len())
    }

    /// This party's local add pass for accesses `self.t ..` with opened shifts and `c` values.
    pub fn add_pass(&mut self, preps: &[AccessPrep], shifts: &[[u64; 2]], c: &[[Vec<u64>; 2]]) {
        let mut jobs = Vec::new();
        for (i, p) in preps.iter().enumerate() {
            self.add_jobs(self.t + i as u64, p, shifts[i], c[i].clone(), &mut jobs);
        }
        self.run_pass(&jobs, 0);
    }

    /// Additive read shares (`W` words per access), before resharing.
    fn read_additive(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], preps: &[AccessPrep]) -> Result<(Vec<u64>, Vec<[u64; 2]>), RamError> {
        assert_eq!(idx.len(), preps.len());
        for (i, p) in preps.iter().enumerate() {
            self.check_prep(p, self.t + i as u64, AccessKind::Read)?;
        }
        let shifts = self.open_shifts(ctx, chan, idx, preps)?;
        let out = self.read_pass(preps, &shifts);
        Ok((out, shifts))
    }

    /// Batched reads: one shift round, one pass over the memory for all accesses, one reshare round.
    pub fn read_batch(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], preps: &[AccessPrep]) -> Result<Vec<RssVec>, RamError> {
        // The batch size is public: an empty batch exchanges nothing.
        if idx.is_empty() && preps.is_empty() {
            return if self.poisoned { Err(RamError::Aborted) } else { Ok(Vec::new()) };
        }
        self.guarded(ctx, chan, |s, ctx, chan| s.read_batch_inner(ctx, chan, idx, preps))
    }

    fn read_batch_inner(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], preps: &[AccessPrep]) -> Result<Vec<RssVec>, RamError> {
        let (out, _) = self.read_additive(ctx, chan, idx, preps)?;
        self.t += idx.len() as u64;
        let r = ctx.reshare(chan, &out)?;
        let w = self.mem.w;
        Ok((0..idx.len()).map(|i| RssVec { a: r.a[i * w..(i + 1) * w].to_vec(), b: r.b[i * w..(i + 1) * w].to_vec() }).collect())
    }

    /// Batched additive updates `D[i_k] += Delta_k` (any indices, repeated ones accumulate): one round, one pass.
    pub fn add_batch(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], delta: &[RssVec], preps: &[AccessPrep]) -> Result<(), RamError> {
        if idx.is_empty() && delta.is_empty() && preps.is_empty() {
            return if self.poisoned { Err(RamError::Aborted) } else { Ok(()) };
        }
        self.guarded(ctx, chan, |s, ctx, chan| s.add_batch_inner(ctx, chan, idx, delta, preps))
    }

    fn add_batch_inner(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: &[RssWord], delta: &[RssVec], preps: &[AccessPrep]) -> Result<(), RamError> {
        assert_eq!(idx.len(), preps.len());
        assert_eq!(idx.len(), delta.len());
        let w = self.mem.w;
        for (i, p) in preps.iter().enumerate() {
            self.check_prep(p, self.t + i as u64, AccessKind::Modify)?;
        }
        // One round: shifts and c = Delta - beta for both pairs.
        let mut msg = Vec::with_capacity(idx.len() * (2 + 2 * w));
        for (k, p) in preps.iter().enumerate() {
            msg.push(idx[k].a.wrapping_sub(p.r_share[0]));
            msg.push(idx[k].a.wrapping_sub(p.r_share[1]));
            for pair in 0..2 {
                msg.extend((0..w).map(|j| delta[k].a[j].wrapping_sub(p.beta_share[pair][j])));
            }
        }
        let opened = ctx.open_masked(chan, &msg)?;
        let mask = (1u64 << self.mem.n_bits) - 1;
        let mut jobs = Vec::new();
        for (k, p) in preps.iter().enumerate() {
            let o = &opened[k * (2 + 2 * w)..(k + 1) * (2 + 2 * w)];
            let s = [o[0] & mask, o[1] & mask];
            let c = [o[2..2 + w].to_vec(), o[2 + w..2 + 2 * w].to_vec()];
            self.add_jobs(self.t + k as u64, p, s, c, &mut jobs);
        }
        self.run_pass(&jobs, 0);
        self.t += idx.len() as u64;
        Ok(())
    }

    /// `D[i] = M`: two rounds (shifts; `c = M - old - beta`), a read pass and an update pass.
    pub fn write(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: RssWord, val: &RssVec, prep: &AccessPrep) -> Result<(), RamError> {
        self.guarded(ctx, chan, |s, ctx, chan| s.write_inner(ctx, chan, idx, val, prep))
    }

    fn write_inner(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, idx: RssWord, val: &RssVec, prep: &AccessPrep) -> Result<(), RamError> {
        let w = self.mem.w;
        self.check_prep(prep, self.t, AccessKind::Modify)?;
        let (old, shifts) = self.read_additive(ctx, chan, &[idx], std::slice::from_ref(prep))?;
        // c_k = M - old - beta_k: this party's additive contribution is M.a - old_me - beta_k,me.
        let msg: Vec<u64> = (0..2).flat_map(|k| (0..w).map(move |j| (k, j))).map(|(k, j)| val.a[j].wrapping_sub(old[j]).wrapping_sub(prep.beta_share[k][j])).collect();
        let opened = ctx.open_masked(chan, &msg)?;
        let c = [opened[..w].to_vec(), opened[w..].to_vec()];
        let mut jobs = Vec::new();
        self.add_jobs(self.t, prep, shifts[0], c, &mut jobs);
        self.run_pass(&jobs, 0);
        self.t += 1;
        Ok(())
    }

    /// Replica check, four rounds. A joint coin is tossed by commit-then-reveal (each party's contribution is
    /// fixed before it sees another's); then each party commits to the sketch of the component it shares with each
    /// peer, bound to its own identity and the peer's (`H(label, sender, receiver, digest, salt)`), and opens it in
    /// the next round; each party checks the peer's opening against the peer's commitment and against its own sketch.
    ///
    /// What it catches: a custodian whose stored copy of a component differs from its co-holder's and who reports
    /// the sketch of the copy it stores, where the copies already differ when the coin is tossed (a corrupted or
    /// wrongly updated copy), except with probability `2 / p61`; a change made after the coin is known can be chosen
    /// to cancel in the sketch,
    /// over the coin. Binding the commitment to the sender stops a custodian from echoing its co-holder's sketch
    /// without computing one. What it does not catch: a malicious custodian that keeps an honest copy for the check
    /// and uses another in reads and writes; read outputs are not authenticated, so the backend's security against
    /// a malicious custodian is not claimed.
    pub fn check_replicas(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, contribution: [u8; 16], salt: [u8; 16]) -> Result<(), RamError> {
        self.guarded(ctx, chan, |s, ctx, chan| s.check_replicas_inner(ctx, chan, contribution, salt))
    }

    fn check_replicas_inner(&self, ctx: &mut PartyCtx, chan: &mut impl Chan3, contribution: [u8; 16], salt: [u8; 16]) -> Result<(), RamError> {
        use dark_nonlin::turboshake::turboshake256;
        let h = |label: &[u8], parts: &[&[u8]]| -> Vec<u8> {
            let mut m = label.to_vec();
            for p in parts {
                m.extend_from_slice(p);
            }
            let mut out = vec![0u8; 32];
            turboshake256(&m, 0x1F, &mut out);
            out
        };
        let commit = |c: &[u8; 16], who: usize| h(b"dark-ram/replica-coin", &[&[who as u8], c]);
        let [cn, cp] = ctx.broadcast(chan, commit(&contribution, ctx.me));
        let [on, op] = ctx.broadcast(chan, contribution.to_vec());
        let (n, p) = (ctx.next(), ctx.prev());
        let on: [u8; 16] = on.as_slice().try_into().map_err(|_| RamError::CoinMismatch)?;
        let op: [u8; 16] = op.as_slice().try_into().map_err(|_| RamError::CoinMismatch)?;
        if commit(&on, n) != cn || commit(&op, p) != cp {
            return Err(RamError::CoinMismatch);
        }
        let coin = (u128::from_le_bytes(contribution) ^ u128::from_le_bytes(on) ^ u128::from_le_bytes(op)).to_le_bytes();
        let me = ctx.me;
        let dcommit = |sender: usize, receiver: usize, d: &[u8], salt: &[u8]| h(b"dark-ram/replica-digest", &[&[sender as u8, receiver as u8], d, salt]);
        if self.fault_echo_replica {
            // Test-only deviation: send back whatever the peers send, computing no sketch.
            ctx.stats.rounds += 2;
            let (gn, gp) = (chan.recv(n), chan.recv(p));
            chan.send(n, gn);
            chan.send(p, gp);
            let (rn, rp) = (chan.recv(n), chan.recv(p));
            chan.send(n, rn);
            chan.send(p, rp);
            return Ok(());
        }
        let dn = crate::rss::words_to_bytes(&self.replica_digest(n, coin));
        let dp = crate::rss::words_to_bytes(&self.replica_digest(p, coin));
        // Round 3: commitments; round 4: openings.
        ctx.stats.rounds += 2;
        ctx.send_to(chan, n, dcommit(me, n, &dn, &salt));
        ctx.send_to(chan, p, dcommit(me, p, &dp, &salt));
        let (kn, kp) = (chan.recv(n), chan.recv(p));
        ctx.send_to(chan, n, [dn.clone(), salt.to_vec()].concat());
        ctx.send_to(chan, p, [dp.clone(), salt.to_vec()].concat());
        let (gn, gp) = (chan.recv(n), chan.recv(p));
        for (q, k, g, mine) in [(n, kn, gn, dn), (p, kp, gp, dp)] {
            if g.len() != 32 || dcommit(q, me, &g[..16], &g[16..]) != k {
                return Err(RamError::DigestCommitMismatch { peer: q });
            }
            if g[..16] != mine[..] {
                // The component shared with peer q is X_{3 - me - q}.
                return Err(RamError::ReplicaMismatch { component: 3 - me - q });
            }
        }
        Ok(())
    }

    /// Sketch of the component this party shares with `peer`, under public coefficients from `coin` (drawn after
    /// the state is fixed). Each 64-bit word is split in two 32-bit halves lifted to `Fp61`, so a nonzero
    /// difference survives with probability at least `1 - 1/p61` per sketch.
    pub fn replica_digest(&self, peer: usize, coin: [u8; 16]) -> [u64; 2] {
        use dark_nonlin::field61::{fp61_add, fp61_mul, P61};
        let me = self.mem.me;
        assert_ne!(peer, me);
        let k = 3 - me - peer; // the component not held by the third party is held by me and peer
        let comp = self.mem.comp(k);
        let aes = dark_nonlin::aes_ggm::Aes128::new(&coin);
        let mut acc = [0u64; 2];
        for (ci, chunk) in comp.chunks(1 << 12).enumerate() {
            let mut blocks: Vec<[u8; 16]> = (0..chunk.len()).map(|i| (((ci << 12) + i) as u128).to_le_bytes()).collect();
            aes.encrypt_blocks(&mut blocks);
            for (x, b) in chunk.iter().zip(&blocks) {
                let r = u128::from_le_bytes(*b);
                let (r0, r1) = ((r as u64) % P61, ((r >> 64) as u64) % P61);
                acc[0] = fp61_add(acc[0], fp61_mul(r0, x & 0xffff_ffff));
                acc[1] = fp61_add(acc[1], fp61_mul(r1, x >> 32));
            }
        }
        acc
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rss::{local_own_seed, local_pair_seeds};
    use dark_nonlin::dpf_dkg3::mem_mesh;

    /// Read-only preprocessing (payload `(1)`) cannot drive an add: it is refused before any message is sent.
    #[test]
    fn rejects_read_only_preprocessing_for_an_add() {
        let mut d = TrustedDealer::new(3);
        let preps = d.deal(0, 6, 1, AccessKind::Read);
        let mut ram = DpfRam::new(RssMem::zeros(0, 6, 1), ScanConfig::default());
        let mut ctx = PartyCtx::new(0, local_pair_seeds(1)[0], local_own_seed(1, 0));
        let mut chans = mem_mesh();
        let r = ram.add_batch(&mut ctx, &mut chans[0], &[RssWord::default()], &[RssVec::zeros(1)], &[preps[0].clone()]);
        assert_eq!(r, Err(RamError::PrepMismatch("read-only preprocessing for a modifying access")));
        assert_eq!(ctx.stats.sent_msgs, 0);
        // The refusal ended this party's session.
        assert!(ram.is_poisoned());
        let again = ram.add_batch(&mut ctx, &mut chans[0], &[RssWord::default()], &[RssVec::zeros(1)], &[preps[0].clone()]);
        assert_eq!(again, Err(RamError::Aborted));
        // Preprocessing for another access number is refused too (fresh party).
        let mut ram = DpfRam::new(RssMem::zeros(0, 6, 1), ScanConfig::default());
        let other = d.deal(5, 6, 1, AccessKind::Modify);
        let r = ram.add_batch(&mut ctx, &mut chans[0], &[RssWord::default()], &[RssVec::zeros(1)], &[other[0].clone()]);
        assert_eq!(r, Err(RamError::PrepMismatch("access number")));
    }
}

