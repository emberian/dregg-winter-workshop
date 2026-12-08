//! The sprayed execution engine: `spray -> catalyze -> ignite` of a private matrix against a public
//! weight across a fleet of heterogeneous devices partitioned into disjoint worker clusters.
//!
//! A product `X W` is split two ways:
//! * The private rows `X` become masked row droplets ([`Sprayer`]: Cauchy ramp plus RAA dual-LPN mask),
//!   keyed by fresh 32-byte OS CSPRNG master entropy and per-call OS nonces.
//! * The public weight is sliced along its output columns into coded strips ([`ColumnFountain`]), and
//!   devices are partitioned into **disjoint worker clusters** so no single worker ever receives more
//!   than `<= ramp_t` (`1` per cluster whenever fleet size permits!) droplets of a ramp polynomial.
//! * Worker responses are verified individually via **fresh per-query full-width post-commit
//!   Fiat-Shamir `F_{M31}` Freivalds** checks (`BLAKE3`-derived row probes + 4-`gamma` cross-strip
//!   Lagrange consistency across the full strip width, `(4 / M31)^4 < 2^-116` soundness, ZERO
//!   long-lived secret probe bank, `0` honest workers ever framed!) and erasure-interpolated
//!   directly beyond the half-distance Singleton bound.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::column_fountain::{strip_digest, ColumnFountain, SlashCert};
use crate::field::{Mat, Xof};
use crate::grid::{max_droplets_per_observer, FleetProvider, Grid2D, SimFleet, StripDevice};
use crate::raa::WeightHint;
use crate::security::{Params, SecurityTier};
use crate::spray::Sprayer;
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey, SECRET_KEY_LEN};
use zeroize::Zeroize;

fn draw_os_entropy() -> [u8; 32] {
    let mut buf = [0u8; 32];
    getrandom::getrandom(&mut buf).expect("OS CSPRNG unavailable for SprayConfig");
    buf
}

/// Fleet and protocol settings for a sprayed run.
///
/// `SprayConfig::default()` draws fresh 32-byte OS CSPRNG entropy (`getrandom`) and mixes fresh
/// per-call OS nonces on every projection. Deterministic seed injection is strictly isolated behind
/// [`SprayConfig::with_test_seed`] / [`SprayConfig::with_test_seed_u64`].
#[derive(Clone, Debug)]
pub struct SprayConfig {
    pub tier: SecurityTier,
    /// Devices (task points) per projection, partitioned into disjoint worker clusters.
    pub devices: usize,
    /// Fraction of devices that do not answer a given query.
    pub loss: f64,
    /// Fraction of devices that poison every answer they sign.
    pub byzantine: f64,
    /// Mask rows `T` of the Cauchy ramp (any `T` droplets reveal nothing about `x`).
    pub ramp_t: usize,
    /// Target row droplets sent per projection call.
    pub droplets: usize,
    /// Upper bound on the bytes of one coded strip (`4 * K * width`).
    pub max_strip_bytes: usize,
    /// Pure `Cauchy-Ramp x Output-Column` mode: no dual-LPN noise, so the client keeps no `G^T W` and the
    /// per-weight hint shrinks to the probe images. Default `false`.
    ///
    /// Without the noise, any party reading more than `ramp_t` droplets of one call learns that many
    /// minus `ramp_t` dimensions of `X`, and `k + ramp_t` droplets give it `X` exactly. A projection
    /// in this mode is therefore refused unless every observer the fleet declares
    /// ([`FleetProvider::observer_domains`]) reads at most `ramp_t` droplets per call.
    pub weightless_ramp: bool,
    master_entropy: [u8; 32],
    deterministic_test_mode: bool,
}

impl Drop for SprayConfig {
    fn drop(&mut self) {
        self.master_entropy.zeroize();
    }
}

impl Default for SprayConfig {
    fn default() -> Self {
        SprayConfig {
            tier: SecurityTier::Everyday80,
            devices: 96,
            loss: 0.25,
            byzantine: 0.10,
            ramp_t: 2,
            droplets: 4,
            max_strip_bytes: 180_000,
            weightless_ramp: false,
            master_entropy: draw_os_entropy(),
            deterministic_test_mode: false,
        }
    }
}

impl SprayConfig {
    /// Construct a deterministic test-only configuration from an explicit 32-byte seed without
    /// invoking `getrandom`. Compiled ONLY under `#[cfg(test)]` or `feature = "sim-test-seeds"`.
    #[cfg(any(test, feature = "sim-test-seeds"))]
    pub fn with_test_seed(seed: [u8; 32]) -> Self {
        SprayConfig {
            tier: SecurityTier::Everyday80,
            devices: 96,
            loss: 0.25,
            byzantine: 0.10,
            ramp_t: 2,
            droplets: 4,
            max_strip_bytes: 180_000,
            weightless_ramp: false,
            master_entropy: seed,
            deterministic_test_mode: true,
        }
    }

    /// Convenience deterministic test-only constructor expanding a `u64` test tag via `BLAKE3`.
    /// Compiled ONLY under `#[cfg(test)]` or `feature = "sim-test-seeds"`.
    #[cfg(any(test, feature = "sim-test-seeds"))]
    pub fn with_test_seed_u64(seed: u64) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/test-seed-u64/v1");
        h.update(&seed.to_le_bytes());
        Self::with_test_seed(*h.finalize().as_bytes())
    }

    pub fn is_deterministic_test_mode(&self) -> bool {
        self.deterministic_test_mode
    }

    /// Domain-separated `BLAKE3` commitment to this configuration's master entropy (verifies fresh
    /// CSPRNG uniqueness across restarts without exposing secret key material).
    pub fn entropy_commitment(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/entropy-commitment/v1");
        h.update(&self.master_entropy);
        *h.finalize().as_bytes()
    }
}

/// Running totals over all projection calls.
#[derive(Clone, Debug, Default)]
pub struct SprayStats {
    pub calls: usize,
    pub upload_bytes: usize,
    pub return_bytes: usize,
    pub clear_response_bytes: usize,
    /// Distinct wrong answers caught (one `SlashCert` each).
    pub slash_certs: usize,
    /// Honest devices ever blamed; must stay 0.
    pub honest_blamed: usize,
    pub max_strip_bytes: usize,
    /// Droplets that decoded and passed the spark check.
    pub droplets_ok: usize,
    /// Droplets whose assembled response failed the spark check before reaching the peeler.
    pub spark_rejected: usize,
    /// Droplets lost to too few answers or an undecodable answer set.
    pub droplets_failed: usize,
}

/// The devices behind one projection: the in-process simulation, or whatever a [`FleetProvider`] opened.
enum Fleet {
    Sim(SimFleet),
    Remote(Box<dyn StripDevice>),
}

impl StripDevice for Fleet {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<crate::column_fountain::SignedResponse> {
        match self {
            Fleet::Sim(f) => f.answer(task, query_id, query),
            Fleet::Remote(f) => f.answer(task, query_id, query),
        }
    }
    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<crate::column_fountain::SignedResponse> {
        match self {
            Fleet::Sim(f) => f.answer_subset(tasks, query_id, query, quorum),
            Fleet::Remote(f) => f.answer_subset(tasks, query_id, query, quorum),
        }
    }
    fn answer_all(&mut self, n: u32, query_id: u64, query: &Mat, quorum: usize) -> Vec<crate::column_fountain::SignedResponse> {
        match self {
            Fleet::Sim(f) => f.answer_all(n, query_id, query, quorum),
            Fleet::Remote(f) => f.answer_all(n, query_id, query, quorum),
        }
    }
}

struct Projection {
    params: Params,
    hint: WeightHint,
    grid: Grid2D,
    fleet: Fleet,
    droplets_per_call: usize,
}

/// Largest strip count dividing `n_cols` that still leaves `2e` spare answers when `answering`
/// devices reply (for legacy bounded-distance RS sizing), provided the coded strip fits `max_bytes`.
pub fn strip_count(k: usize, n_cols: usize, answering: usize, e: usize, max_bytes: usize) -> Option<usize> {
    let cap = answering.checked_sub(2 * e)?;
    (1..=cap.min(n_cols)).rev().find(|b| n_cols % b == 0 && 4 * k * (n_cols / b) <= max_bytes)
}

/// Largest strip count dividing `n_cols` under post-commitment 2-`gamma` Freivalds blame (needs
/// `b <= honest_answering`, `2x` beyond Singleton's `answering - 2e`), provided the strip fits `max_bytes`.
pub fn strip_count_postcommit(k: usize, n_cols: usize, honest_answering: usize, max_bytes: usize) -> Option<usize> {
    if honest_answering == 0 {
        return None;
    }
    (1..=honest_answering.min(n_cols))
        .rev()
        .find(|b| n_cols % b == 0 && 4 * k * (n_cols / b) <= max_bytes)
}

/// One self-contained, offline-verifiable blame record emitted whenever a worker returns a
/// corrupted signed strip response during [`SprayEngine::product`].
#[derive(Clone, Debug)]
pub struct BlameRecord {
    pub weight_key: u64,
    pub droplet_id: u64,
    pub query: Mat,
    pub strip: Mat,
    pub cert: SlashCert,
}

/// The fleet plus the client-side state for every public weight it has been asked to multiply by.
/// Weights are identified by a caller-chosen `key`; a projection is built on first use.
pub struct SprayEngine {
    cfg: SprayConfig,
    /// Tasks known to poison answers (simulated fleet, or a provider's `known_faulty`).
    byzantine: BTreeSet<u32>,
    /// Wrong answers per output position the decoder is provisioned to correct.
    error_budget: usize,
    provider: Option<Box<dyn FleetProvider>>,
    keys: Vec<Ed448SigningKey>,
    projections: BTreeMap<(u64, usize), Projection>,
    blame_records: Vec<BlameRecord>,
    counter: u64,
    pub stats: SprayStats,
}

impl SprayEngine {
    /// Construct an in-process **simulated** fleet using client-derived worker signing keys.
    ///
    /// For simulation, benchmarks, and tests only: nothing is outsourced over a network and
    /// blame targets local simulated keys. Production deployments MUST use [`SprayEngine::with_provider`].
    pub fn new_simulated(cfg: SprayConfig) -> Self {
        let n = cfg.devices;
        let keys: Vec<Ed448SigningKey> = (0..n)
            .map(|i| {
                let mut h = blake3::Hasher::new();
                h.update(b"dragons-breath/sim-worker-sk/v1");
                h.update(&cfg.master_entropy);
                h.update(&(i as u64).to_le_bytes());
                let mut seed = [0u8; SECRET_KEY_LEN];
                h.finalize_xof().fill(&mut seed);
                Ed448SigningKey::from_seed(seed)
            })
            .collect();
        let mut rng = Xof::new(&[b"dragons-breath/fleet", &cfg.master_entropy]);
        let mut order: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            order.swap(i, rng.below(i as u64 + 1) as usize);
        }
        let n_byz = libm::round(cfg.byzantine * n as f64) as usize;
        let byzantine: BTreeSet<u32> = order[..n_byz].iter().copied().collect();
        let error_budget = byzantine.len();
        SprayEngine {
            cfg,
            byzantine,
            error_budget,
            provider: None,
            keys,
            projections: BTreeMap::new(),
            blame_records: Vec::new(),
            counter: 0,
            stats: SprayStats::default(),
        }
    }

    /// An engine whose strips live on the fleet behind `provider`. `cfg.devices` becomes the provider's
    /// size, `cfg.loss` the fraction of tasks expected to be silent and `cfg.byzantine` the fraction of
    /// wrong answers per position the decoder is provisioned to correct.
    pub fn with_provider(mut cfg: SprayConfig, provider: Box<dyn FleetProvider>) -> Self {
        cfg.devices = provider.size();
        let error_budget = libm::round(cfg.byzantine * cfg.devices as f64) as usize;
        let byzantine = provider.known_faulty();
        SprayEngine {
            cfg,
            byzantine,
            error_budget,
            provider: Some(provider),
            keys: Vec::new(),
            projections: BTreeMap::new(),
            blame_records: Vec::new(),
            counter: 0,
            stats: SprayStats::default(),
        }
    }

    pub fn byzantine_tasks(&self) -> &BTreeSet<u32> {
        &self.byzantine
    }

    /// All blame certificates emitted during this engine's lifetime (each already verified live
    /// against its public strip via [`SlashCert::verify_against_strip`]).
    pub fn blame_records(&self) -> &[BlameRecord] {
        &self.blame_records
    }

    /// Verifying key roster bound to the projection behind `(key, rows)`.
    pub fn worker_keys(&self, key: u64, rows: usize) -> Option<&BTreeMap<u32, Ed448VerifyingKey>> {
        self.projections.get(&(key, rows)).map(|p| &p.grid.workers)
    }

    /// Plan `(k_rows, droplets_per_call, strips_b, disjoint_clusters)` so that:
    /// * `weightless_ramp` with `ramp_t == 0` is rejected outright (would expose cleartext `X`).
    /// * When `ramp_t > 0`, **every cluster (and hence every worker) receives strictly `<= 1` droplet**
    ///   (`num_clusters >= droplets >= k_rows + ramp_t`), guaranteeing any coalition of `<= ramp_t`
    ///   workers sees at most `ramp_t` droplets (`0` dimensions of `X` leaked) and any coalition of
    ///   `< ramp_t` workers sees strictly `< ramp_t` droplets! Returns an explicit error if the fleet
    ///   is too small to uphold this invariant.
    /// * Every cluster has enough expected honest responders to erasure-decode `strips_b` strips
    ///   after `SRPM3 Remark 2` post-commitment 2-`gamma` Freivalds blame.
    fn plan_clusters(
        &self,
        w_rows: usize,
        w_cols: usize,
        x_rows: usize,
    ) -> Result<(usize, usize, usize, Vec<Vec<u32>>), String> {
        let n = self.cfg.devices;
        if n == 0 {
            return Err("fleet has zero devices".into());
        }
        let ramp_t = self.cfg.ramp_t;
        if self.cfg.weightless_ramp && ramp_t == 0 {
            return Err("weightless_ramp requires ramp_t >= 1 (ramp_t == 0 exposes cleartext X)".into());
        }
        if ramp_t == 0 {
            let k_rows = x_rows.min(4).max(1);
            let droplets = self.cfg.droplets.max(k_rows + 1);
            let num_clusters = droplets.min(n).max(1);
            let clusters = Grid2D::partition_disjoint_clusters(n, num_clusters);
            let min_cl = clusters.iter().map(Vec::len).min().unwrap();
            let ans = min_cl.saturating_sub(libm::floor(self.cfg.loss * min_cl as f64) as usize);
            let hon = ans.saturating_sub(libm::ceil(self.cfg.byzantine * min_cl as f64) as usize);
            let b = strip_count_postcommit(w_rows, w_cols, hon, self.cfg.max_strip_bytes)
                .ok_or_else(|| "no strip count fits the cluster".to_string())?;
            return Ok((k_rows, droplets, b, clusters));
        }

        // Strict `max_per_cluster == 1` (`num_clusters >= droplets >= k_rows + ramp_t`):
        // never cram `> 1` droplet onto a cluster, which would let `< ramp_t` workers recover `X`.
        let mut candidates = Vec::new();
        for &k_cap in &[4usize, 2, 1] {
            let k_rows = x_rows.min(k_cap).max(1);
            let need = k_rows + ramp_t;
            for &spare in &[2usize, 1, 0] {
                let droplets = if spare > 0 {
                    self.cfg.droplets.max(need + spare)
                } else {
                    need
                };
                candidates.push((k_rows, droplets));
            }
        }

        for (k_rows, droplets) in candidates {
            if droplets > n {
                continue;
            }
            let num_clusters = droplets;
            let clusters = Grid2D::partition_disjoint_clusters(n, num_clusters);
            let min_cl = clusters.iter().map(Vec::len).min().unwrap();
            let silent_c = libm::floor(self.cfg.loss * min_cl as f64) as usize;
            let byz_c = libm::ceil(self.cfg.byzantine * min_cl as f64) as usize;
            let hon_c = min_cl.saturating_sub(silent_c + byz_c);
            if let Some(b) = strip_count_postcommit(w_rows, w_cols, hon_c, self.cfg.max_strip_bytes) {
                return Ok((k_rows, droplets, b, clusters));
            }
        }
        Err(format!(
            "insufficient devices ({n}) to uphold ramp threshold T={ramp_t} with <= 1 droplet per cluster"
        ))
    }

    fn build(&mut self, key: u64, w: Mat, x_rows: usize) -> Result<Projection, String> {
        let (k_rows, droplets_per_call, b, clusters) = self.plan_clusters(w.r, w.c, x_rows)?;
        if self.cfg.weightless_ramp {
            self.check_weightless_observers(&clusters, droplets_per_call, k_rows)?;
        }
        let params = if self.cfg.weightless_ramp {
            let mut p = Params::new(SecurityTier::TestFast, w.r, k_rows, self.cfg.ramp_t)
                .map_err(|e| format!("{e:?}"))?;
            p.tier = self.cfg.tier;
            p.noise_weight = 0;
            p
        } else {
            Params::new(self.cfg.tier, w.r, k_rows, self.cfg.ramp_t).map_err(|e| format!("{e:?}"))?
        };

        let mut hint_seed = [0u8; 32];
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/hint-seed/v2");
        h.update(&self.cfg.master_entropy);
        h.update(&key.to_le_bytes());
        h.update(&(x_rows as u64).to_le_bytes());
        hint_seed.copy_from_slice(h.finalize().as_bytes());

        let fountain = ColumnFountain::new(w.r, w.c, b).map_err(|e| format!("{e:?}"))?;

        let n = self.cfg.devices;
        let coded_strips: Vec<Mat> = (0..n as u32).map(|t| fountain.strip_for(&w, t)).collect();
        let strip_digests: BTreeMap<u32, [u8; 32]> = coded_strips
            .iter()
            .enumerate()
            .map(|(t, s)| (t as u32, strip_digest(s)))
            .collect();
        let strips = || -> Vec<Mat> { coded_strips.clone() };
        let (fleet, workers) = match self.provider.as_mut() {
            Some(p) => (Fleet::Remote(p.open(key, &strips)?), p.keys()),
            None => {
                let workers: BTreeMap<u32, Ed448VerifyingKey> =
                    self.keys.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect();
                let sim = SimFleet::new(
                    coded_strips,
                    self.keys.iter().map(|k| Ed448SigningKey::from_seed(*k.as_seed())).collect(),
                    self.byzantine.clone(),
                    libm::round(self.cfg.loss * n as f64) as usize,
                    &[b"dragons-breath/silent", &hint_seed],
                );
                (Fleet::Sim(sim), workers)
            }
        };
        let max_per_cl = if self.cfg.ramp_t > 0 { 1 } else { 0 };
        let cl_err = self.error_budget.div_ceil(clusters.len());
        // Default to fresh per-query full-width post-commit Fiat-Shamir Freivalds (ZERO static bank!).
        let grid = Grid2D::new_clustered_fullwidth(
            fountain,
            clusters,
            cl_err,
            max_per_cl,
            w.clone(),
            strip_digests,
            workers,
        )
        .map_err(|e| format!("{e:?}"))?;
        let hint = WeightHint::new(w, &params, &hint_seed);
        hint_seed.zeroize();
        Ok(Projection { params, hint, grid, fleet, droplets_per_call })
    }

    /// Refuse a weightless-ramp projection in which one observer reads more than `ramp_t` droplets of
    /// a call. Runs before any strip is loaded onto the fleet. The in-process simulated fleet has no
    /// shared hop, so each task is observed only by its own worker.
    fn check_weightless_observers(
        &self,
        clusters: &[Vec<u32>],
        droplets: usize,
        k_rows: usize,
    ) -> Result<(), String> {
        let domains = match self.provider.as_ref() {
            Some(p) => p.observer_domains(),
            None => Some(Vec::new()),
        };
        let seen = max_droplets_per_observer(clusters, droplets, domains.as_deref());
        let t = self.cfg.ramp_t;
        if seen > t {
            let what = if seen >= k_rows + t { "recovers X exactly" } else { "learns part of X" };
            return Err(format!(
                "weightless_ramp refused: one observer reads {seen} droplets per call (> ramp_t = {t}; \
                 k + T = {}), so with no LPN noise it {what}",
                k_rows + t
            ));
        }
        Ok(())
    }

    /// Bytes of client-side hint held for the projection behind `key` and `rows`.
    pub fn hint_bytes(&self, key: u64, rows: usize) -> Option<usize> {
        self.projections.get(&(key, rows)).map(|p| p.hint.bytes())
    }

    /// Strip count of the projection behind `key` for `rows`-row inputs.
    pub fn strips(&self, key: u64, rows: usize) -> Option<usize> {
        self.projections.get(&(key, rows)).map(|p| p.grid.fountain.strips)
    }

    /// Disjoint worker clusters built for `(key, rows)`.
    pub fn clusters(&self, key: u64, rows: usize) -> Option<&[Vec<u32>]> {
        self.projections.get(&(key, rows)).map(|p| p.grid.clusters.as_slice())
    }

    /// Device states after the last product on `key`: 0 honest and answered, 1 silent, 2 poisoner that
    /// answered, 3 poisoner that was silent.
    pub fn device_states(&self, key: u64, rows: usize) -> Vec<u8> {
        let Some(Projection { fleet: Fleet::Sim(fleet), .. }) = self.projections.get(&(key, rows)) else {
            return Vec::new();
        };
        let silent = fleet.last_silent();
        (0..self.cfg.devices as u32)
            .map(|t| match (fleet.is_byzantine(t), silent.contains(&t)) {
                (false, false) => 0,
                (false, true) => 1,
                (true, false) => 2,
                (true, true) => 3,
            })
            .collect()
    }

    /// `x W` for the public weight `W` behind `key` (`weight` is only called on first use), computed by
    /// spray, catalyze, ignite. `x` is `rows x K` with entries already lifted into `M31`.
    pub fn product(&mut self, key: u64, weight: impl FnOnce() -> Mat, x: &Mat) -> Result<Mat, String> {
        let slot = (key, x.r);
        if !self.projections.contains_key(&slot) {
            let p = self.build(key, weight(), x.r)?;
            self.stats.max_strip_bytes = self.stats.max_strip_bytes.max(p.grid.fountain.strip_bytes());
            self.projections.insert(slot, p);
        }
        let proj = self.projections.get_mut(&slot).unwrap();
        if x.c != proj.params.inner_dim {
            return Err(format!("input width {} != {}", x.c, proj.params.inner_dim));
        }
        if let Fleet::Sim(sim) = &mut proj.fleet {
            sim.clear_recent_silent();
        }
        self.counter += 1;

        let call_nonce = if self.cfg.deterministic_test_mode {
            [0u8; 32]
        } else {
            draw_os_entropy()
        };
        let post_commit_nonce = if self.cfg.deterministic_test_mode {
            [0xA5u8; 32]
        } else {
            draw_os_entropy()
        };

        let mut entropy = [0u8; 32];
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/stage-entropy/v2");
        h.update(&self.cfg.master_entropy);
        h.update(&call_nonce);
        h.update(&self.counter.to_le_bytes());
        entropy.copy_from_slice(h.finalize().as_bytes());

        let mut post_ent = [0u8; 32];
        let mut hp = blake3::Hasher::new();
        hp.update(b"dragons-breath/postcommit-entropy/v2");
        hp.update(&self.cfg.master_entropy);
        hp.update(&post_commit_nonce);
        hp.update(&self.counter.to_le_bytes());
        post_ent.copy_from_slice(hp.finalize().as_bytes());

        let mut sp = Sprayer::new(&proj.params, &proj.hint, &entropy, x, &self.counter.to_le_bytes());
        entropy.zeroize();
        let ids: Vec<u64> = (0..proj.droplets_per_call as u64).collect();
        let out = proj
            .grid
            .run_with_entropy(&mut sp, &ids, &mut proj.fleet, &post_ent)
            .map_err(|e| format!("spray run failed: {e:?}"))?;
        post_ent.zeroize();

        let s = &out.stats;
        self.stats.calls += 1;
        self.stats.upload_bytes += s.upload_bytes;
        self.stats.return_bytes += s.return_bytes;
        self.stats.clear_response_bytes += s.clear_response_bytes;
        self.stats.droplets_ok += out.droplets.len();
        for (&droplet_id, why) in out.failed.iter().map(|(id, why)| (id, why)) {
            match why {
                crate::grid::DropletFailure::Spark => self.stats.spark_rejected += 1,
                crate::grid::DropletFailure::StallBlamed { bad, certs, blamed_query, .. } => {
                    self.stats.droplets_failed += 1;
                    self.stats.slash_certs += certs.len();
                    self.stats.honest_blamed += bad.iter().filter(|b| !self.byzantine.contains(&b.task)).count();
                    if let Some(w) = proj.grid.blame_weight() {
                        for cert in certs {
                            let strip = proj.grid.fountain.strip_for(w, cert.accused_task);
                            self.blame_records.push(BlameRecord {
                                weight_key: key,
                                droplet_id,
                                query: blamed_query.clone(),
                                strip,
                                cert: cert.clone(),
                            });
                        }
                    }
                }
                crate::grid::DropletFailure::Decode(_) => self.stats.droplets_failed += 1,
            }
        }
        for d in &out.droplets {
            self.stats.slash_certs += d.certs.len();
            self.stats.honest_blamed += d.bad.iter().filter(|b| !self.byzantine.contains(&b.task)).count();
            if let (Some(q), Some(w)) = (&d.blamed_query, proj.grid.blame_weight()) {
                for cert in &d.certs {
                    let strip = proj.grid.fountain.strip_for(w, cert.accused_task);
                    self.blame_records.push(BlameRecord {
                        weight_key: key,
                        droplet_id: d.id,
                        query: q.clone(),
                        strip,
                        cert: cert.clone(),
                    });
                }
            }
        }
        Ok(out.output)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use crate::field::matmul;

    #[test]
    fn default_spray_config_uses_fresh_os_csprng_and_with_test_seed_is_deterministic() {
        let c1 = SprayConfig::default();
        let c2 = SprayConfig::default();
        assert!(!c1.is_deterministic_test_mode());
        assert!(!c2.is_deterministic_test_mode());
        assert_ne!(
            c1.entropy_commitment(),
            c2.entropy_commitment(),
            "fresh SprayConfig::default() calls must draw distinct 32-byte OS CSPRNG entropy"
        );

        let t1 = SprayConfig::with_test_seed([0x42u8; 32]);
        let t2 = SprayConfig::with_test_seed([0x42u8; 32]);
        assert!(t1.is_deterministic_test_mode());
        assert_eq!(t1.entropy_commitment(), t2.entropy_commitment());
    }

    #[test]
    fn spray_engine_disjoint_routing_preserves_full_shannon_entropy_per_worker() {
        let mut xof = Xof::new(&[b"engine-disjoint-privacy"]);
        let w = Mat::rand(32, 64, &mut xof);
        let x1 = Mat::rand(4, 32, &mut xof);
        let x2 = Mat::rand(4, 32, &mut xof);

        let cfg = SprayConfig {
            tier: SecurityTier::TestFast,
            weightless_ramp: true,
            ramp_t: 2,
            ..SprayConfig::default()
        };
        let mut eng = SprayEngine::new_simulated(cfg);
        let got1 = eng.product(7, || w.clone(), &x1).unwrap();
        let got2 = eng.product(7, || w.clone(), &x2).unwrap();
        assert_eq!(got1, matmul(&x1, &w));
        assert_eq!(got2, matmul(&x2, &w));
        assert_eq!(eng.stats.honest_blamed, 0);

        let proj = eng.projections.get(&(7, 4)).unwrap();
        assert!(
            proj.grid.uses_fresh_fullwidth_freivalds(),
            "SprayEngine must default to fresh full-width post-commit Freivalds with zero static probe bank"
        );
        if !eng.blame_records().is_empty() {
            let wks = eng.worker_keys(7, 4).unwrap();
            for rec in eng.blame_records() {
                rec.cert
                    .verify_against_strip(rec.droplet_id, &rec.query, &rec.strip, wks)
                    .expect("every emitted SlashCert must verify against its public strip");
            }
        }
        let ids: Vec<u64> = (0..proj.droplets_per_call as u64).collect();
        let views = proj.grid.worker_droplet_views(&ids);
        let sp = Sprayer::new(&proj.params, &proj.hint, &[9u8; 32], &x1, b"audit");

        // Every single worker receives at most `1` droplet (`<= ramp_t`) and learns `0` dimensions of `X`!
        for (&worker, worker_ids) in &views {
            assert!(
                worker_ids.len() <= proj.params.t,
                "worker {worker} received {} > T={} droplets",
                worker_ids.len(),
                proj.params.t
            );
            assert_eq!(
                sp.collusion_leak_dims(worker_ids),
                0,
                "worker {worker} view {worker_ids:?} leaked dimensions of X!"
            );
        }

        // Even any pair of colluding workers across any two clusters (`<= T = 2` droplets) leaks `0` dimensions!
        let n_cl = proj.grid.clusters.len();
        if ids.len() <= n_cl {
            for a in 0..n_cl {
                for b in a + 1..n_cl {
                    let w_a = proj.grid.clusters[a][0];
                    let w_b = proj.grid.clusters[b][0];
                    let mut joint_view = views[&w_a].clone();
                    joint_view.extend_from_slice(&views[&w_b]);
                    assert_eq!(
                        sp.collusion_leak_dims(&joint_view),
                        0,
                        "2-cluster coalition ({a}, {b}) leaked X!"
                    );
                }
            }
        }
    }

    #[test]
    fn spray_engine_rejects_weightless_ramp_t0_and_undersized_fleets() {
        let mut xof = Xof::new(&[b"engine-ramp-guards"]);
        let w = Mat::rand(16, 32, &mut xof);
        let x = Mat::rand(2, 16, &mut xof);

        // 1. `weightless_ramp == true` with `ramp_t == 0` MUST be rejected (would expose cleartext X).
        let bad_weightless = SprayConfig {
            tier: SecurityTier::TestFast,
            weightless_ramp: true,
            ramp_t: 0,
            ..SprayConfig::default()
        };
        let mut eng0 = SprayEngine::new_simulated(bad_weightless);
        let err0 = eng0.product(1, || w.clone(), &x).unwrap_err();
        assert!(err0.contains("ramp_t >= 1"), "unexpected error: {err0}");

        // 2. Undersized fleet (`devices = 2` for `ramp_t = 2`, needing >= 3 disjoint clusters for `<= 1` droplet/cluster)
        // MUST return an explicit error instead of cramming > 1 droplet per cluster!
        let small_fleet = SprayConfig {
            tier: SecurityTier::TestFast,
            devices: 2,
            loss: 0.0,
            byzantine: 0.0,
            ramp_t: 2,
            droplets: 3,
            ..SprayConfig::default()
        };
        let mut eng_small = SprayEngine::new_simulated(small_fleet);
        let err_small = eng_small.product(2, || w.clone(), &x).unwrap_err();
        assert!(err_small.contains("insufficient devices"), "unexpected error: {err_small}");

        // 3. Undersized Byzantine fleet (`devices = 3`, `byzantine = 0.4`, `ramp_t = 2`): cannot form 3 clusters each with >= 1 honest worker.
        let byz_small = SprayConfig {
            tier: SecurityTier::TestFast,
            devices: 3,
            loss: 0.0,
            byzantine: 0.4,
            ramp_t: 2,
            droplets: 3,
            ..SprayConfig::default()
        };
        let mut eng_byz = SprayEngine::new_simulated(byz_small);
        assert!(eng_byz.product(3, || w.clone(), &x).is_err());
    }

    /// Fleet whose transport topology is declared through `observer_domains`; counts `open` calls so
    /// a refused projection can be shown to load no strip.
    struct TopologyFleet {
        keys: Vec<Ed448SigningKey>,
        domains: Option<Vec<Vec<u32>>>,
        opens: alloc::rc::Rc<core::cell::Cell<usize>>,
    }

    impl FleetProvider for TopologyFleet {
        fn size(&self) -> usize {
            self.keys.len()
        }
        fn keys(&self) -> BTreeMap<u32, Ed448VerifyingKey> {
            self.keys.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect()
        }
        fn open(&mut self, _key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
            self.opens.set(self.opens.get() + 1);
            let keys = self.keys.iter().map(|k| Ed448SigningKey::from_seed(*k.as_seed())).collect();
            Ok(Box::new(SimFleet::new(strips(), keys, BTreeSet::new(), 0, &[b"topology-fleet"])))
        }
        fn observer_domains(&self) -> Option<Vec<Vec<u32>>> {
            self.domains.clone()
        }
    }

    fn topology_engine(
        weightless: bool,
        domains: Option<Vec<Vec<u32>>>,
    ) -> (SprayEngine, alloc::rc::Rc<core::cell::Cell<usize>>) {
        let keys: Vec<Ed448SigningKey> = (0..24u8)
            .map(|i| {
                let mut seed = [0x5Du8; SECRET_KEY_LEN];
                seed[0] = i;
                Ed448SigningKey::from_seed(seed)
            })
            .collect();
        let opens = alloc::rc::Rc::new(core::cell::Cell::new(0));
        let cfg = SprayConfig {
            tier: SecurityTier::TestFast,
            loss: 0.0,
            byzantine: 0.0,
            ramp_t: 2,
            droplets: 4,
            weightless_ramp: weightless,
            ..SprayConfig::with_test_seed_u64(0xF71)
        };
        let fleet = TopologyFleet { keys, domains, opens: opens.clone() };
        (SprayEngine::with_provider(cfg, Box::new(fleet)), opens)
    }

    /// FT-1 / WP-5: with no LPN noise behind the ramp, a single router reading every droplet would
    /// hold `k + T` of them and recover `X`. The engine must refuse that topology before loading any
    /// strip, refuse partial over-threshold views, and accept views of at most `T` droplets.
    #[test]
    fn weightless_ramp_refuses_any_observer_reading_more_than_t_droplets() {
        let mut xof = Xof::new(&[b"engine-weightless-observers"]);
        let w = Mat::rand(16, 32, &mut xof);
        let x = Mat::rand(4, 16, &mut xof);
        let want = matmul(&x, &w);

        // Undeclared topology: one party is assumed to read all `droplets >= k + T = 6` droplets.
        let (mut eng, opens) = topology_engine(true, None);
        let err = eng.product(1, || w.clone(), &x).unwrap_err();
        assert!(err.contains("weightless_ramp refused") && err.contains("recovers X exactly"), "{err}");
        assert_eq!(opens.get(), 0, "no strip may be loaded behind a refused topology");

        // A shared hop over tasks 0, 1, 2 (three distinct clusters): 3 > T droplets, a partial leak.
        let (mut eng, opens) = topology_engine(true, Some(alloc::vec![alloc::vec![0, 1, 2]]));
        let err = eng.product(1, || w.clone(), &x).unwrap_err();
        assert!(err.contains("weightless_ramp refused") && err.contains("learns part of X"), "{err}");
        assert_eq!(opens.get(), 0);

        // A shared hop over two clusters reads exactly T droplets: zero dimensions leak, accepted.
        let (mut eng, opens) = topology_engine(true, Some(alloc::vec![alloc::vec![0, 1]]));
        assert_eq!(eng.product(1, || w.clone(), &x).unwrap(), want);
        assert_eq!(opens.get(), 1);

        // Direct per-worker links: every observer reads one droplet.
        let (mut eng, _) = topology_engine(true, Some(Vec::new()));
        assert_eq!(eng.product(1, || w.clone(), &x).unwrap(), want);

        // With LPN noise the same undeclared topology is not refused by this rule; its privacy past
        // `T` is the dual-LPN assumption exercised in `positive_cryptanalysis`.
        let (mut eng, _) = topology_engine(false, None);
        assert_eq!(eng.product(1, || w.clone(), &x).unwrap(), want);
    }

    #[test]
    fn max_droplets_per_observer_counts_cluster_hits() {
        let clusters = Grid2D::partition_disjoint_clusters(12, 4);
        assert_eq!(max_droplets_per_observer(&clusters, 4, None), 4);
        assert_eq!(max_droplets_per_observer(&clusters, 4, Some(&[])), 1);
        // Tasks 0 and 4 share cluster 0: one droplet. Tasks 0, 1, 2 span three clusters.
        assert_eq!(max_droplets_per_observer(&clusters, 4, Some(&[alloc::vec![0, 4]])), 1);
        assert_eq!(max_droplets_per_observer(&clusters, 4, Some(&[alloc::vec![0, 1, 2]])), 3);
        // Eight droplets over four clusters: each worker alone already reads two.
        assert_eq!(max_droplets_per_observer(&clusters, 8, Some(&[])), 2);
    }
}
