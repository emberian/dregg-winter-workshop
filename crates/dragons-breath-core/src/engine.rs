//! The sprayed execution engine: `spray -> catalyze -> ignite` of a private matrix against a public
//! weight across a simulated fleet of heterogeneous devices.
//!
//! A product `X W` is split two ways. The private rows `X` become masked row droplets
//! ([`Sprayer`]: Cauchy ramp plus RAA dual-LPN mask). The public weight is sliced along its output
//! columns into coded strips, one per device ([`ColumnFountain`]). A device holds one strip and answers
//! `query * strip`; the client decodes each droplet with Reed-Solomon error correction, runs the
//! secret-free spark check, and peels the droplets back to `X W`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::column_fountain::ColumnFountain;
use crate::field::{Mat, Xof};
use crate::grid::{FleetProvider, Grid2D, SimFleet, StripDevice};
use crate::raa::WeightHint;
use crate::security::{Params, SecurityTier};
use crate::spray::Sprayer;
use ed25519_dalek::{SigningKey, VerifyingKey};

/// Fleet and protocol settings for a sprayed run.
#[derive(Clone, Debug)]
pub struct SprayConfig {
    pub tier: SecurityTier,
    /// Devices (task points) per projection.
    pub devices: usize,
    /// Fraction of devices that do not answer a given query.
    pub loss: f64,
    /// Fraction of devices that poison every answer they sign.
    pub byzantine: f64,
    /// Mask rows `T` of the Cauchy ramp (any `T` droplets reveal nothing about `x`).
    pub ramp_t: usize,
    /// Row droplets sent per projection call.
    pub droplets: usize,
    /// Upper bound on the bytes of one coded strip (`4 * K * width`).
    pub max_strip_bytes: usize,
    pub seed: u64,
    /// Pure `Cauchy-Ramp x Output-Column` mode: no dual-LPN noise, so the client keeps no `G^T W` and the
    /// per-weight hint shrinks to the `K x probes` probe image. Default `false`.
    pub weightless_ramp: bool,
}

impl Default for SprayConfig {
    fn default() -> Self {
        SprayConfig {
            tier: SecurityTier::Everyday80,
            devices: 48,
            loss: 0.25,
            byzantine: 0.10,
            ramp_t: 2,
            droplets: 4,
            max_strip_bytes: 180_000,
            seed: 1,
            weightless_ramp: false,
        }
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
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<crate::column_fountain::SignedResponse> {
        match self {
            Fleet::Sim(f) => f.answer(task, context, query),
            Fleet::Remote(f) => f.answer(task, context, query),
        }
    }
    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<crate::column_fountain::SignedResponse> {
        match self {
            Fleet::Sim(f) => f.answer_all(n, context, query, quorum),
            Fleet::Remote(f) => f.answer_all(n, context, query, quorum),
        }
    }
}

struct Projection {
    params: Params,
    hint: WeightHint,
    grid: Grid2D,
    fleet: Fleet,
}

/// Largest strip count dividing `n_cols` that still leaves `2e` spare answers when `answering`
/// devices reply (fewer, wider strips would only inflate the return wire), provided the coded strip
/// fits `max_bytes`.
pub fn strip_count(k: usize, n_cols: usize, answering: usize, e: usize, max_bytes: usize) -> Option<usize> {
    let cap = answering.checked_sub(2 * e)?;
    (1..=cap.min(n_cols)).rev().find(|b| n_cols % b == 0 && 4 * k * (n_cols / b) <= max_bytes)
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
    keys: Vec<SigningKey>,
    projections: BTreeMap<(u64, usize), Projection>,
    counter: u64,
    pub stats: SprayStats,
}

impl SprayEngine {
    pub fn new(cfg: SprayConfig) -> Self {
        let n = cfg.devices;
        let keys: Vec<SigningKey> = (0..n)
            .map(|i| {
                let mut seed = [0x5au8; 32];
                seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                seed[8..16].copy_from_slice(&cfg.seed.to_le_bytes());
                SigningKey::from_bytes(&seed)
            })
            .collect();
        let mut rng = Xof::new(&[b"dragons-breath/fleet", &cfg.seed.to_le_bytes()]);
        let mut order: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            order.swap(i, rng.below(i as u64 + 1) as usize);
        }
        let n_byz = libm::round(cfg.byzantine * n as f64) as usize;
        let byzantine: BTreeSet<u32> = order[..n_byz].iter().copied().collect();
        let error_budget = byzantine.len();
        SprayEngine { cfg, byzantine, error_budget, provider: None, keys, projections: BTreeMap::new(), counter: 0, stats: SprayStats::default() }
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
            counter: 0,
            stats: SprayStats::default(),
        }
    }

    pub fn byzantine_tasks(&self) -> &BTreeSet<u32> {
        &self.byzantine
    }

    fn build(&mut self, key: u64, w: Mat, k_rows: usize) -> Result<Projection, String> {
        let params = if self.cfg.weightless_ramp {
            // No noise, so there is no ISD search to satisfy and any inner dimension is feasible.
            let mut p = Params::new(SecurityTier::TestFast, w.r, k_rows, self.cfg.ramp_t).map_err(|e| format!("{e:?}"))?;
            p.tier = self.cfg.tier;
            p.noise_weight = 0;
            p
        } else {
            Params::new(self.cfg.tier, w.r, k_rows, self.cfg.ramp_t).map_err(|e| format!("{e:?}"))?
        };
        let mut seed = [0u8; 32];
        seed[..8].copy_from_slice(&key.to_le_bytes());
        seed[8..16].copy_from_slice(&self.cfg.seed.to_le_bytes());
        let answering = self.cfg.devices - libm::round(self.cfg.loss * self.cfg.devices as f64) as usize;
        let b = strip_count(w.r, w.c, answering, self.error_budget, self.cfg.max_strip_bytes)
            .ok_or_else(|| "no strip count fits the fleet".to_string())?;
        let fountain = ColumnFountain::new(w.r, w.c, b).map_err(|e| format!("{e:?}"))?;
        let n = self.cfg.devices;
        let strips = || -> Vec<Mat> { (0..n as u32).map(|t| fountain.strip_for(&w, t)).collect() };
        let (fleet, workers) = match self.provider.as_mut() {
            Some(p) => (Fleet::Remote(p.open(key, &strips)?), p.keys()),
            None => {
                let workers: BTreeMap<u32, VerifyingKey> =
                    self.keys.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect();
                let sim = SimFleet::new(
                    strips(),
                    self.keys.clone(),
                    self.byzantine.clone(),
                    libm::round(self.cfg.loss * n as f64) as usize,
                    &[b"dragons-breath/silent", &seed],
                );
                (Fleet::Sim(sim), workers)
            }
        };
        let grid = Grid2D::new(fountain, n, self.error_budget, workers).map_err(|e| format!("{e:?}"))?;
        let hint = WeightHint::new(w, &params, &seed);
        Ok(Projection { params, hint, grid, fleet })
    }

    /// Bytes of client-side hint held for the projection behind `key` and `rows`.
    pub fn hint_bytes(&self, key: u64, rows: usize) -> Option<usize> {
        self.projections.get(&(key, rows)).map(|p| p.hint.bytes())
    }

    /// Strip count of the projection behind `key` for `rows`-row inputs.
    pub fn strips(&self, key: u64, rows: usize) -> Option<usize> {
        self.projections.get(&(key, rows)).map(|p| p.grid.fountain.strips)
    }

    /// Device states after the last product on `key`: 0 honest and answered, 1 silent, 2 poisoner that
    /// answered, 3 poisoner that was silent.
    pub fn device_states(&self, key: u64, rows: usize) -> Vec<u8> {
        let Some(Projection { fleet: Fleet::Sim(fleet), .. }) = self.projections.get(&(key, rows)) else { return Vec::new() };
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
    /// spray, catalyze, ignite. `x` is `k_rows x K` with entries already lifted into `M31`.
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
        self.counter += 1;
        let mut entropy = [0u8; 32];
        Xof::new(&[b"dragons-breath/entropy", &self.cfg.seed.to_le_bytes(), &self.counter.to_le_bytes()]).bytes(&mut entropy);
        let mut sp = Sprayer::new(&proj.params, &proj.hint, &entropy, x, &self.counter.to_le_bytes());
        let ids: Vec<u64> = (0..self.cfg.droplets.max(x.r + self.cfg.ramp_t + 2) as u64).collect();
        let out = proj.grid.run(&mut sp, &ids, &mut proj.fleet).map_err(|e| format!("spray run failed: {e:?}"))?;
        let s = &out.stats;
        self.stats.calls += 1;
        self.stats.upload_bytes += s.upload_bytes;
        self.stats.return_bytes += s.return_bytes;
        self.stats.clear_response_bytes += s.clear_response_bytes;
        self.stats.droplets_ok += out.droplets.len();
        for (_, why) in &out.failed {
            match why {
                crate::grid::DropletFailure::Spark => self.stats.spark_rejected += 1,
                _ => self.stats.droplets_failed += 1,
            }
        }
        for d in &out.droplets {
            self.stats.slash_certs += d.certs.len();
            self.stats.honest_blamed += d.bad.iter().filter(|b| !self.byzantine.contains(&b.task)).count();
        }
        Ok(out.output)
    }
}

