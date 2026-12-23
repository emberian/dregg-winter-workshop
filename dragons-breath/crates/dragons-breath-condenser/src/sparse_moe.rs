//! Confidential sparse mixture-of-experts over a cohort of `B` tokens.
//!
//! The Condenser routes each token to its top-`k` of `E` experts (the router is tiny and runs here, on the
//! clear activation). Each expert is a public weight held by the fleet, so the workers could learn how many
//! tokens chose each expert from the size of the droplet batch it is sent. To remove that side channel every
//! expert receives exactly `M_max = max_e |S_e|` rows (the layer maximum), the shortfall filled with dummy
//! rows. The workers then see `E` identically shaped sprayed products, and the Condenser keeps only the rows
//! that belong to real (token, expert) pairs.
//!
//! Work is `E * M_max` rows instead of the dense `E * B`; the ideal is `B * k`.
//!
//! The combine step is integer-exact: token `b`'s output is `sum_r (k - r) * (x_b W_{e_r})` over its experts
//! ranked `r = 0..k` by router score (ties to the lower expert index).

use std::fmt;

use dragons_breath_core::engine::{SprayConfig, SprayEngine};
use dragons_breath_core::grid::FleetProvider;
use dragons_breath_core::field::{centered, lift, Mat, Xof};

#[derive(Debug)]
pub enum MoeError {
    Shape(String),
    /// Some output could reach `2^30` in magnitude, which the field cannot represent unwrapped.
    Range(i128),
    Spray(String),
}

impl fmt::Display for MoeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MoeError::Shape(s) => write!(f, "shape: {s}"),
            MoeError::Range(b) => write!(f, "integer bound {b} is not below 2^30"),
            MoeError::Spray(s) => write!(f, "spray: {s}"),
        }
    }
}

impl std::error::Error for MoeError {}

/// One sparse-MoE layer with integer weights.
#[derive(Clone, Debug)]
pub struct MoeLayer {
    /// Input width.
    pub d: usize,
    /// Output width of every expert.
    pub out: usize,
    /// Experts chosen per token.
    pub k: usize,
    /// `E` router rows of length `d`.
    pub router: Vec<Vec<i32>>,
    /// `E` experts, each `d x out` row-major.
    pub experts: Vec<Vec<i32>>,
}

/// What a cohort cost and what the workers could see.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MoeStats {
    pub tokens: usize,
    /// Real (token, expert) pairs, `B * k`.
    pub real_rows: usize,
    /// Rows per expert before padding.
    pub real_per_expert: Vec<usize>,
    /// Rows every expert received.
    pub m_max: usize,
    /// Rows the fleet computed, `E * M_max`.
    pub padded_rows: usize,
    /// Rows a dense layer would compute, `E * B`.
    pub dense_rows: usize,
    /// Query bytes uploaded for each expert's product. Equal for every expert, except for whole droplets that
    /// replace lost ones: those follow the fleet's failures, never the routing.
    pub upload_bytes_per_expert: Vec<usize>,
}

impl MoeStats {
    /// `E * M_max / (B * k)`: how much the padding costs over the ideal sparse work.
    pub fn overhead(&self) -> f64 {
        self.padded_rows as f64 / self.real_rows as f64
    }
}

impl MoeLayer {
    pub fn experts(&self) -> usize {
        self.experts.len()
    }

    fn check(&self, xs: &[Vec<i32>]) -> Result<(), MoeError> {
        let e = self.experts.len();
        if e == 0 || self.k == 0 || self.k > e {
            return Err(MoeError::Shape("need 1 <= k <= E".into()));
        }
        if self.router.len() != e || self.router.iter().any(|r| r.len() != self.d) {
            return Err(MoeError::Shape("router must be E x d".into()));
        }
        if self.experts.iter().any(|w| w.len() != self.d * self.out) {
            return Err(MoeError::Shape("experts must be d x out".into()));
        }
        if xs.is_empty() || xs.iter().any(|x| x.len() != self.d) {
            return Err(MoeError::Shape("tokens must be a non-empty batch of length d".into()));
        }
        let xmax = xs.iter().flatten().map(|&v| (v as i128).abs()).max().unwrap_or(0);
        for w in &self.experts {
            for j in 0..self.out {
                let bound: i128 = (0..self.d).map(|i| (w[i * self.out + j] as i128).abs() * xmax).sum();
                if bound >= 1 << 30 {
                    return Err(MoeError::Range(bound));
                }
            }
        }
        Ok(())
    }

    /// Top-`k` experts of every token as `(expert, gate)`, best first.
    pub fn route(&self, xs: &[Vec<i32>]) -> Vec<Vec<(usize, i64)>> {
        xs.iter()
            .map(|x| {
                let mut scored: Vec<(i64, usize)> = self
                    .router
                    .iter()
                    .enumerate()
                    .map(|(e, r)| (r.iter().zip(x).map(|(&a, &b)| a as i64 * b as i64).sum(), e))
                    .collect();
                scored.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
                scored.iter().take(self.k).enumerate().map(|(rank, &(_, e))| (e, (self.k - rank) as i64)).collect()
            })
            .collect()
    }

    fn expert_clear(&self, e: usize, x: &[i32]) -> Vec<i64> {
        let w = &self.experts[e];
        (0..self.out).map(|j| (0..self.d).map(|i| w[i * self.out + j] as i64 * x[i] as i64).sum()).collect()
    }

    /// Reference: the same layer with nothing outsourced.
    pub fn forward_clear(&self, xs: &[Vec<i32>]) -> Result<Vec<Vec<i64>>, MoeError> {
        self.check(xs)?;
        Ok(self
            .route(xs)
            .iter()
            .zip(xs)
            .map(|(picks, x)| {
                let mut y = vec![0i64; self.out];
                for &(e, g) in picks {
                    for (o, v) in y.iter_mut().zip(self.expert_clear(e, x)) {
                        *o += g * v;
                    }
                }
                y
            })
            .collect())
    }
}

/// Runs [`MoeLayer`]s through the sprayed fleet with layer-maximum padding.
pub struct MoeSprayer {
    pub engine: SprayEngine,
    pub last: MoeStats,
    layer_id: u64,
}

impl MoeSprayer {
    /// Run expert projections on an external [`FleetProvider`].
    pub fn with_provider(cfg: SprayConfig, provider: Box<dyn FleetProvider>) -> Self {
        MoeSprayer { engine: SprayEngine::with_provider(cfg, provider), last: MoeStats::default(), layer_id: 0 }
    }

    /// Run expert projections on an in-process simulated fleet (tests/benchmarks only).
    pub fn new_simulated(cfg: SprayConfig) -> Self {
        MoeSprayer { engine: SprayEngine::new_simulated(cfg), last: MoeStats::default(), layer_id: 0 }
    }

    /// Forward a cohort. Output is bit-identical to [`MoeLayer::forward_clear`].
    pub fn forward(&mut self, layer: &MoeLayer, xs: &[Vec<i32>]) -> Result<Vec<Vec<i64>>, MoeError> {
        layer.check(xs)?;
        let (b, e_n) = (xs.len(), layer.experts());
        let picks = layer.route(xs);
        // S_e: the (token, gate) pairs of expert e, in token order.
        let mut members: Vec<Vec<(usize, i64)>> = vec![Vec::new(); e_n];
        for (t, p) in picks.iter().enumerate() {
            for &(e, g) in p {
                members[e].push((t, g));
            }
        }
        let m_max = members.iter().map(Vec::len).max().unwrap_or(1).max(1);
        self.layer_id += 1;
        let amax = xs.iter().flatten().map(|v| v.abs()).max().unwrap_or(0).max(1) as u64;
        let mut y = vec![vec![0i64; layer.out]; b];
        let mut uploads = Vec::with_capacity(e_n);
        for (e, mem) in members.iter().enumerate() {
            let mut x = Mat::zeros(m_max, layer.d);
            for (r, &(t, _)) in mem.iter().enumerate() {
                for (o, &v) in x.row_mut(r).iter_mut().zip(&xs[t]) {
                    *o = lift(v as i64);
                }
            }
            // Dummy rows: pseudo-random activations of the same magnitude as real ones.
            let mut dummy = Xof::new(&[b"dragons-breath/moe-dummy", &self.layer_id.to_le_bytes(), &(e as u64).to_le_bytes()]);
            for r in mem.len()..m_max {
                for o in x.row_mut(r) {
                    *o = lift(dummy.below(2 * amax + 1) as i64 - amax as i64);
                }
            }
            let key = (self.layer_id << 16) | e as u64;
            let weight = || {
                let mut w = Mat::zeros(layer.d, layer.out);
                for (o, &v) in w.d.iter_mut().zip(&layer.experts[e]) {
                    *o = lift(v as i64);
                }
                w
            };
            let before = self.engine.stats.upload_bytes;
            let prod = self.engine.product(key, weight, &x).map_err(MoeError::Spray)?;
            uploads.push(self.engine.stats.upload_bytes - before);
            for (r, &(t, g)) in mem.iter().enumerate() {
                for (o, &v) in y[t].iter_mut().zip(prod.row(r)) {
                    *o += g * centered(v);
                }
            }
        }
        self.last = MoeStats {
            tokens: b,
            real_rows: b * layer.k,
            real_per_expert: members.iter().map(Vec::len).collect(),
            m_max,
            padded_rows: e_n * m_max,
            dense_rows: e_n * b,
            upload_bytes_per_expert: uploads,
        };
        Ok(y)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dragons_breath_core::security::SecurityTier;

    fn layer(e: usize, k: usize, d: usize, out: usize, seed: &[u8]) -> MoeLayer {
        let mut x = Xof::new(&[b"moe-test", seed]);
        let mut r = |n: usize, m: u64| -> Vec<i32> { (0..n).map(|_| x.below(2 * m + 1) as i32 - m as i32).collect() };
        MoeLayer {
            d,
            out,
            k,
            router: (0..e).map(|_| r(d, 20)).collect(),
            experts: (0..e).map(|_| r(d * out, 31)).collect(),
        }
    }

    fn tokens(b: usize, d: usize, seed: &[u8]) -> Vec<Vec<i32>> {
        let mut x = Xof::new(&[b"moe-tokens", seed]);
        (0..b).map(|_| (0..d).map(|_| x.below(255) as i32 - 127).collect()).collect()
    }

    fn cfg() -> SprayConfig {
        let mut c = SprayConfig::default();
        c.tier = SecurityTier::TestFast;
        c.loss = 0.25;
        c.byzantine = 0.10;
        c
    }

    #[test]
    fn balanced_spray_is_bit_exact_under_stragglers_and_poisoners() {
        let (e, k, d, out, b) = (6, 2, 16, 12, 24);
        let l = layer(e, k, d, out, b"a");
        let xs = tokens(b, d, b"a");
        let want = l.forward_clear(&xs).unwrap();
        let mut sp = MoeSprayer::new_simulated(cfg());
        let got = sp.forward(&l, &xs).unwrap();
        assert_eq!(got, want);
        let s = &sp.last;
        assert_eq!(s.real_per_expert.iter().sum::<usize>(), b * k);
        assert!(s.real_per_expert.iter().any(|&c| c != s.real_per_expert[0]), "routing should be uneven: {:?}", s.real_per_expert);
        assert_eq!(s.m_max, *s.real_per_expert.iter().max().unwrap());
        assert_eq!(sp.engine.stats.calls, e);
        assert!(s.padded_rows >= s.real_rows && s.padded_rows < s.dense_rows);
        assert!(sp.engine.stats.slash_certs > 0);
        assert_eq!(sp.engine.stats.honest_blamed, 0);
        std::println!("moe: E={e} k={k} B={b} M_max={} padded {} real {} dense {} overhead {:.2}x", s.m_max, s.padded_rows, s.real_rows, s.dense_rows, s.overhead());
    }

    /// With nothing lost, what goes to the fleet is the same for every expert however uneven the routing is.
    #[test]
    fn upload_size_does_not_depend_on_the_routing() {
        let l = layer(6, 2, 16, 12, b"a");
        let xs = tokens(24, 16, b"a");
        let mut clean = cfg();
        (clean.loss, clean.byzantine) = (0.0, 0.0);
        let mut sp = MoeSprayer::new_simulated(clean);
        assert_eq!(sp.forward(&l, &xs).unwrap(), l.forward_clear(&xs).unwrap());
        let (rows, sent) = (&sp.last.real_per_expert, &sp.last.upload_bytes_per_expert);
        assert!(rows.iter().any(|&r| r != rows[0]), "routing should be uneven: {rows:?}");
        assert!(sent.iter().all(|&u| u == sent[0]), "{sent:?}");
    }

    #[test]
    fn oversized_activations_are_refused() {
        let l = layer(3, 1, 8, 4, b"c");
        let xs = vec![vec![i32::MAX / 2; 8]];
        assert!(matches!(l.forward_clear(&xs), Err(MoeError::Range(_))));
    }
}
