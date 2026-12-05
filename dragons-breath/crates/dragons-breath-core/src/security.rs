//! Security tiers and the information-set-decoding (ISD) cost model behind them.
//!
//! The Dual-LPN mask of a droplet row is `G e` with `G` the `k x N` Repeat-Accumulate-Accumulate generator
//! (`N = rep * k`) and `e` an `N`-vector of exactly `w` nonzero entries. Recovering `e` from `G e` is
//! syndrome decoding for a parity-check matrix with `k` rows and length `N`; that is the problem the tier
//! presets are sized against, on the full dimensions of the weight being served.
//!
//! The estimator here is Prange's algorithm: an iteration picks `k` columns, solves for the syndrome on them,
//! and succeeds when the support of `e` lies inside the chosen columns, with probability `C(k,w)/C(N,w)`.
//! Larger ISD variants (Lee-Brickell and later) pay a factor `(p - 1)` per enumerated position over a
//! `p = 2^31 - 1` field, which is larger than anything they save, so Prange is the reference attack. Costs:
//!
//! * classical: `iterations * k * N` field operations, divided by the number of instances `M` an attacker
//!   may attack at once (decoding one of many, a factor of at most `M`);
//! * quantum: Grover over the iterations, `sqrt(iterations / M)`, each costing `k * N` operations (gate-level
//!   overheads are not modelled, which favours the attacker).
//!
//! An estimate of attack cost is not a proof of hardness. The presets pick the smallest noise weight that
//! meets the stated bits under this model; [`crate::positive_cryptanalysis`] adds the checks that do not
//! reduce to ISD.

use alloc::string::String;

/// `log2` of the field modulus.
pub fn log2_p() -> f64 {
    libm::log2(crate::field::P as f64)
}

/// `log2 C(n, k)`.
pub fn log2_choose(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    let k = k.min(n - k);
    let mut s = 0.0;
    for i in 0..k {
        s += libm::log2((n - i) as f64) - libm::log2((i + 1) as f64);
    }
    s
}

/// Cost of Prange's algorithm against a weight-`w` syndrome-decoding instance with `r` parity checks and
/// code length `n`, in bits.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct IsdCost {
    /// `log2(C(n,w) / C(r,w))`, the expected number of Prange iterations.
    pub log2_iterations: f64,
    /// `log2` field operations of one iteration (`r * n`).
    pub log2_iteration_ops: f64,
    pub classical_bits: f64,
    pub pq_bits: f64,
}

/// Prange cost of the instance `(n, r, w)` when `instances_log2` bits' worth of independent instances with
/// the same matrix are available to the attacker. Requires `w <= r <= n`.
pub fn isd_cost(n: usize, r: usize, w: usize, instances_log2: f64) -> IsdCost {
    assert!(w <= r && r <= n, "isd_cost needs w <= r <= n");
    let mut its = 0.0;
    for i in 0..w {
        its += libm::log2((n - i) as f64) - libm::log2((r - i) as f64);
    }
    let it_ops = libm::log2(r as f64) + libm::log2(n as f64);
    let eff = (its - instances_log2).max(0.0);
    IsdCost { log2_iterations: its, log2_iteration_ops: it_ops, classical_bits: eff + it_ops, pq_bits: 0.5 * eff + it_ops }
}

/// Bit targets a tier must meet.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Targets {
    pub pq_bits: f64,
    pub classical_bits: f64,
}

/// Smallest noise weight whose Prange cost meets both targets on the dimensions `(n, r)`, and which keeps
/// the instance in the regime the model describes (`w <= (n - r) / 2`, so the solution is unique).
/// `None` when no such weight exists.
pub fn noise_weight_for(targets: &Targets, n: usize, r: usize, instances_log2: f64) -> Option<usize> {
    let cap = ((n - r) / 2).min(r);
    // The cost increases with w, so the first weight that meets both targets is the smallest.
    let mut its = 0.0;
    let it_ops = libm::log2(r as f64) + libm::log2(n as f64);
    for w in 1..=cap {
        its += libm::log2((n - (w - 1)) as f64) - libm::log2((r - (w - 1)) as f64);
        let eff = (its - instances_log2).max(0.0);
        if eff + it_ops >= targets.classical_bits && 0.5 * eff + it_ops >= targets.pq_bits {
            return Some(w);
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SecurityTier {
    /// At least 80 bits post-quantum and 90 bits classical under the Prange model.
    #[default]
    Everyday80,
    /// At least 128 bits post-quantum under the Prange model.
    Standard128,
    /// Small fixed parameters for unit tests. Carries no security claim and is not the default.
    TestFast,
}

/// Attackable instances assumed per hint: every row of every droplet served under one weight.
pub const INSTANCES_LOG2: f64 = 30.0;

/// Repetition factors tried in order; the first one that reaches the targets is used.
const REPS: [usize; 7] = [4, 6, 8, 12, 16, 24, 32];

impl SecurityTier {
    pub fn targets(self) -> Option<Targets> {
        match self {
            SecurityTier::Everyday80 => Some(Targets { pq_bits: 80.0, classical_bits: 90.0 }),
            SecurityTier::Standard128 => Some(Targets { pq_bits: 128.0, classical_bits: 128.0 }),
            SecurityTier::TestFast => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            SecurityTier::Everyday80 => "Everyday80",
            SecurityTier::Standard128 => "Standard128",
            SecurityTier::TestFast => "TestFast",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamError {
    /// The inner dimension is too small for any repetition factor to reach the tier's bits.
    Infeasible { inner_dim: usize },
    Invalid(&'static str),
}

/// Parameters of one row-batch stage `Y = X W` with `X` private.
#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    pub tier: SecurityTier,
    /// Inner dimension of the product (columns of `X`, rows of `W`).
    pub inner_dim: usize,
    /// Row blocks the rows of `X` are split into.
    pub k_rows: usize,
    /// Collusion threshold: any `t` droplets reveal nothing about `X` through the ramp.
    pub t: usize,
    /// Repetition factor of the RAA generator; the code length is `rep * inner_dim`.
    pub rep: usize,
    /// Nonzero entries of every per-row noise vector.
    pub noise_weight: usize,
    /// Secret Freivalds probes per response check.
    pub probes: usize,
}

impl Params {
    /// Parameters for the tier, with the noise weight found by search against [`isd_cost`].
    pub fn new(tier: SecurityTier, inner_dim: usize, k_rows: usize, t: usize) -> Result<Params, ParamError> {
        if inner_dim == 0 || k_rows == 0 {
            return Err(ParamError::Invalid("inner_dim and k_rows must be positive"));
        }
        let (rep, noise_weight) = match tier.targets() {
            None => (4, 4.min(inner_dim)),
            Some(tg) => REPS
                .iter()
                .find_map(|&rep| noise_weight_for(&tg, rep * inner_dim, inner_dim, INSTANCES_LOG2).map(|w| (rep, w)))
                .ok_or(ParamError::Infeasible { inner_dim })?,
        };
        Ok(Params { tier, inner_dim, k_rows, t, rep, noise_weight, probes: 2 })
    }

    /// Code length of the RAA generator.
    pub fn code_len(&self) -> usize {
        self.rep * self.inner_dim
    }

    /// Prange cost of the chosen parameters on the full dimensions.
    pub fn isd(&self) -> IsdCost {
        isd_cost(self.code_len(), self.inner_dim, self.noise_weight.min(self.inner_dim), INSTANCES_LOG2)
    }

    /// Droplets needed to decode when none are lost: `k_rows + t`.
    pub fn symbols(&self) -> usize {
        self.k_rows + self.t
    }

    pub fn summary(&self) -> String {
        let c = self.isd();
        alloc::format!(
            "{} inner={} rows={} T={} rep={} w={} probes={} isd(pq={:.1}, classical={:.1})",
            self.tier.name(),
            self.inner_dim,
            self.k_rows,
            self.t,
            self.rep,
            self.noise_weight,
            self.probes,
            c.pq_bits,
            c.classical_bits
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_tier_is_everyday80() {
        assert_eq!(SecurityTier::default(), SecurityTier::Everyday80);
    }

    #[test]
    fn log2_choose_matches_small_values() {
        assert!((log2_choose(10, 3) - libm::log2(120.0)).abs() < 1e-9);
        assert!((log2_choose(52, 5) - libm::log2(2_598_960.0)).abs() < 1e-9);
    }

    #[test]
    fn tiers_meet_their_bits_on_full_dimensions() {
        for (inner, tier) in [
            (576usize, SecurityTier::Everyday80),
            (1536, SecurityTier::Everyday80),
            (4096, SecurityTier::Everyday80),
            (576, SecurityTier::Standard128),
            (4096, SecurityTier::Standard128),
        ] {
            let p = Params::new(tier, inner, 16, 2).unwrap();
            let tg = tier.targets().unwrap();
            let c = p.isd();
            assert!(c.pq_bits >= tg.pq_bits, "{}", p.summary());
            assert!(c.classical_bits >= tg.classical_bits, "{}", p.summary());
            // minimality: one weight lower misses a target
            let lo = isd_cost(p.code_len(), inner, p.noise_weight - 1, INSTANCES_LOG2);
            assert!(lo.pq_bits < tg.pq_bits || lo.classical_bits < tg.classical_bits, "{}", p.summary());
        }
        let e = Params::new(SecurityTier::Everyday80, 576, 16, 2).unwrap();
        assert!(e.isd().pq_bits >= 80.0 && e.isd().classical_bits >= 90.0);
        let s = Params::new(SecurityTier::Standard128, 576, 16, 2).unwrap();
        assert!(s.isd().pq_bits >= 128.0);
        assert!(s.noise_weight > e.noise_weight);
    }

    #[test]
    fn cost_grows_with_weight_and_shrinks_with_instances() {
        let a = isd_cost(2304, 576, 40, 0.0);
        let b = isd_cost(2304, 576, 60, 0.0);
        assert!(b.classical_bits > a.classical_bits && b.pq_bits > a.pq_bits);
        let c = isd_cost(2304, 576, 60, 20.0);
        assert!(c.classical_bits < b.classical_bits);
    }

    #[test]
    fn tiny_inner_dimension_is_rejected_for_real_tiers() {
        assert!(matches!(Params::new(SecurityTier::Everyday80, 8, 4, 1), Err(ParamError::Infeasible { .. })));
        assert!(Params::new(SecurityTier::TestFast, 8, 4, 1).is_ok());
    }
}
