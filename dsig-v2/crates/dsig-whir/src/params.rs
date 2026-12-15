//! Public parameters: a [`Schedule`] and its canonical transcript descriptor.

use crate::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, Regime, Schedule, ScheduleError};

/// Deployed WHIR security tier, matching `Dsig.ConcreteSecurity.SecurityTier` in Lean.
///
/// * [`SecurityTier::Everyday80`] is the default shipping profile: `>= 80`-bit QROM soundness at
///   `2^40` quantum queries (`eps_RBR <= 2^-168`) and `>= 104`-bit classical ROM soundness at
///   `2^64` queries, with 16-bit PoW grinding.
/// * [`SecurityTier::Standard128`] is the reference profile: `>= 128`-bit QROM soundness at
///   `2^64` quantum queries (`eps_RBR <= 2^-264`) and `>= 200`-bit classical ROM soundness at
///   `2^64` queries, with 16-bit PoW grinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum SecurityTier {
    #[default]
    Everyday80,
    Standard128,
}

impl SecurityTier {
    pub const fn name(self) -> &'static str {
        match self {
            SecurityTier::Everyday80 => "Everyday80",
            SecurityTier::Standard128 => "Standard128",
        }
    }

    /// Target QROM security bits (`eps_QROM <= 2^-target_qrom_bits` at `2^log_quantum_queries`).
    pub const fn target_qrom_bits(self) -> f64 {
        match self {
            SecurityTier::Everyday80 => 80.0,
            SecurityTier::Standard128 => 128.0,
        }
    }

    /// Base-2 logarithm of the adversary's quantum query budget (`40` for `Everyday80`, `64` for `Standard128`).
    pub const fn log_quantum_queries(self) -> f64 {
        match self {
            SecurityTier::Everyday80 => 40.0,
            SecurityTier::Standard128 => 64.0,
        }
    }

    /// Guaranteed classical ROM security bits at `2^64` classical queries.
    pub const fn target_rom_bits(self) -> f64 {
        match self {
            SecurityTier::Everyday80 => 104.0,
            SecurityTier::Standard128 => 200.0,
        }
    }

    /// Required round-by-round soundness floor (`-log2 eps_RBR >= min_rbr_bits`).
    pub const fn min_rbr_bits(self) -> f64 {
        match self {
            SecurityTier::Everyday80 => 168.0,
            SecurityTier::Standard128 => 264.0,
        }
    }

    /// Equivalent `Config::target_bits` (evaluated at `LOG_QUERY_BUDGET = 64.0`) that selects the
    /// exact same RBR floor as `target_qrom_bits()` at `log_quantum_queries()`.
    pub const fn config_target_bits(self) -> f64 {
        match self {
            // `qrom_bits(rbr, k, 40) >= 80` <-> `rbr >= 168.35` <-> `qrom_bits(rbr, k, 64) >= 32.01`.
            SecurityTier::Everyday80 => 32.01,
            SecurityTier::Standard128 => DEFAULT_TARGET_BITS,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct WhirParams {
    pub schedule: Schedule,
}

impl WhirParams {
    /// The shipped schedule of `num_vars` ([`crate::plans`], [`Schedule::shipped`]): 128 QROM
    /// bits at `2^64` queries.
    pub fn new(num_vars: usize, zk: bool) -> Result<Self, ScheduleError> {
        Schedule::shipped(num_vars, zk).map(|schedule| Self { schedule })
    }

    /// The shipped schedule for `num_vars` at `tier` ([`SecurityTier::Everyday80`] default or
    /// [`SecurityTier::Standard128`] reference).
    pub fn for_tier(num_vars: usize, zk: bool, tier: SecurityTier) -> Result<Self, ScheduleError> {
        Schedule::for_tier(num_vars, zk, tier).map(|schedule| Self { schedule })
    }

    /// An explicit calculator configuration.
    pub fn with_config(config: Config) -> Result<Self, ScheduleError> {
        Schedule::new(config).map(|schedule| Self { schedule })
    }

    /// A schedule with a chosen regime, default fold and target.
    pub fn with_regime(num_vars: usize, regime: Regime, zk: bool) -> Result<Self, ScheduleError> {
        Self::with_config(Config { num_vars, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk })
    }

    /// The plan `(min_log_domain0, folds)` with `grind` bits of proof of work on every query
    /// challenge ([`Schedule::from_plan_grinding`]).
    pub fn with_plan_grinding(config: Config, min_log_domain0: usize, folds: Vec<usize>, grind: usize) -> Result<Self, ScheduleError> {
        Schedule::from_plan_grinding(config, min_log_domain0, folds, grind).map(|schedule| Self { schedule })
    }

    /// Explicit per-round `(log_domains, folds)` with `grind` bits of proof of work
    /// ([`Schedule::from_plan_with_domains`]).
    pub fn with_plan_domains_grinding(
        config: Config,
        log_domains: Vec<usize>,
        folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        Schedule::from_plan_with_domains(config, log_domains, folds, grind).map(|schedule| Self { schedule })
    }

    /// Byte-budget-optimized `(log_domain0, per-round fold_vars)` schedule at 128 QROM bits (`2^64` queries).
    pub fn optimized(num_vars: usize, regime: Regime, zk: bool) -> Result<Self, ScheduleError> {
        Schedule::optimized(num_vars, regime, DEFAULT_TARGET_BITS, zk).map(|schedule| Self { schedule })
    }

    pub fn num_vars(&self) -> usize {
        self.schedule.config.num_vars
    }

    pub fn zk(&self) -> bool {
        self.schedule.config.zk
    }

    /// Variables of the committed polynomial.
    pub fn vars(&self) -> usize {
        self.schedule.vars
    }

    /// Code dimension of the committed oracle: `2^num_vars + blind_cells`.
    pub fn dim0(&self) -> usize {
        self.schedule.rounds[0].dim
    }

    /// The descriptor a transcript of hash mode `H` absorbs: [`Self::descriptor`] followed by the
    /// mode's tag, which is empty for the default [`crate::merkle::TurboShake400`].
    pub fn descriptor_for<H: crate::merkle::WhirHash>(&self) -> Vec<u8> {
        let mut out = self.descriptor();
        out.extend_from_slice(H::DESCRIPTOR_TAG);
        out
    }

    /// Every number the protocol depends on, absorbed before anything else.
    pub fn descriptor(&self) -> Vec<u8> {
        let s = &self.schedule;
        let mut out = b"dsig-whir/v1".to_vec();
        let mut put = |x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
        put(s.config.num_vars);
        put(s.config.zk as usize);
        put(s.config.regime.tag() as usize);
        put(s.vars);
        put(s.blind_cells);
        put(s.mask_dim);
        put(s.ood0);
        put(s.rounds.len());
        for r in &s.rounds {
            put(r.fold_vars);
            put(r.log_domain);
            put(r.dim);
            put(r.queries);
            put(r.ood_next);
        }
        put(s.final_vars);
        put(s.final_dim);
        // Grinding bits of every round, appended only when some round grinds, so a schedule
        // without grinding keeps its descriptor. A parser tells the two apart after `final_dim`:
        // the tag `whir/pow` read as a word is far above any count that can follow there (the
        // pair descriptor's `g_ood`), and the section's length, 8 + 8 * rounds bytes, is not a
        // multiple of the 40 bytes a round adds.
        if s.rounds.iter().any(|r| r.grind_bits > 0) {
            out.extend_from_slice(b"whir/pow");
            for r in &s.rounds {
                out.extend_from_slice(&(r.grind_bits as u64).to_le_bytes());
            }
        }
        out
    }
}
