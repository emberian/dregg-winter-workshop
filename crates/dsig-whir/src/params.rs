//! Public parameters: a [`Schedule`] and its canonical transcript descriptor.

use crate::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, Regime, Schedule, ScheduleError};

#[derive(Clone, Debug, PartialEq)]
pub struct WhirParams {
    pub schedule: Schedule,
}

impl WhirParams {
    /// Default folding factor and target (128 QROM bits at `2^64` queries), cheapest proven
    /// regime.
    pub fn new(num_vars: usize, zk: bool) -> Result<Self, ScheduleError> {
        Schedule::cheapest_proven(num_vars, DEFAULT_FOLD, DEFAULT_TARGET_BITS, zk).map(|schedule| Self { schedule })
    }

    /// An explicit calculator configuration.
    pub fn with_config(config: Config) -> Result<Self, ScheduleError> {
        Schedule::new(config).map(|schedule| Self { schedule })
    }

    /// A schedule with a chosen regime, default fold and target.
    pub fn with_regime(num_vars: usize, regime: Regime, zk: bool) -> Result<Self, ScheduleError> {
        Self::with_config(Config { num_vars, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk })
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
        out
    }
}
