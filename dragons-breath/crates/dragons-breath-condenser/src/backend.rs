//! Sprayed backends: the quantized LLM and tensor programs run every outsourced contraction as
//! `spray -> catalyze -> ignite` through `dragons_breath_core::engine::SprayEngine`.
//!
//! A projection `y = x W` is split two ways. The private activation row `x` is turned into masked
//! row droplets by the [`Sprayer`] (Cauchy ramp plus RAA dual-LPN mask). The public weight is sliced
//! along its output columns into coded strips, one per device ([`ColumnFountain`]). A device holds
//! one strip and answers `query * strip`; the client decodes each droplet with Reed-Solomon error
//! correction, runs the secret-free spark check, and peels the droplets back to `x W`. The integers
//! that come out are exactly those of [`crate::tiny_llm::ClearBackend`].

use std::collections::HashMap;

use dragons_breath_core::engine::SprayEngine;
pub use dragons_breath_core::engine::{SprayConfig, SprayStats};
use dragons_breath_core::field::{centered, lift, Mat};
use dragons_breath_core::grid::FleetProvider;

use crate::program::{ClearOutsourcer, IMat, NodeId, Outsourcer, ProgramError, TensorProgram, WeightRef};
use crate::tiny_llm::{LinearBackend, LlmError, Proj, QuantMatrix, QuantWeights};

/// [`LinearBackend`] for the quantized LLM: one sprayed projection per call.
pub struct SprayedBackend<'a> {
    weights: &'a QuantWeights,
    pub engine: SprayEngine,
}

impl<'a> SprayedBackend<'a> {
    /// Construct a **simulated** in-process sprayed backend (client-derived worker keys).
    /// Production deployments MUST use [`SprayedBackend::with_provider`].
    pub fn new_simulated(weights: &'a QuantWeights, cfg: SprayConfig) -> Self {
        SprayedBackend { weights, engine: SprayEngine::new_simulated(cfg) }
    }
    /// Run the strips on the fleet behind `provider` (for instance a `TcpStripPool`).
    pub fn with_provider(weights: &'a QuantWeights, cfg: SprayConfig, provider: Box<dyn FleetProvider>) -> Self {
        SprayedBackend { weights, engine: SprayEngine::with_provider(cfg, provider) }
    }
    pub fn stats(&self) -> &SprayStats {
        &self.engine.stats
    }
}

impl LinearBackend for SprayedBackend<'_> {
    fn linear(&mut self, layer: usize, which: Proj, x: &[i32]) -> Result<Vec<i64>, LlmError> {
        let mut rows = self.linear_batch(layer, which, &[x.to_vec()])?;
        Ok(rows.remove(0))
    }

    /// One sprayed product for all rows: a `B x inp` activation matrix against the weight.
    fn linear_batch(&mut self, layer: usize, which: Proj, xs: &[Vec<i32>]) -> Result<Vec<Vec<i64>>, LlmError> {
        let m = self.weights.mat(layer, which);
        if xs.iter().any(|x| x.len() != m.inp) {
            return Err(LlmError::Backend(format!("input length != {}", m.inp)));
        }
        let xm = Mat::from_vec(xs.len(), m.inp, xs.iter().flatten().map(|&v| lift(v as i64)).collect());
        let key = (layer * 8 + which.index()) as u64;
        let y = self.engine.product(key, || field_weight(m), &xm).map_err(LlmError::Backend)?;
        Ok((0..xs.len()).map(|i| y.row(i).iter().map(|&v| centered(v)).collect()).collect())
    }
}

/// [`Outsourcer`] for tensor programs: every `Contract` runs through the sprayed fleet.
pub struct SprayOutsourcer {
    pub engine: SprayEngine,
    weights: HashMap<NodeId, Mat>,
}

impl SprayOutsourcer {
    /// Holds every `Public` leaf of `prog` (taken from `leaves`) and executes contractions on `provider`.
    pub fn from_leaves_with_provider(
        prog: &TensorProgram,
        leaves: &HashMap<NodeId, IMat>,
        cfg: SprayConfig,
        provider: Box<dyn FleetProvider>,
    ) -> Result<Self, ProgramError> {
        let clear = ClearOutsourcer::from_leaves(prog, leaves)?;
        Ok(SprayOutsourcer { engine: SprayEngine::with_provider(cfg, provider), weights: clear.into_weights() })
    }

    /// Holds every `Public` leaf of `prog` (taken from `leaves`) on an in-process **simulated** fleet.
    pub fn from_leaves_simulated(prog: &TensorProgram, leaves: &HashMap<NodeId, IMat>, cfg: SprayConfig) -> Result<Self, ProgramError> {
        let clear = ClearOutsourcer::from_leaves(prog, leaves)?;
        Ok(SprayOutsourcer { engine: SprayEngine::new_simulated(cfg), weights: clear.into_weights() })
    }
}

impl Outsourcer for SprayOutsourcer {
    fn contract(&mut self, x: &Mat, w: WeightRef, transpose_w: bool) -> Result<Mat, ProgramError> {
        let wm = self.weights.get(&w.0).ok_or_else(|| ProgramError::Backend(format!("unknown weight {}", w.0)))?;
        let key = (w.0 as u64) << 1 | transpose_w as u64;
        let eff = || if transpose_w { wm.transpose() } else { wm.clone() };
        self.engine.product(key, eff, x).map_err(ProgramError::Backend)
    }
}

fn field_weight(m: &QuantMatrix) -> Mat {
    let mut w = Mat::zeros(m.inp, m.out);
    for j in 0..m.out {
        let col = &m.w[j * m.inp..(j + 1) * m.inp];
        for (i, &v) in col.iter().enumerate() {
            w.d[i * m.out + j] = lift(v as i64);
        }
    }
    w
}

