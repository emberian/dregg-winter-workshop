//! Funded inference with restartable, independently verified token generation.
//! The client authenticates its own acceptance history. The worker can settle
//! the last frame without keeping weights or model state online.
pub mod census;
mod client_resume;
mod handoff;
pub use handoff::GenerationHandoff;
pub mod audit;
mod journal;
pub mod open_weight;
pub mod open_weight_wire;
pub(crate) mod packed_y;
mod policy;
pub use policy::ControllerHistory;
mod replay;
pub(crate) mod signed;
pub use replay::model_plan;
pub use signed::sparse;
mod weight_cache;
mod worker_resume;

use super::{engine_err, InferenceError, TabTickFrame};
pub use bonsai_model::four_russians_sumcheck::VrfServerCommitment;
pub use client_resume::{InferenceMeter, IssuedHistory};
use dreggference_wire::receipt::sha256;
pub use policy::{handoff_predecessor, HandoffWinner, InferenceCall, InferencePolicy};
mod publication;
pub use publication::PortalHandoff;
pub(crate) use worker_resume::RegisteredWorkerCache;
pub use worker_resume::{WorkerGeneration, WorkerJournal, WorkerMeter};

#[cfg(test)]
mod successor_tests;

#[cfg(test)]
mod open_weight_probe;
