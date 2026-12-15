//! Funded inference with restartable, independently verified token generation.
//! The client authenticates its own acceptance history. The worker can settle
//! the last frame without keeping weights or model state online.
mod client_resume;
mod journal;
mod policy;
mod replay;
mod worker_resume;

use super::{engine_err, InferenceError, TabTickFrame};
pub use bonsai_model::four_russians_sumcheck::VrfServerCommitment;
pub use client_resume::InferenceMeter;
use dreggference_wire::receipt::sha256;
pub use policy::{InferenceCall, InferencePolicy};
pub use worker_resume::{WorkerGeneration, WorkerJournal, WorkerMeter};
