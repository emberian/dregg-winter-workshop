//! Isolated fixture funding shared with the actual FundingObserver tests.
#![allow(dead_code)]
use dreggference_node::inference_funding::FundingPool;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
#[path = "../../src/inference_funding/bank.rs"]
mod bank;
pub use bank::{at_url, fixture, with_terms};
