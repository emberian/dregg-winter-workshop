//! Witness encryption to Boolean quadratic systems, after Praxis (Tse, Vanjani, Vesely,
//! ePrint 2026/2971), on BN254, with relation front ends for SHA-256 preimages, RFC 6962
//! Merkle paths and the aikwua telemetry envelope. See README.md for what is assumed.

pub mod admissible;
pub mod bqs;
pub mod circuit;
pub mod escrow;
pub mod forms;
pub mod horn;
pub mod params;
pub mod poly;
pub mod qap;
pub mod scheme;
pub mod search;
pub mod sha256;
pub mod xorand;
