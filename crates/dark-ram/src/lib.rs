//! `dark-ram`: oblivious read/write access to large secret-shared state held by three custodians.
//!
//! - [`dpf`]: vector-payload DPF over `Z_{2^64}` on the fixed-key AES GGM tree, evaluated by aligned blocks.
//! - [`rss`]: replicated secret sharing among three parties, opening and resharing.
//! - [`scan`]: backend (a), DPF scan reads and DPF write-back (Duoram-style) over replicated shares.
//! - [`dkg`]: dealer-free generation of the scan RAM's DPF pairs by the custodians themselves.
//! - [`cluster`]: three parties on three threads with in-process channels, for tests, workloads and benchmarks.
//! - [`workloads`]: pointer chasing, expert fetch and a key-value store, each against a cleartext reference.
//!
//! Every backend's security model is stated in its module documentation.

pub mod cluster;
pub mod dkg;
pub mod dpf;
pub mod rss;
pub mod scan;
pub mod workloads;
