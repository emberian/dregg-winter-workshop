//! `dark-ram`: oblivious read/write access to large secret-shared state held by three custodians.
//!
//! - [`dpf`]: vector-payload DPF over `Z_{2^64}` on the fixed-key AES GGM tree, evaluated by aligned blocks.
//! - [`rss`]: replicated secret sharing among three parties, opening and resharing.
//! - [`scan`]: backend (a), DPF scan reads and DPF write-back (Duoram-style) over replicated shares.
//! - [`tensor`]: backend (a)'s tensor read path: row and column DPFs and a matrix product per component.
//! - [`dkg`]: dealer-free generation of the scan RAM's DPF pairs by the custodians themselves.
//! - [`cluster`]: three parties on three threads with in-process channels running backend (a); implements
//!   [`RamBackend`], the one interface every backend offers.
//! - [`workloads`]: pointer chasing, expert fetch and a key-value store, each against a cleartext reference.
//!
//! Every backend's security model is stated in its module documentation.

pub mod cluster;
pub mod dkg;
pub mod dpf;
pub mod hss;
pub mod kv;
pub mod malicious_tree;
pub mod mpc;
pub mod rss;
pub mod scan;
pub mod tensor;
pub mod tree;
pub mod workloads;

pub use scan::RamError;

use rss::{RssVec, RssWord};

/// Bytes and rounds an access backend has used so far.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CostReport {
    /// Online bytes sent by each party.
    pub online_bytes: [u64; 3],
    /// Online rounds (as counted by party 0).
    pub rounds: u64,
    /// Preprocessing bytes received by each party from an ideal dealer (`0` when the custodians generate it).
    pub dealer_bytes: [u64; 3],
}

/// A three-custodian oblivious RAM of `2^n_bits` records of `w` words over `Z_{2^64}`, driven as one object: the
/// implementation runs the three parties' protocol code (each sees only its own state and messages) and plays the
/// client for the plaintext entry points. Shared entry points take and return each party's replicated shares, so
/// a workload can chain accesses without opening anything.
pub trait RamBackend {
    fn n_bits(&self) -> usize;
    fn w(&self) -> usize;
    /// Share a plaintext memory (record-major) into the parties.
    fn load(&mut self, plain: &[u64]);
    /// Reconstruct the whole memory (for tests), checking replicas.
    fn open_memory(&self) -> Result<Vec<u64>, RamError>;
    /// Client-side sharing of words and vectors.
    fn share_words(&mut self, v: &[u64]) -> [Vec<RssWord>; 3];
    fn share_vec(&mut self, v: &[u64]) -> [RssVec; 3];
    /// Reads at shared indices (any indices, in one batch).
    fn read_batch_shared(&mut self, idx: [Vec<RssWord>; 3]) -> Result<[Vec<RssVec>; 3], RamError>;
    /// `D[i_k] += delta_k` for every `k` (repeated indices accumulate).
    fn add_batch_shared(&mut self, idx: [Vec<RssWord>; 3], delta: [Vec<RssVec>; 3]) -> Result<(), RamError>;
    /// `D[i] = val`.
    fn write_shared(&mut self, idx: [RssWord; 3], val: [RssVec; 3]) -> Result<(), RamError>;
    fn cost(&self) -> CostReport;

    /// Plaintext convenience wrappers.
    fn read_batch(&mut self, idx: &[u64]) -> Result<Vec<Vec<u64>>, RamError> {
        let sh = self.share_words(idx);
        let out = self.read_batch_shared(sh)?;
        (0..idx.len())
            .map(|i| rss::reconstruct(&[out[0][i].clone(), out[1][i].clone(), out[2][i].clone()]).map_err(|m| RamError::ReplicaMismatch { component: m.component }))
            .collect()
    }
    fn add_batch(&mut self, idx: &[u64], delta: &[Vec<u64>]) -> Result<(), RamError> {
        let ish = self.share_words(idx);
        let d: Vec<[RssVec; 3]> = delta.iter().map(|d| self.share_vec(d)).collect();
        let dsh: [Vec<RssVec>; 3] = std::array::from_fn(|j| d.iter().map(|x| x[j].clone()).collect());
        self.add_batch_shared(ish, dsh)
    }
    fn write(&mut self, idx: u64, val: &[u64]) -> Result<(), RamError> {
        let i = self.share_words(&[idx]);
        let v = self.share_vec(val);
        self.write_shared([i[0][0], i[1][0], i[2][0]], v)
    }
}
