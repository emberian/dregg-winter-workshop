//! The two-dimensional composition: row droplets times output-column strips.
//!
//! A row code (the sprayer) turns a clear `X` into masked query droplets. Each droplet is sent to
//! every strip task; task `a` answers `q C_a`. For each droplet the Reed-Solomon layer of
//! [`crate::column_fountain`] decodes the answers, correcting wrong ones and recording signed
//! evidence, into the full response `q W` (all `N` columns). The row layer then applies its
//! public-weight spark check to the assembled response and, from the droplets that pass, ignites
//! the clear `X W`.

use crate::column_fountain::{
    query_context, task_point, Blame, ColumnFountain, FountainError, SignedResponse, SlashCert,
};
use crate::field::{Mat, P};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::fmt::Debug;
use ed25519_dalek::VerifyingKey;

/// The row-layer contract: the operations the grid needs from a sprayer.
pub trait RowCode {
    type Error: Debug;
    /// The masked query for droplet `id`.
    fn droplet(&mut self, id: u64) -> Mat;
    /// Public-weight, secret-free check that `response` is `query(id) * W`.
    fn spark_check(&self, id: u64, response: &Mat) -> bool;
    /// Recover the clear product from verified droplet responses.
    fn ignite(&mut self, responses: &[(u64, Mat)]) -> Result<Mat, Self::Error>;
}

/// A strip worker as seen by the client. `None` is a straggler; a wrong answer is whatever the
/// worker chooses to sign.
pub trait StripDevice {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse>;

    /// Ask tasks `0..n` for the same query and return every answer that came back. `quorum` is the
    /// number of answers the caller needs to decode; a networked fleet may stop waiting for
    /// stragglers once it has that many. The default asks one task after another.
    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let _ = quorum;
        (0..n).filter_map(|task| self.answer(task, context, query)).collect()
    }
}

/// Where a [`crate::engine::SprayEngine`] gets its strip devices. `open` is called once per weight
/// `key` with a closure that produces the `size()` coded strips, one per task; a provider that already
/// holds that weight's strips need not call it.
pub trait FleetProvider {
    /// Number of tasks (devices).
    fn size(&self) -> usize;
    /// Verifying key of every task.
    fn keys(&self) -> BTreeMap<u32, VerifyingKey>;
    /// A device for the weight `key`, loaded with the strips from `strips`.
    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<alloc::boxed::Box<dyn StripDevice>, alloc::string::String>;
    /// Tasks the operator deliberately made faulty (a test or benchmark harness); empty in production.
    fn known_faulty(&self) -> BTreeSet<u32> {
        BTreeSet::new()
    }
}

impl<F> StripDevice for F
where
    F: FnMut(u32, [u8; 32], &Mat) -> Option<SignedResponse>,
{
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        self(task, context, query)
    }
}

impl StripDevice for alloc::boxed::Box<dyn StripDevice> {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        (**self).answer(task, context, query)
    }
    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        (**self).answer_all(n, context, query, quorum)
    }
}

#[derive(Debug)]
pub enum GridError<E: Debug> {
    Shape,
    Ignite(E),
}

/// Why a droplet produced no response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DropletFailure {
    Decode(FountainError),
    /// Decoding succeeded but the assembled response failed the row layer's spark check.
    Spark,
}

#[derive(Clone, Debug)]
pub struct DropletOutcome {
    pub id: u64,
    /// Answers received, after dropping unsigned, mis-signed or malformed ones.
    pub answered: usize,
    /// Tasks found wrong, with the position where each was first caught.
    pub bad: Vec<Blame>,
    /// One certificate per bad task.
    pub certs: Vec<SlashCert>,
}

/// Byte accounting for one run. Multiplier fields compare against the clear `R x N` result.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct GridStats {
    /// Weight bytes one device holds.
    pub device_weight_bytes: usize,
    /// Query bytes sent to all devices, summed over droplets.
    pub upload_bytes: usize,
    /// Signed answer bytes received, summed over droplets.
    pub return_bytes: usize,
    /// Unsigned value bytes received.
    pub return_value_bytes: usize,
    /// Bytes of the clear responses `q W`, summed over droplets.
    pub clear_response_bytes: usize,
}

impl GridStats {
    pub fn return_multiplier(&self) -> f64 {
        self.return_value_bytes as f64 / self.clear_response_bytes as f64
    }
}

#[derive(Debug)]
pub struct GridOutcome {
    /// The clear product from the row layer.
    pub output: Mat,
    /// One entry per droplet that decoded and passed the spark check.
    pub droplets: Vec<DropletOutcome>,
    pub failed: Vec<(u64, DropletFailure)>,
    pub stats: GridStats,
}

/// Row droplets times `strips` coded output-column strips on `n` tasks, tolerating `e` wrong
/// answers per output position.
pub struct Grid2D {
    pub fountain: ColumnFountain,
    pub n: usize,
    pub e: usize,
    pub workers: BTreeMap<u32, VerifyingKey>,
}

impl Grid2D {
    pub fn new(
        fountain: ColumnFountain,
        n: usize,
        e: usize,
        workers: BTreeMap<u32, VerifyingKey>,
    ) -> Result<Grid2D, FountainError> {
        if n < fountain.strips + 2 * e || n as u64 >= P as u64 - 1 {
            return Err(FountainError::Shape);
        }
        Ok(Grid2D { fountain, n, e, workers })
    }

    /// Keep only well-formed, correctly signed, non-duplicate answers.
    fn accept(&self, context: [u8; 32], rows: usize, answers: Vec<SignedResponse>) -> Vec<SignedResponse> {
        let width = self.fountain.width();
        let mut seen = BTreeSet::new();
        answers
            .into_iter()
            .filter(|a| {
                (a.task as usize) < self.n
                    && a.context == context
                    && (a.rows as usize, a.cols as usize) == (rows, width)
                    && a.values.len() == rows * width
                    && a.values.iter().all(|&v| v < P)
                    && self.workers.get(&a.task).is_some_and(|k| a.verify(k).is_ok())
                    && seen.insert(a.task)
            })
            .collect()
    }

    /// Decode one droplet's answers into `q W`, with certificates for every task found wrong.
    pub fn decode_droplet(
        &self,
        id: u64,
        query: &Mat,
        answers: Vec<SignedResponse>,
    ) -> Result<(Mat, DropletOutcome), FountainError> {
        let context = query_context(id, query);
        let answers = self.accept(context, query.r, answers);
        let tasks: Vec<u32> = answers.iter().map(|a| a.task).collect();
        let mats: Vec<Mat> = answers.iter().map(SignedResponse::to_mat).collect();
        let refs: Vec<&Mat> = mats.iter().collect();
        let dec = self.fountain.decode(&tasks, &refs, self.e)?;
        let certs = dec
            .bad
            .iter()
            .map(|b| {
                SlashCert::new(
                    self.fountain.strips,
                    self.e,
                    context,
                    b.flat,
                    b.task,
                    answers.clone(),
                )
            })
            .collect();
        let outcome = DropletOutcome { id, answered: answers.len(), bad: dec.bad, certs };
        Ok((dec.product, outcome))
    }

    /// Run the whole pipeline for the given droplet ids against a fleet of devices.
    pub fn run<R: RowCode, D: StripDevice>(
        &self,
        code: &mut R,
        ids: &[u64],
        devices: &mut D,
    ) -> Result<GridOutcome, GridError<R::Error>> {
        let mut stats = GridStats {
            device_weight_bytes: self.fountain.strip_bytes(),
            ..GridStats::default()
        };
        let mut good: Vec<(u64, Mat)> = Vec::new();
        let mut droplets = Vec::new();
        let mut failed = Vec::new();
        for &id in ids {
            let query = code.droplet(id);
            if query.c != self.fountain.k {
                return Err(GridError::Shape);
            }
            let context = query_context(id, &query);
            debug_assert!((0..self.n as u32).all(|t| task_point(t) == t + 1));
            stats.upload_bytes += 4 * query.d.len() * self.n;
            let answers = devices.answer_all(self.n as u32, context, &query, self.fountain.strips + 2 * self.e);
            for a in &answers {
                stats.return_bytes += a.bytes();
                stats.return_value_bytes += 4 * a.values.len();
            }
            stats.clear_response_bytes += 4 * query.r * self.fountain.n_cols;
            match self.decode_droplet(id, &query, answers) {
                Err(e) => failed.push((id, DropletFailure::Decode(e))),
                Ok((response, outcome)) => {
                    if code.spark_check(id, &response) {
                        good.push((id, response));
                        droplets.push(outcome);
                    } else {
                        failed.push((id, DropletFailure::Spark));
                    }
                }
            }
        }
        let output = code.ignite(&good).map_err(GridError::Ignite)?;
        Ok(GridOutcome { output, droplets, failed, stats })
    }
}

#[cfg(test)]
mod tests;

impl RowCode for crate::spray::Sprayer<'_> {
    type Error = crate::spray::SprayError;
    fn droplet(&mut self, id: u64) -> Mat {
        crate::spray::Sprayer::droplet(self, id).query
    }
    fn spark_check(&self, id: u64, response: &Mat) -> bool {
        crate::spray::Sprayer::spark_check(self, id, response)
    }
    fn ignite(&mut self, responses: &[(u64, Mat)]) -> Result<Mat, Self::Error> {
        crate::spray::Sprayer::ignite(self, responses)
    }
}

/// A simulated fleet of strip devices: each holds one coded strip and a signing key. Per distinct query
/// exactly `silent` devices stay silent (stragglers); devices in `byzantine` add noise to every answer
/// they sign. Deterministic from the seed parts.
pub struct SimFleet {
    strips: alloc::vec::Vec<Mat>,
    keys: alloc::vec::Vec<ed25519_dalek::SigningKey>,
    byzantine: BTreeSet<u32>,
    silent: usize,
    rng: crate::field::Xof,
    silent_for: BTreeMap<[u8; 32], BTreeSet<u32>>,
}

impl SimFleet {
    pub fn new(
        strips: alloc::vec::Vec<Mat>,
        keys: alloc::vec::Vec<ed25519_dalek::SigningKey>,
        byzantine: BTreeSet<u32>,
        silent: usize,
        seed: &[&[u8]],
    ) -> SimFleet {
        assert_eq!(strips.len(), keys.len());
        SimFleet { strips, keys, byzantine, silent, rng: crate::field::Xof::new(seed), silent_for: BTreeMap::new() }
    }
    /// Devices that stayed silent for the most recent query.
    pub fn last_silent(&self) -> BTreeSet<u32> {
        self.silent_for.values().next().cloned().unwrap_or_default()
    }
    pub fn is_byzantine(&self, task: u32) -> bool {
        self.byzantine.contains(&task)
    }
}

impl StripDevice for SimFleet {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        if !self.silent_for.contains_key(&context) {
            let n = self.strips.len();
            let mut order: alloc::vec::Vec<u32> = (0..n as u32).collect();
            for i in (1..n).rev() {
                order.swap(i, self.rng.below(i as u64 + 1) as usize);
            }
            self.silent_for.clear();
            self.silent_for.insert(context, order[..self.silent.min(n)].iter().copied().collect());
        }
        if self.silent_for[&context].contains(&task) {
            return None;
        }
        let mut a = ColumnFountain::respond(&self.strips[task as usize], query);
        if self.byzantine.contains(&task) {
            for v in a.d.iter_mut() {
                *v = crate::field::fadd(*v, self.rng.m31_nonzero());
            }
        }
        Some(SignedResponse::sign(task, context, &a, &self.keys[task as usize]))
    }
}
