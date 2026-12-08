//! The two-dimensional composition: row droplets times output-column strips.
//!
//! A row code (the sprayer) turns a clear `X` into masked query droplets. Each droplet is sent to
//! every strip task; task `a` answers `q C_a`. For each droplet the Reed-Solomon layer of
//! [`crate::column_fountain`] decodes the answers, correcting wrong ones and recording signed
//! evidence, into the full response `q W` (all `N` columns). The row layer then applies its
//! public-weight spark check to the assembled response and, from the droplets that pass, ignites
//! the clear `X W`.

use crate::column_fountain::{
    query_context, strip_digest, task_point, Blame, ColumnFountain, FountainError,
    FraudStatementPqKey, SignedResponse, SlashCert, StripSparkHint,
};
use crate::field::{Mat, P};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Debug;
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey};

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
/// worker chooses to sign. The client supplies `query_id` and `query`; the worker itself derives
/// `query_context(query_id, query)` over the exact matrix it multiplies (never trusting a raw
/// client-chosen context digest).
pub trait StripDevice {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse>;

    /// Ask a specific disjoint cluster `tasks` for `query` and return every answer that came back.
    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let _ = quorum;
        tasks.iter().filter_map(|&task| self.answer(task, query_id, query)).collect()
    }

    /// Ask tasks `0..n` for the same query and return every answer that came back. `quorum` is the
    /// number of answers the caller needs to decode; a networked fleet may stop waiting for
    /// stragglers once it has that many. The default asks one task after another.
    fn answer_all(&mut self, n: u32, query_id: u64, query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n).collect();
        self.answer_subset(&tasks, query_id, query, quorum)
    }
}

/// Where a [`crate::engine::SprayEngine`] gets its strip devices. `open` is called once per weight
/// `key` with a closure that produces the `size()` coded strips, one per task; a provider that already
/// holds that weight's strips need not call it.
pub trait FleetProvider {
    /// Number of tasks (devices).
    fn size(&self) -> usize;
    /// Verifying key of every task.
    fn keys(&self) -> BTreeMap<u32, Ed448VerifyingKey>;
    /// A device for the weight `key`, loaded with the strips from `strips`.
    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<alloc::boxed::Box<dyn StripDevice>, alloc::string::String>;
    /// Tasks the operator deliberately made faulty (a test or benchmark harness); empty in production.
    fn known_faulty(&self) -> BTreeSet<u32> {
        BTreeSet::new()
    }
}

impl<F> StripDevice for F
where
    F: FnMut(u32, u64, &Mat) -> Option<SignedResponse>,
{
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        self(task, query_id, query)
    }
}

impl StripDevice for alloc::boxed::Box<dyn StripDevice> {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        (**self).answer(task, query_id, query)
    }
    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        (**self).answer_subset(tasks, query_id, query, quorum)
    }
    fn answer_all(&mut self, n: u32, query_id: u64, query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        (**self).answer_all(n, query_id, query, quorum)
    }
}

#[derive(Debug)]
pub enum GridError<E: Debug> {
    Shape,
    /// Disjoint cluster routing refused to send `per_cluster > limit` droplets of one ramp polynomial to a worker.
    PrivacyBudgetExceeded { per_cluster: usize, limit: usize },
    Ignite(E),
}

/// Why a droplet produced no response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DropletFailure {
    Decode(FountainError),
    /// Post-commit verification stalled because too many workers lied (`have < need`), while
    /// preserving verified [`SlashCert`]s so stall-forcing Byzantine workers never escape slashing.
    StallBlamed {
        have: usize,
        need: usize,
        bad: Vec<Blame>,
        certs: Vec<SlashCert>,
        blamed_query: Mat,
    },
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
    /// Query matrix for this droplet when `certs` is non-empty (so callers can verify every
    /// [`SlashCert`] offline via [`SlashCert::verify_against_strip`]); `None` on the clean path.
    pub blamed_query: Option<Mat>,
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

/// Row droplets times `strips` coded output-column strips across disjoint worker clusters.
pub struct Grid2D {
    pub fountain: ColumnFountain,
    pub n: usize,
    pub e: usize,
    pub workers: BTreeMap<u32, Ed448VerifyingKey>,
    /// Disjoint worker clusters `C_0 .. C_{M-1}`: droplet `idx` routes strictly to `clusters[idx % M]`.
    pub clusters: Vec<Vec<u32>>,
    /// Hard cap on droplets of a single ramp polynomial sent to any one cluster (`0` = unguarded test code).
    pub max_droplets_per_cluster: usize,
    /// Optional legacy client-private strip spark hint (`W_s * bank`). `None` when using the default
    /// fresh per-query full-width post-commit Freivalds verifier (`fresh_fullwidth == true`).
    pub spark: Option<StripSparkHint>,
    /// Whether to run fresh per-query full-width post-commit Fiat-Shamir `F_{M31}` Freivalds
    /// verification against `blame_weight` (ZERO static probe bank!).
    fresh_fullwidth: bool,
    /// Expected `strip_digest` per worker task (enforced on incoming responses when populated).
    pub strip_digests: BTreeMap<u32, [u8; 32]>,
    /// Public weight matrix used for fresh full-width Freivalds checks and live
    /// `SlashCert::verify_against_strip` checks on blame emission.
    blame_weight: Option<Mat>,
}

impl Grid2D {
    pub fn new(
        fountain: ColumnFountain,
        n: usize,
        e: usize,
        workers: BTreeMap<u32, Ed448VerifyingKey>,
    ) -> Result<Grid2D, FountainError> {
        if n < fountain.strips + 2 * e || n as u64 >= P as u64 - 1 {
            return Err(FountainError::Shape);
        }
        Ok(Grid2D {
            fountain,
            n,
            e,
            workers,
            clusters: vec![(0..n as u32).collect()],
            max_droplets_per_cluster: 0,
            spark: None,
            fresh_fullwidth: false,
            strip_digests: BTreeMap::new(),
            blame_weight: None,
        })
    }

    /// Construct a disjoint-cluster `Grid2D` backed by **fresh per-query full-width post-commit
    /// Fiat-Shamir `F_{M31}` Freivalds** verification against the public weight `w` (**ZERO** static
    /// probe bank!) and enforcing `<= max_droplets_per_cluster` droplets per worker.
    pub fn new_clustered_fullwidth(
        fountain: ColumnFountain,
        clusters: Vec<Vec<u32>>,
        e: usize,
        max_droplets_per_cluster: usize,
        w: Mat,
        strip_digests: BTreeMap<u32, [u8; 32]>,
        workers: BTreeMap<u32, Ed448VerifyingKey>,
    ) -> Result<Grid2D, FountainError> {
        if clusters.is_empty() || (w.r, w.c) != (fountain.k, fountain.n_cols) {
            return Err(FountainError::Shape);
        }
        let mut seen = BTreeSet::new();
        let mut max_task = 0u32;
        for cl in &clusters {
            if cl.len() < fountain.strips {
                return Err(FountainError::Shape);
            }
            for &t in cl {
                if t >= P - 1 || !seen.insert(t) {
                    return Err(FountainError::Shape);
                }
                max_task = max_task.max(t + 1);
            }
        }
        let n = seen.len().max(max_task as usize);
        Ok(Grid2D {
            fountain,
            n,
            e,
            workers,
            clusters,
            max_droplets_per_cluster,
            spark: None,
            fresh_fullwidth: true,
            strip_digests,
            blame_weight: Some(w),
        })
    }

    /// Construct a disjoint-cluster `Grid2D` backed by the legacy low-RAM [`StripSparkHint`] static
    /// 4-column bank. Prefer [`Grid2D::new_clustered_fullwidth`] in production.
    pub fn new_clustered(
        fountain: ColumnFountain,
        clusters: Vec<Vec<u32>>,
        e: usize,
        max_droplets_per_cluster: usize,
        spark: StripSparkHint,
        workers: BTreeMap<u32, Ed448VerifyingKey>,
    ) -> Result<Grid2D, FountainError> {
        if clusters.is_empty()
            || spark.k != fountain.k
            || spark.strips != fountain.strips
            || spark.width != fountain.width()
        {
            return Err(FountainError::Shape);
        }
        let mut seen = BTreeSet::new();
        let mut max_task = 0u32;
        for cl in &clusters {
            if cl.len() < fountain.strips {
                return Err(FountainError::Shape);
            }
            for &t in cl {
                if t >= P - 1 || !seen.insert(t) {
                    return Err(FountainError::Shape);
                }
                max_task = max_task.max(t + 1);
            }
        }
        let n = seen.len().max(max_task as usize);
        Ok(Grid2D {
            fountain,
            n,
            e,
            workers,
            clusters,
            max_droplets_per_cluster,
            spark: Some(spark),
            fresh_fullwidth: false,
            strip_digests: BTreeMap::new(),
            blame_weight: None,
        })
    }

    /// True if this grid uses fresh per-query full-width post-commit Freivalds (zero static bank).
    pub fn uses_fresh_fullwidth_freivalds(&self) -> bool {
        self.fresh_fullwidth
    }

    /// True if this grid uses any post-commitment Freivalds verifier (fresh full-width or legacy hint).
    pub fn uses_postcommit_freivalds(&self) -> bool {
        self.fresh_fullwidth || self.spark.is_some()
    }

    /// Public weight attached to this grid for fresh verification and blame checking, if any.
    pub fn blame_weight(&self) -> Option<&Mat> {
        self.blame_weight.as_ref()
    }

    /// Attach the public weight `w` and expected per-task `strip_digests` so every incoming answer
    /// binds to its exact strip digest and every emitted [`SlashCert`] is verified live via
    /// [`SlashCert::verify_against_strip`].
    pub fn with_strip_verification(
        mut self,
        w: Mat,
        strip_digests: BTreeMap<u32, [u8; 32]>,
    ) -> Self {
        self.blame_weight = Some(w);
        self.strip_digests = strip_digests;
        self
    }

    /// Partition `0..n` into `num_clusters` interleaved disjoint worker clusters.
    pub fn partition_disjoint_clusters(n: usize, num_clusters: usize) -> Vec<Vec<u32>> {
        assert!(num_clusters >= 1 && n >= num_clusters);
        (0..num_clusters)
            .map(|c| (0..n as u32).filter(|&t| (t as usize) % num_clusters == c).collect())
            .collect()
    }

    /// Exact droplet IDs routed to each worker `task` when `ids` are dispatched through `self.clusters`.
    pub fn worker_droplet_views(&self, ids: &[u64]) -> BTreeMap<u32, Vec<u64>> {
        let mut views: BTreeMap<u32, Vec<u64>> = BTreeMap::new();
        for cl in &self.clusters {
            for &t in cl {
                views.entry(t).or_default();
            }
        }
        for (idx, &id) in ids.iter().enumerate() {
            let cl = &self.clusters[idx % self.clusters.len()];
            for &t in cl {
                views.entry(t).or_default().push(id);
            }
        }
        views
    }

    /// Keep only well-formed, correctly signed, non-duplicate answers from `allowed` tasks.
    fn accept(
        &self,
        context: [u8; 32],
        rows: usize,
        allowed: Option<&BTreeSet<u32>>,
        answers: Vec<SignedResponse>,
    ) -> Vec<SignedResponse> {
        let width = self.fountain.width();
        let mut seen = BTreeSet::new();
        answers
            .into_iter()
            .filter(|a| {
                (a.task as usize) < self.n
                    && allowed.is_none_or(|set| set.contains(&a.task))
                    && a.context == context
                    && (self.strip_digests.is_empty()
                        || self.strip_digests.get(&a.task) == Some(&a.strip_digest))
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
        self.decode_droplet_with_entropy(id, query, None, &[0u8; 32], answers)
    }

    fn decode_droplet_with_entropy(
        &self,
        id: u64,
        query: &Mat,
        allowed: Option<&BTreeSet<u32>>,
        post_commit_entropy: &[u8; 32],
        answers: Vec<SignedResponse>,
    ) -> Result<(Mat, DropletOutcome), FountainError> {
        let context = query_context(id, query);
        let answers = self.accept(context, query.r, allowed, answers);
        let dec = if self.fresh_fullwidth {
            let w = self.blame_weight.as_ref().ok_or(FountainError::Shape)?;
            self.fountain.decode_postcommit_fullwidth_freivalds(
                query,
                w,
                &context,
                post_commit_entropy,
                &answers,
            )?
        } else if let Some(spark) = &self.spark {
            self.fountain
                .decode_postcommit_freivalds(query, spark, &context, post_commit_entropy, &answers)?
        } else {
            let tasks: Vec<u32> = answers.iter().map(|a| a.task).collect();
            let mats: Vec<Mat> = answers.iter().map(SignedResponse::to_mat).collect();
            let refs: Vec<&Mat> = mats.iter().collect();
            self.fountain.decode(&tasks, &refs, self.e)?
        };
        let certs = self.build_and_verify_certs(id, query, context, &dec.bad, &answers)?;
        let blamed_query = if certs.is_empty() { None } else { Some(query.clone()) };
        let outcome = DropletOutcome { id, answered: answers.len(), bad: dec.bad, certs, blamed_query };
        Ok((dec.product, outcome))
    }

    fn build_and_verify_certs(
        &self,
        id: u64,
        query: &Mat,
        context: [u8; 32],
        bad: &[Blame],
        answers: &[SignedResponse],
    ) -> Result<Vec<SlashCert>, FountainError> {
        let mut certs = Vec::with_capacity(bad.len());
        for b in bad {
            let cert = SlashCert::new(
                self.fountain.strips,
                self.e,
                context,
                b.flat,
                b.task,
                answers.to_vec(),
            );
            if let Some(w) = &self.blame_weight {
                let strip = self.fountain.strip_for(w, b.task);
                cert.verify_against_strip(id, query, &strip, &self.workers)
                    .map_err(|_| FountainError::InvalidBlame)?;
            }
            certs.push(cert);
        }
        Ok(certs)
    }

    fn decode_accepted_for_run(
        &self,
        id: u64,
        query: &Mat,
        context: [u8; 32],
        post_commit_entropy: &[u8; 32],
        answers: &[SignedResponse],
    ) -> Result<(Mat, DropletOutcome), DropletFailure> {
        let dec_res = if self.fresh_fullwidth {
            match self.blame_weight.as_ref() {
                Some(w) => self.fountain.decode_postcommit_fullwidth_freivalds(
                    query,
                    w,
                    &context,
                    post_commit_entropy,
                    answers,
                ),
                None => Err(FountainError::Shape),
            }
        } else if let Some(spark) = &self.spark {
            self.fountain
                .decode_postcommit_freivalds(query, spark, &context, post_commit_entropy, answers)
        } else {
            let tasks: Vec<u32> = answers.iter().map(|a| a.task).collect();
            let mats: Vec<Mat> = answers.iter().map(SignedResponse::to_mat).collect();
            let refs: Vec<&Mat> = mats.iter().collect();
            self.fountain.decode(&tasks, &refs, self.e)
        };
        match dec_res {
            Ok(dec) => {
                let certs = self
                    .build_and_verify_certs(id, query, context, &dec.bad, answers)
                    .map_err(DropletFailure::Decode)?;
                let blamed_query = if certs.is_empty() { None } else { Some(query.clone()) };
                let outcome =
                    DropletOutcome { id, answered: answers.len(), bad: dec.bad, certs, blamed_query };
                Ok((dec.product, outcome))
            }
            Err(FountainError::StallAfterBlame { have, need, bad }) => {
                match self.build_and_verify_certs(id, query, context, &bad, answers) {
                    Ok(certs) if !certs.is_empty() => Err(DropletFailure::StallBlamed {
                        have,
                        need,
                        bad,
                        certs,
                        blamed_query: query.clone(),
                    }),
                    Ok(_) => Err(DropletFailure::Decode(FountainError::StallAfterBlame {
                        have,
                        need,
                        bad,
                    })),
                    Err(e) => Err(DropletFailure::Decode(e)),
                }
            }
            Err(e) => Err(DropletFailure::Decode(e)),
        }
    }

    /// Run the whole pipeline for the given droplet ids against a fleet of devices.
    pub fn run<R: RowCode, D: StripDevice>(
        &self,
        code: &mut R,
        ids: &[u64],
        devices: &mut D,
    ) -> Result<GridOutcome, GridError<R::Error>> {
        self.run_with_entropy(code, ids, devices, &[0u8; 32])
    }

    /// Run the pipeline mixing fresh post-collection entropy into post-commitment 2-`gamma` challenges.
    pub fn run_with_entropy<R: RowCode, D: StripDevice>(
        &self,
        code: &mut R,
        ids: &[u64],
        devices: &mut D,
        post_commit_entropy: &[u8; 32],
    ) -> Result<GridOutcome, GridError<R::Error>> {
        if self.max_droplets_per_cluster > 0 && !ids.is_empty() {
            let per_cluster = ids.len().div_ceil(self.clusters.len());
            if per_cluster > self.max_droplets_per_cluster {
                return Err(GridError::PrivacyBudgetExceeded {
                    per_cluster,
                    limit: self.max_droplets_per_cluster,
                });
            }
        }

        let mut stats = GridStats {
            device_weight_bytes: self.fountain.strip_bytes(),
            ..GridStats::default()
        };
        let mut good: Vec<(u64, Mat)> = Vec::new();
        let mut droplets = Vec::new();
        let mut failed = Vec::new();
        for (idx, &id) in ids.iter().enumerate() {
            let query = code.droplet(id);
            if query.c != self.fountain.k {
                return Err(GridError::Shape);
            }
            let context = query_context(id, &query);
            let cluster = &self.clusters[idx % self.clusters.len()];
            debug_assert!(cluster.iter().all(|&t| task_point(t) == t + 1));
            stats.upload_bytes += 4 * query.d.len() * cluster.len();
            // Under post-commit Freivalds, keep the hard blocking quorum at `strips` so hung
            // workers never stall an honest quorum; if fast Byzantine liars crowd out honest
            // workers (`StallBlamed`), perform a single targeted top-up from the remaining tasks.
            let quorum = if self.uses_postcommit_freivalds() {
                self.fountain.strips.min(cluster.len())
            } else {
                self.fountain.strips + 2 * self.e
            };
            let answers = devices.answer_subset(cluster, id, &query, quorum);
            let mut responded: BTreeSet<u32> = BTreeSet::new();
            for a in &answers {
                stats.return_bytes += a.bytes();
                stats.return_value_bytes += 4 * a.values.len();
                responded.insert(a.task);
            }
            stats.clear_response_bytes += 4 * query.r * self.fountain.n_cols;
            let allowed: BTreeSet<u32> = cluster.iter().copied().collect();
            let mut accepted = self.accept(context, query.r, Some(&allowed), answers);
            let mut drop_ent = [0u8; 32];
            let mut h = blake3::Hasher::new();
            h.update(b"dragons-breath/grid-droplet-postcommit/v1");
            h.update(post_commit_entropy);
            h.update(&id.to_le_bytes());
            drop_ent.copy_from_slice(h.finalize().as_bytes());

            let mut res = self.decode_accepted_for_run(id, &query, context, &drop_ent, &accepted);
            if let Err(DropletFailure::StallBlamed { have, need, .. }) = &res {
                let missing = need.saturating_sub(*have);
                let rest: Vec<u32> =
                    cluster.iter().copied().filter(|t| !responded.contains(t)).collect();
                if missing > 0 && rest.len() >= missing {
                    stats.upload_bytes += 4 * query.d.len() * rest.len();
                    let extra = devices.answer_subset(&rest, id, &query, missing);
                    for a in &extra {
                        stats.return_bytes += a.bytes();
                        stats.return_value_bytes += 4 * a.values.len();
                    }
                    if !extra.is_empty() {
                        let mut have_tasks: BTreeSet<u32> =
                            accepted.iter().map(|a| a.task).collect();
                        for a in self.accept(context, query.r, Some(&allowed), extra) {
                            if have_tasks.insert(a.task) {
                                accepted.push(a);
                            }
                        }
                        let mut topup_ent = [0u8; 32];
                        let mut ht = blake3::Hasher::new();
                        ht.update(b"dragons-breath/grid-droplet-postcommit-topup/v1");
                        ht.update(&drop_ent);
                        topup_ent.copy_from_slice(ht.finalize().as_bytes());
                        res = self.decode_accepted_for_run(
                            id,
                            &query,
                            context,
                            &topup_ent,
                            &accepted,
                        );
                    }
                }
            }

            match res {
                Err(failure) => failed.push((id, failure)),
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

/// A simulated fleet of strip devices: each holds one coded strip and a signing key. Per queried
/// subset, a proportional number of devices stay silent (stragglers); devices in `byzantine` add
/// noise to every answer they sign. Deterministic from the seed parts.
pub struct SimFleet {
    strips: alloc::vec::Vec<Mat>,
    strip_digests: alloc::vec::Vec<[u8; 32]>,
    keys: alloc::vec::Vec<Ed448SigningKey>,
    pq_keys: alloc::vec::Vec<FraudStatementPqKey>,
    byzantine: BTreeSet<u32>,
    silent: usize,
    rng: crate::field::Xof,
    silent_for: BTreeMap<[u8; 32], BTreeSet<u32>>,
    recent_silent: BTreeSet<u32>,
    worker_seq: u64,
}

impl SimFleet {
    pub fn new(
        strips: alloc::vec::Vec<Mat>,
        keys: alloc::vec::Vec<Ed448SigningKey>,
        byzantine: BTreeSet<u32>,
        silent: usize,
        seed: &[&[u8]],
    ) -> SimFleet {
        assert_eq!(strips.len(), keys.len());
        let strip_digests = strips.iter().map(strip_digest).collect();
        let pq_keys = keys.iter().map(FraudStatementPqKey::from_ed448).collect();
        SimFleet {
            strips,
            strip_digests,
            keys,
            pq_keys,
            byzantine,
            silent,
            rng: crate::field::Xof::new(seed),
            silent_for: BTreeMap::new(),
            recent_silent: BTreeSet::new(),
            worker_seq: 0,
        }
    }

    fn next_worker_nonce(&mut self, task: u32) -> [u8; 32] {
        let seq = self.worker_seq;
        self.worker_seq = self.worker_seq.wrapping_add(1);
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/sim-worker-nonce/v1");
        h.update(&task.to_le_bytes());
        h.update(&seq.to_le_bytes());
        *h.finalize().as_bytes()
    }
    /// Clear accumulated silent-device tracking before a new projection batch.
    pub fn clear_recent_silent(&mut self) {
        self.recent_silent.clear();
    }
    /// Devices that stayed silent across the most recent projection batch.
    pub fn last_silent(&self) -> BTreeSet<u32> {
        if !self.recent_silent.is_empty() {
            self.recent_silent.clone()
        } else {
            self.silent_for.values().next().cloned().unwrap_or_default()
        }
    }
    pub fn is_byzantine(&self, task: u32) -> bool {
        self.byzantine.contains(&task)
    }
}

impl StripDevice for SimFleet {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        let context = query_context(query_id, query);
        if !self.silent_for.contains_key(&context) {
            let n = self.strips.len();
            let mut order: alloc::vec::Vec<u32> = (0..n as u32).collect();
            for i in (1..n).rev() {
                order.swap(i, self.rng.below(i as u64 + 1) as usize);
            }
            self.silent_for.clear();
            let chosen: BTreeSet<u32> = order[..self.silent.min(n)].iter().copied().collect();
            self.recent_silent.extend(&chosen);
            self.silent_for.insert(context, chosen);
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
        let worker_nonce = self.next_worker_nonce(task);
        Some(SignedResponse::sign_for_epoch(
            task,
            context,
            self.strip_digests[task as usize],
            &a,
            0,
            worker_nonce,
            [0u8; 32],
            &self.pq_keys[task as usize],
            &self.keys[task as usize],
        ))
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        query_id: u64,
        query: &Mat,
        _quorum: usize,
    ) -> Vec<SignedResponse> {
        let context = query_context(query_id, query);
        let total = self.strips.len().max(1);
        let cut = (self.silent * tasks.len()) / total;
        let mut order = tasks.to_vec();
        for i in (1..order.len()).rev() {
            order.swap(i, self.rng.below(i as u64 + 1) as usize);
        }
        let silent_set: BTreeSet<u32> = order[..cut.min(order.len())].iter().copied().collect();
        self.recent_silent.extend(&silent_set);
        let mut out = alloc::vec::Vec::with_capacity(tasks.len());
        for &task in tasks {
            if silent_set.contains(&task) {
                continue;
            }
            let mut a = ColumnFountain::respond(&self.strips[task as usize], query);
            if self.byzantine.contains(&task) {
                for v in a.d.iter_mut() {
                    *v = crate::field::fadd(*v, self.rng.m31_nonzero());
                }
            }
            let worker_nonce = self.next_worker_nonce(task);
            out.push(SignedResponse::sign_for_epoch(
                task,
                context,
                self.strip_digests[task as usize],
                &a,
                0,
                worker_nonce,
                [0u8; 32],
                &self.pq_keys[task as usize],
                &self.keys[task as usize],
            ));
        }
        out
    }
}
