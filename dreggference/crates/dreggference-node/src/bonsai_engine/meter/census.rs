//! Byte accounting for the compact replay codec. Existing proof_bytes()
//! helpers describe mathematical proof payloads. Here every length, name,
//! option tag and omitted X prefix is also charged exactly once.
//! Set DREGG_INFERENCE_CENSUS in the worker to print per-pass diagnostics.

use super::packed_y;
use crate::verifiable_math::{StapledBundleError, StapledInferenceBundle, StapledLayerLink};
use std::{fmt::Write, sync::OnceLock};

/// Disjoint projection components, except raw_y which replaces packed_y
/// to price the older DRGRPLY1 codec. All counts are bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProjectionBytes {
    pub framing: usize,
    pub raw_y: usize,
    pub packed_y: usize,
    pub matmul: usize,
    pub scales: usize,
    pub roots: usize,
    pub tile_evals: usize,
    pub outerlab: usize,
}

impl ProjectionBytes {
    pub fn wire_bytes(&self) -> usize {
        self.framing
            + self.packed_y
            + self.matmul
            + self.scales
            + self.roots
            + self.tile_evals
            + self.outerlab
    }

    fn add(&mut self, row: &Self) {
        self.framing += row.framing;
        self.raw_y += row.raw_y;
        self.packed_y += row.packed_y;
        self.matmul += row.matmul;
        self.scales += row.scales;
        self.roots += row.roots;
        self.tile_evals += row.tile_evals;
        self.outerlab += row.outerlab;
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct ReplayCensus {
    pub header: usize,
    pub links: usize,
    pub sampling: usize,
    pub rounding: usize,
    pub projections: Vec<(String, ProjectionBytes)>,
    pub aggregate: ProjectionBytes,
}

impl ReplayCensus {
    /// Measure the replay encoding before consuming a bundle. No trit,
    /// activation, scale or opening vectors are copied or reserialized.
    pub fn measure(bundle: &StapledInferenceBundle) -> Self {
        let mut aggregate = ProjectionBytes::default();
        let mut projections = Vec::with_capacity(bundle.projections.len());
        for rec in &bundle.projections {
            let p = &rec.proof;
            let w = &p.weight_opening;
            let row = ProjectionBytes {
                // Name, five u64 dimensions and three commitments, two
                // vector counts, then sumcheck round count. Weight opening
                // framing includes geometry and all nested length words.
                framing: 4
                    + rec.layer_name.len()
                    + 5 * 8
                    + 3 * 32
                    + 2 * 4
                    + 4
                    + 3 * 8
                    + 3 * 4
                    + 4 * (w.outerlab_roots_wire.len() + w.outerlab_proofs_wire.len()),
                raw_y: p.y_vec.len() * 8,
                packed_y: packed_y::payload_bytes(&p.y_vec),
                matmul: (3 + 3 * p.round_polys.len()) * 40,
                scales: 1 + w.scale_opening.as_ref().map_or(0, |s| {
                    8 + 4 + s.round_polys.len() * 160 + 80 + 32 + 4 + s.scales_fp.len() * 8
                }),
                roots: w.outerlab_roots_wire.iter().map(Vec::len).sum(),
                tile_evals: w.tile_evals.len() * 40,
                outerlab: w.outerlab_proofs_wire.iter().map(Vec::len).sum(),
            };
            aggregate.add(&row);
            projections.push((rec.layer_name.clone(), row));
        }
        let v = &bundle.vrf_sample;
        Self {
            header: 8
                + 2
                + 4
                + bundle.model_name.len()
                + 32
                + 4
                + bundle.domain.len()
                + 8
                + 2 * 32
                + 4 * 4
                + 4,
            links: 4 + bundle
                .layer_links
                .iter()
                .map(|link| match link {
                    StapledLayerLink::DirectChain => 1,
                    StapledLayerLink::UnprovedTransition { .. } => 65,
                })
                .sum::<usize>(),
            // The bundle additionally carries server_commit, three words
            // and the sibling count for each included Merkle path.
            sampling: v.proof_bytes()
                + 32
                + 3 * 8
                + 4
                + 4 * usize::from(v.boundary_opening.is_some()),
            rounding: 1 + usize::from(bundle.ziv_cert.is_some()) * (5 * 8 + 5 * 32),
            projections,
            aggregate,
        }
    }

    /// Inspect a saved compact message. A well-formed encoding alone
    /// establishes no proof validity or right to payment.
    pub fn from_wire(bytes: Vec<u8>) -> Result<Self, StapledBundleError> {
        let n = bytes.len();
        let census = Self::measure(&StapledInferenceBundle::decode_replay_bytes(bytes)?);
        if census.wire_bytes() != n {
            return Err(StapledBundleError::MalformedWire(
                "replay census mismatch".into(),
            ));
        }
        Ok(census)
    }

    pub fn wire_bytes(&self) -> usize {
        self.header + self.links + self.sampling + self.rounding + self.aggregate.wire_bytes()
    }

    pub fn raw_wire_bytes(&self) -> usize {
        self.wire_bytes() - self.aggregate.packed_y + self.aggregate.raw_y
    }

    /// Signed because high-entropy blocks may expand under bit packing.
    pub fn saved_bytes(&self) -> i128 {
        self.raw_wire_bytes() as i128 - self.wire_bytes() as i128
    }

    pub fn report(&self) -> String {
        let mut text =
            format!(
            "DRGRPLY2 wire={} DRGRPLY1={} saved={} header={} links={} sampling={} rounding={}\n",
            self.wire_bytes(), self.raw_wire_bytes(), self.saved_bytes(),
            self.header, self.links, self.sampling, self.rounding,
        );
        text.push_str("projection\twire\traw_y\tpacked_y\tmatmul\tscales\troots\ttile_evals\touterlab\tframing\n");
        let mut write_row = |name: &str, r: &ProjectionBytes| {
            let _ = writeln!(
                text,
                "{name:?}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                r.wire_bytes(),
                r.raw_y,
                r.packed_y,
                r.matmul,
                r.scales,
                r.roots,
                r.tile_evals,
                r.outerlab,
                r.framing
            );
        };
        for (name, row) in &self.projections {
            write_row(name, row);
        }
        write_row("all projections", &self.aggregate);
        text
    }
}

/// Emit diagnostics only when explicitly requested. A measurement
/// discrepancy never changes the bytes sent to the verifier.
pub(super) fn encode(bundle: StapledInferenceBundle) -> Vec<u8> {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    if !*ENABLED.get_or_init(|| std::env::var_os("DREGG_INFERENCE_CENSUS").is_some()) {
        return bundle.into_replay_bytes();
    }
    let census = ReplayCensus::measure(&bundle);
    let bytes = bundle.into_replay_bytes();
    let report = if bytes.len() == census.wire_bytes() {
        census.report()
    } else {
        format!(
            "DRGRPLY2 census mismatch: encoded {} counted {}\n",
            bytes.len(),
            census.wire_bytes()
        )
    };
    let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), report.as_bytes());
    bytes
}
