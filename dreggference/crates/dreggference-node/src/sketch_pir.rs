// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Thin-client sketch provisioning over 1-server Merkle-authenticated RAA PIR.
//!
//! A client without the weights obtains fresh packed sketch probes from ONE untrusted server
//! ([`fetch_raa_sketch_via_single_server_pir`]) without revealing which records it combined. The
//! PIR proof only binds the probe images to a 32-byte `raa_sketch_root`; what binds that root to
//! the weights the chain commits is a [`RaaSketchAttestation`]: an Ed25519 statement by the
//! model's on-chain registrar (`ModelRecord.registrar`, the party that committed
//! `ModelRecord.w_mat_root`) over `(program, model, matrix, dims, matrix W root, packed layer
//! digest, raa_sketch_root)`. The matrix W root is proven against `ModelRecord.w_mat_root`
//! itself (directly, or by its `ModelManifest` inclusion path), so the registrar is trusted only
//! for the RAA database it derived from the weights it registered.
//!
//! [`fetch_pir_sketch_bank`] checks the attestation against the chain record and the server's
//! layer before any PIR query, fetches `slots` independent probe sets, and writes them as one
//! [`SketchBank`](crate::dsketch::SketchBank) MACed under the client's [`SketchMacKey`].
//!
//! Wire (`HTTP/1.1` JSON on the worker, [`RaaPirService`] behind it):
//! `GET /v1/pir/raa/layer?matrix_idx=I&packed_rows=R` returns [`RaaPirLayerWire`];
//! `POST /v1/pir/raa/query?matrix_idx=I&packed_rows=R` takes [`RaaPirQueryWire`] and returns
//! [`RaaPirAnswerWire`].

use std::path::Path;
use std::time::Duration;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::sketch_io::{
    fetch_raa_sketch_via_single_server_pir, MerkleRaaSketchDb, PackedSketchRecord, RaaProfile,
    SingleServerRaaPirHost, SingleServerRaaPirOracle,
};
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, pack_bits, unpack_bits, KskUpload, PackedStreamBatchQuery,
    PackedStreamLayerParams, PackedStreamResponse, PackedStreamServerLayer, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamReinsPireProfile, Q_STREAM, STREAM_Q_BITS,
};
use dark_pouw::xof::{Digest, SeedSource};
use dreggference_wire::protocol::ModelRecord;
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::binwire::StagePackedKskBin;
use crate::dsketch::{DsketchError, DsketchWriter, SketchMacKey, SketchProvenance, WeightBinding};

/// Domain of the registrar's RAA sketch-root statement.
pub const RAA_ATTESTATION_DOMAIN: &[u8; 8] = b"DRGRAA01";
/// Packing of the PIR record matrix the worker serves.
pub const RAA_PIR_PACKED_ROWS: usize = 4;
const RAA_PIR_SEED_CONTEXT: &str = "dreggference RAA PIR record-matrix seed v1";
const LAYER_WIRE_MAGIC: &[u8; 8] = b"DRGPLP01";
const MASK_WIRE_MAGIC: &[u8; 8] = b"DRGMSK01";
const PIR_HTTP_TIMEOUT: Duration = Duration::from_secs(300);

#[derive(Debug, Error)]
pub enum SketchPirError {
    #[error("RAA attestation: {0}")]
    Attestation(String),
    #[error("RAA PIR wire: {0}")]
    Wire(String),
    #[error("RAA PIR: {0:?}")]
    Stream(dark_pouw::stream_reinspire::StreamError),
    #[error("RAA PIR sketch cache: {0}")]
    Dsketch(#[from] DsketchError),
    #[error("RAA PIR transport: {0}")]
    Http(String),
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Result<Vec<u8>, SketchPirError> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if s.len() % 2 != 0 {
        return Err(SketchPirError::Wire("odd-length hex".into()));
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| SketchPirError::Wire("bad hex".into())))
        .collect()
}

fn unhex32(s: &str) -> Result<[u8; 32], SketchPirError> {
    unhex(s)?.try_into().map_err(|_| SketchPirError::Wire("expected 32 bytes".into()))
}

// ---------------------------------------------------------------------------------------------
// Public packed-layer and mask codecs
// ---------------------------------------------------------------------------------------------

fn profile_tag(p: &StreamParams) -> u8 {
    match p.profile().filter(|_| p.is_production()) {
        Some(profile) => 1 + StreamReinsPireProfile::ALL.iter().position(|q| *q == profile).expect("listed") as u8,
        None => 0,
    }
}

/// Canonical bytes of a packed public layer record. Every field is public; the receiver re-derives
/// the packed geometry and range-checks the record, and a registrar-signed digest pins it.
pub fn encode_packed_layer(plp: &PackedStreamLayerParams) -> Vec<u8> {
    let b = &plp.base;
    let mut o = Vec::with_capacity(256);
    o.extend_from_slice(LAYER_WIRE_MAGIC);
    o.push(profile_tag(&b.params));
    for v in [b.params.n as u64, u64::from(b.params.q_bits), u64::from(b.params.z_bits), b.params.ell as u64] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&b.seed);
    for v in [b.layer, b.k as u64, b.n_cols as u64, u64::from(b.delta_bits), b.msg_abs_max as u64] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    for v in [b.col_l1_max, b.col_l2sq_max, b.max_rows as u64] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&b.w_digest);
    o.extend_from_slice(&b.mask_digest);
    o.extend_from_slice(&b.noise_bound.to_le_bytes());
    o.extend_from_slice(&(plp.packed_rows as u64).to_le_bytes());
    o.extend_from_slice(&(plp.block_cols as u64).to_le_bytes());
    o
}

struct WireReader<'a>(&'a [u8]);

impl<'a> WireReader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], SketchPirError> {
        if self.0.len() < n {
            return Err(SketchPirError::Wire("packed layer: truncated".into()));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }

    fn u64(&mut self) -> Result<u64, SketchPirError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().expect("8 bytes")))
    }

    fn arr32(&mut self) -> Result<[u8; 32], SketchPirError> {
        Ok(self.take(32)?.try_into().expect("32 bytes"))
    }
}

/// Inverse of [`encode_packed_layer`]. A record on a test ring (no production profile) decodes
/// only with `allow_test_ring`.
pub fn decode_packed_layer(bytes: &[u8], allow_test_ring: bool) -> Result<PackedStreamLayerParams, SketchPirError> {
    let bad = |why: &str| SketchPirError::Wire(format!("packed layer: {why}"));
    let mut r = WireReader(bytes);
    if r.take(8)? != LAYER_WIRE_MAGIC {
        return Err(bad("magic"));
    }
    let tag = r.take(1)?[0];
    let shape = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
    let params = match tag {
        0 if allow_test_ring && shape[0].is_power_of_two() && (4..=1 << 16).contains(&shape[0]) => {
            StreamParams::insecure_test(shape[0] as usize)
        }
        t if (1..=StreamReinsPireProfile::ALL.len() as u8).contains(&t) => StreamReinsPireProfile::ALL[t as usize - 1].params(),
        _ => return Err(bad("unknown or test-ring profile")),
    };
    if [params.n as u64, u64::from(params.q_bits), u64::from(params.z_bits), params.ell as u64] != shape {
        return Err(bad("ring parameters differ from their profile"));
    }
    let seed = r.arr32()?;
    let mut f = [0u64; 8];
    for v in &mut f {
        *v = r.u64()?;
    }
    let w_digest = r.arr32()?;
    let mask_digest = r.arr32()?;
    let g = [r.u64()?, r.u64()?, r.u64()?];
    if !r.0.is_empty() {
        return Err(bad("trailing bytes"));
    }
    let small = |v: u64| usize::try_from(v).ok().filter(|&v| v <= 1 << 24).ok_or_else(|| bad("field out of range"));
    let base = StreamLayerParams {
        params,
        seed,
        layer: f[0],
        k: small(f[1])?,
        n_cols: small(f[2])?,
        delta_bits: u32::try_from(f[3]).map_err(|_| bad("delta_bits"))?,
        msg_abs_max: f[4] as i64,
        col_l1_max: f[5],
        col_l2sq_max: f[6],
        max_rows: small(f[7])?,
        w_digest,
        mask_digest,
        noise_bound: g[0],
    };
    let (packed_rows, block_cols) = (small(g[1])?, small(g[2])?);
    if packed_rows == 0
        || block_cols == 0
        || packed_rows.checked_mul(block_cols).is_none_or(|v| v > params.n)
        || base.max_rows != packed_rows
        || base.k == 0
        || base.n_cols == 0
    {
        return Err(bad("packed geometry"));
    }
    let plp = PackedStreamLayerParams {
        base,
        packed_rows,
        block_cols,
        k_tiles: base.k.div_ceil(block_cols),
        out_blocks: (packed_rows * base.n_cols).div_ceil(params.n),
    };
    plp.check_ranges().map_err(|_| bad("out of range"))?;
    Ok(plp)
}

/// Canonical bytes of a public mask: `magic | blocks u32 | ring_n u32 | pack58(a1 || a2)`.
pub fn encode_mask(mask: &StreamMaskPublic) -> Vec<u8> {
    let n = mask.a1.first().map_or(0, Vec::len);
    let flat: Vec<u64> = mask.a1.iter().chain(&mask.a2).flatten().copied().collect();
    let mut o = Vec::with_capacity(16 + flat.len() * 8);
    o.extend_from_slice(MASK_WIRE_MAGIC);
    o.extend_from_slice(&(mask.a1.len() as u32).to_le_bytes());
    o.extend_from_slice(&(n as u32).to_le_bytes());
    o.extend_from_slice(&pack_bits(&flat, STREAM_Q_BITS));
    o
}

/// Inverse of [`encode_mask`] for a layer with `blocks` output blocks on a ring of size `n`.
pub fn decode_mask(bytes: &[u8], n: usize, blocks: usize) -> Result<StreamMaskPublic, SketchPirError> {
    let bad = || SketchPirError::Wire("public mask".into());
    if bytes.len() < 16 || &bytes[..8] != MASK_WIRE_MAGIC {
        return Err(bad());
    }
    let got_blocks = u32::from_le_bytes(bytes[8..12].try_into().expect("4 bytes")) as usize;
    let got_n = u32::from_le_bytes(bytes[12..16].try_into().expect("4 bytes")) as usize;
    if got_blocks != blocks || got_n != n {
        return Err(bad());
    }
    let count = 2 * blocks * n;
    let flat = unpack_bits(&bytes[16..], STREAM_Q_BITS, count).ok_or_else(bad)?;
    if flat.iter().any(|&v| v >= Q_STREAM) {
        return Err(bad());
    }
    let mut polys = flat.chunks_exact(n).map(<[u64]>::to_vec);
    let a1 = polys.by_ref().take(blocks).collect();
    let a2 = polys.collect();
    let mask = StreamMaskPublic { a1, a2 };
    if !mask.is_canonical(n, blocks) {
        return Err(bad());
    }
    Ok(mask)
}

// ---------------------------------------------------------------------------------------------
// Registrar attestation of the RAA sketch root
// ---------------------------------------------------------------------------------------------

/// The registrar's statement that `raa_root` is the RAA probe-image database of matrix
/// `matrix_idx` of model `model_id` under packed layer `plp_digest`, whose weights have the
/// `Dispute58` root `matrix_w_root`. `manifest_path` (unsigned: it is checked against the chain)
/// proves `matrix_w_root` under a multi-matrix model's `w_mat_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaaSketchAttestation {
    pub program_id: [u8; 32],
    pub model_id: u64,
    pub matrix_idx: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub matrix_w_root: [u8; 32],
    pub plp_digest: Digest,
    pub raa_root: Digest,
    pub manifest_path: Vec<[u8; 32]>,
    pub signature: [u8; 64],
}

/// File form of a [`RaaSketchAttestation`] (`--pir-attestation FILE`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RaaSketchAttestationJson {
    pub program_id_hex: String,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub matrix_w_root_hex: String,
    pub plp_digest_hex: String,
    pub raa_root_hex: String,
    #[serde(default)]
    pub manifest_path_hex: Vec<String>,
    pub registrar_sig_hex: String,
}

impl RaaSketchAttestation {
    #[allow(clippy::too_many_arguments)]
    fn message(
        program_id: &[u8; 32],
        model_id: u64,
        matrix_idx: u32,
        dim_k: u32,
        dim_n: u32,
        matrix_w_root: &[u8; 32],
        plp_digest: &Digest,
        raa_root: &Digest,
    ) -> Vec<u8> {
        let mut m = Vec::with_capacity(8 + 32 + 8 + 12 + 96);
        m.extend_from_slice(RAA_ATTESTATION_DOMAIN);
        m.extend_from_slice(program_id);
        m.extend_from_slice(&model_id.to_le_bytes());
        m.extend_from_slice(&matrix_idx.to_le_bytes());
        m.extend_from_slice(&dim_k.to_le_bytes());
        m.extend_from_slice(&dim_n.to_le_bytes());
        m.extend_from_slice(matrix_w_root);
        m.extend_from_slice(plp_digest);
        m.extend_from_slice(raa_root);
        m
    }

    /// Registrar side: sign the RAA root it derived ([`raa_sketch_root`]) from the weights whose
    /// `Dispute58` root it registered.
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        registrar: &SigningKey,
        program_id: [u8; 32],
        model_id: u64,
        matrix_idx: u32,
        plp: &PackedStreamLayerParams,
        matrix_w_root: [u8; 32],
        raa_root: Digest,
        manifest_path: Vec<[u8; 32]>,
    ) -> Self {
        let (dim_k, dim_n) = (plp.base.k as u32, plp.base.n_cols as u32);
        let plp_digest = plp.digest();
        let msg = Self::message(&program_id, model_id, matrix_idx, dim_k, dim_n, &matrix_w_root, &plp_digest, &raa_root);
        let signature = registrar.sign(&msg).to_bytes();
        Self { program_id, model_id, matrix_idx, dim_k, dim_n, matrix_w_root, plp_digest, raa_root, manifest_path, signature }
    }

    /// Check the statement against the chain and the server's public layer, returning the
    /// [`WeightBinding`] a cache of its sketches carries. Refuses: another program or model, a
    /// signature not by `record.registrar`, a layer or RAA root other than the signed ones, a
    /// layer whose dimensions differ, and a matrix W root that is not `record.w_mat_root` (or not
    /// in its `ModelManifest`).
    pub fn verify(
        &self,
        program_id: &[u8; 32],
        record: &ModelRecord,
        plp: &PackedStreamLayerParams,
        raa_root: &Digest,
    ) -> Result<WeightBinding, SketchPirError> {
        let refuse = |why: &str| Err(SketchPirError::Attestation(why.into()));
        if &self.program_id != program_id || self.model_id != record.model_id {
            return refuse("attestation is for another program or model");
        }
        let registrar = VerifyingKey::from_bytes(&record.registrar)
            .map_err(|_| SketchPirError::Attestation("on-chain registrar is not an Ed25519 key".into()))?;
        let msg = Self::message(
            &self.program_id,
            self.model_id,
            self.matrix_idx,
            self.dim_k,
            self.dim_n,
            &self.matrix_w_root,
            &self.plp_digest,
            &self.raa_root,
        );
        if registrar.verify_strict(&msg, &Signature::from_bytes(&self.signature)).is_err() {
            return refuse("not signed by the model's on-chain registrar");
        }
        if plp.digest() != self.plp_digest || plp.base.k != self.dim_k as usize || plp.base.n_cols != self.dim_n as usize {
            return refuse("server's packed layer is not the attested one");
        }
        if raa_root != &self.raa_root {
            return refuse("server's RAA root is not the attested one");
        }
        let binding = WeightBinding {
            matrix_idx: self.matrix_idx,
            dim_k: self.dim_k,
            dim_n: self.dim_n,
            w_digest: plp.base.w_digest,
            w_mat_root: Some(self.matrix_w_root),
            manifest_path: self.manifest_path.clone(),
        };
        SketchProvenance { crs: plp.base.seed, bindings: vec![(String::from("attested"), binding.clone())] }
            .check_model_record(record)
            .map_err(|e| SketchPirError::Attestation(e.to_string()))?;
        Ok(binding)
    }

    pub fn to_json(&self) -> RaaSketchAttestationJson {
        RaaSketchAttestationJson {
            program_id_hex: hex(&self.program_id),
            model_id: self.model_id,
            matrix_idx: self.matrix_idx,
            dim_k: self.dim_k,
            dim_n: self.dim_n,
            matrix_w_root_hex: hex(&self.matrix_w_root),
            plp_digest_hex: hex(&self.plp_digest),
            raa_root_hex: hex(&self.raa_root),
            manifest_path_hex: self.manifest_path.iter().map(|s| hex(s)).collect(),
            registrar_sig_hex: hex(&self.signature),
        }
    }

    pub fn from_json(j: &RaaSketchAttestationJson) -> Result<Self, SketchPirError> {
        Ok(Self {
            program_id: unhex32(&j.program_id_hex)?,
            model_id: j.model_id,
            matrix_idx: j.matrix_idx,
            dim_k: j.dim_k,
            dim_n: j.dim_n,
            matrix_w_root: unhex32(&j.matrix_w_root_hex)?,
            plp_digest: unhex32(&j.plp_digest_hex)?,
            raa_root: unhex32(&j.raa_root_hex)?,
            manifest_path: j.manifest_path_hex.iter().map(|s| unhex32(s)).collect::<Result<_, _>>()?,
            signature: unhex(&j.registrar_sig_hex)?
                .try_into()
                .map_err(|_| SketchPirError::Wire("signature must be 64 bytes".into()))?,
        })
    }

    pub fn load(path: &Path) -> Result<Self, SketchPirError> {
        let raw = std::fs::read(path).map_err(|e| SketchPirError::Wire(format!("{}: {e}", path.display())))?;
        let j: RaaSketchAttestationJson =
            serde_json::from_slice(&raw).map_err(|e| SketchPirError::Wire(format!("{}: {e}", path.display())))?;
        Self::from_json(&j)
    }
}

/// The RAA sketch root of `(plp, w)`: what a registrar holding the weights attests.
pub fn raa_sketch_root(plp: &PackedStreamLayerParams, w: &IntWeight) -> Result<Digest, SketchPirError> {
    MerkleRaaSketchDb::build_public(plp, w).map(|db| db.root()).map_err(SketchPirError::Stream)
}

// ---------------------------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------------------------

/// `GET /v1/pir/raa/layer` reply: the target packed layer and mask, the RAA root, and the PIR
/// record matrix's layer and mask.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RaaPirLayerWire {
    pub target_layer_hex: String,
    pub target_mask_hex: String,
    pub raa_root_hex: String,
    pub pir_layer_hex: String,
    pub pir_mask_hex: String,
}

/// `POST /v1/pir/raa/query` body: one packed PIR query and its single-use key-switch upload.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RaaPirQueryWire {
    pub query_hex: String,
    pub ksk_hex: String,
}

/// `POST /v1/pir/raa/query` reply.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RaaPirAnswerWire {
    pub response_hex: String,
}

/// One matrix's RAA PIR database as a worker serves it: the target layer `(plp, mask)` the
/// sketches are for, the RAA root, and the 1-server PIR host over the Merkle-authenticated
/// records.
pub struct RaaPirService {
    pub target_layer: PackedStreamLayerParams,
    pub target_mask: StreamMaskPublic,
    pub raa_root: Digest,
    pub host: SingleServerRaaPirHost,
}

impl RaaPirService {
    /// Build matrix `layer`'s packed layer at `packed_rows` from its integer weight, its RAA
    /// database, and a PIR host over the records (same ring as the target layer).
    pub fn build(
        params: &StreamParams,
        crs: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
    ) -> Result<Self, SketchPirError> {
        let bc = default_packed_block_cols(params.n, w.k, packed_rows)
            .ok_or_else(|| SketchPirError::Wire("no packed geometry for this matrix".into()))?;
        let (srv, target_mask) =
            PackedStreamServerLayer::setup(params, crs, layer, w, packed_rows, bc).map_err(SketchPirError::Stream)?;
        let target_layer = srv.public;
        let db = MerkleRaaSketchDb::build_public(&target_layer, w).map_err(SketchPirError::Stream)?;
        let pir_seed = blake3::derive_key(RAA_PIR_SEED_CONTEXT, &target_layer.digest());
        let host = db
            .build_single_server_pir_host(params, &pir_seed, layer, RAA_PIR_PACKED_ROWS)
            .map_err(SketchPirError::Stream)?;
        Ok(Self { target_layer, target_mask, raa_root: db.root(), host })
    }

    pub fn layer_wire(&self) -> RaaPirLayerWire {
        let (pir_layer, pir_mask) = self.host.pir_layer();
        RaaPirLayerWire {
            target_layer_hex: hex(&encode_packed_layer(&self.target_layer)),
            target_mask_hex: hex(&encode_mask(&self.target_mask)),
            raa_root_hex: hex(&self.raa_root),
            pir_layer_hex: hex(&encode_packed_layer(pir_layer)),
            pir_mask_hex: hex(&encode_mask(pir_mask)),
        }
    }

    pub fn answer_wire(&self, req: &RaaPirQueryWire) -> Result<RaaPirAnswerWire, SketchPirError> {
        let query = PackedStreamBatchQuery::from_bytes(&unhex(&req.query_hex)?)
            .ok_or_else(|| SketchPirError::Wire("malformed PIR query".into()))?;
        let ksk = StagePackedKskBin::decode(&unhex(&req.ksk_hex)?)
            .map_err(|e| SketchPirError::Wire(e.to_string()))?
            .upload;
        let resp = self
            .host
            .answer_pir_query(&query, &ksk)
            .ok_or_else(|| SketchPirError::Wire("PIR query does not fit the record matrix".into()))?;
        Ok(RaaPirAnswerWire { response_hex: hex(&resp.to_bytes()) })
    }
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

/// A [`SingleServerRaaPirOracle`] over a worker's `/v1/pir/raa/*` routes. The layers it reports
/// are the server's word until a [`RaaSketchAttestation`] pins the target layer and RAA root.
pub struct HttpRaaPirOracle {
    agent: ureq::Agent,
    query_url: String,
    pub target_layer: PackedStreamLayerParams,
    pub target_mask: StreamMaskPublic,
    pub raa_root: Digest,
    pir_layer: PackedStreamLayerParams,
    pir_mask: StreamMaskPublic,
}

impl HttpRaaPirOracle {
    /// Read matrix `matrix_idx`'s PIR layers at `packed_rows` from `base_url`.
    pub fn connect(base_url: &str, matrix_idx: u32, packed_rows: usize, allow_test_ring: bool) -> Result<Self, SketchPirError> {
        let agent = ureq::AgentBuilder::new().timeout(PIR_HTTP_TIMEOUT).build();
        let base = base_url.trim_end_matches('/');
        let q = format!("matrix_idx={matrix_idx}&packed_rows={packed_rows}");
        let wire: RaaPirLayerWire = agent
            .get(&format!("{base}/v1/pir/raa/layer?{q}"))
            .call()
            .map_err(|e| SketchPirError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| SketchPirError::Wire(e.to_string()))?;
        Self::from_layer_wire(agent, format!("{base}/v1/pir/raa/query?{q}"), &wire, allow_test_ring)
    }

    fn from_layer_wire(
        agent: ureq::Agent,
        query_url: String,
        wire: &RaaPirLayerWire,
        allow_test_ring: bool,
    ) -> Result<Self, SketchPirError> {
        let target_layer = decode_packed_layer(&unhex(&wire.target_layer_hex)?, allow_test_ring)?;
        let target_mask = decode_mask(&unhex(&wire.target_mask_hex)?, target_layer.base.params.n, target_layer.out_blocks)?;
        let pir_layer = decode_packed_layer(&unhex(&wire.pir_layer_hex)?, allow_test_ring)?;
        let pir_mask = decode_mask(&unhex(&wire.pir_mask_hex)?, pir_layer.base.params.n, pir_layer.out_blocks)?;
        Ok(Self { agent, query_url, target_layer, target_mask, raa_root: unhex32(&wire.raa_root_hex)?, pir_layer, pir_mask })
    }
}

impl SingleServerRaaPirOracle for HttpRaaPirOracle {
    fn pir_layer(&self) -> (&PackedStreamLayerParams, &StreamMaskPublic) {
        (&self.pir_layer, &self.pir_mask)
    }

    fn answer_pir_query(&self, query: &PackedStreamBatchQuery, ksk: &KskUpload) -> Option<PackedStreamResponse> {
        let ksk_bytes = StagePackedKskBin::encode("raa-pir", query.packed_rows as u32, self.pir_layer.block_cols as u32, ksk).ok()?;
        let body = RaaPirQueryWire { query_hex: hex(&query.to_bytes()), ksk_hex: hex(&ksk_bytes) };
        let answer: RaaPirAnswerWire = self.agent.post(&self.query_url).send_json(body).ok()?.into_json().ok()?;
        PackedStreamResponse::from_bytes(&unhex(&answer.response_hex).ok()?)
    }
}

/// Everything a thin client checks a PIR-fetched bank against before the first PIR query.
pub struct PirSketchExpectation<'a> {
    pub program_id: [u8; 32],
    pub model: &'a ModelRecord,
    /// The derived epoch CRS (`--cluster-genesis` / `--crs-epoch`) the target layer must use.
    pub crs: Digest,
    pub attestation: &'a RaaSketchAttestation,
}

/// Verify the attestation against the chain record and the server's target layer and RAA root,
/// then fetch `slots` independent probe sets over 1-server PIR (production rings and the
/// profile's [`RaaProfile`] floor only) and write them to `out` as one sketch bank named
/// `entry_name`, MACed under `key` and bound to the attested weight commitment. Returns the bank
/// file size.
pub fn fetch_pir_sketch_bank(
    out: &Path,
    key: &SketchMacKey,
    entry_name: &str,
    oracle: &HttpRaaPirOracle,
    expect: &PirSketchExpectation<'_>,
    slots: usize,
    entropy: &SeedSource,
) -> Result<u64, SketchPirError> {
    let plp = &oracle.target_layer;
    if plp.base.seed != expect.crs {
        return Err(SketchPirError::Attestation(
            "server's layer is under another CRS seed (cluster genesis / CRS epoch)".into(),
        ));
    }
    let binding = expect.attestation.verify(&expect.program_id, expect.model, plp, &oracle.raa_root)?;
    let floor = RaaProfile::for_params(&plp.base.params)
        .ok_or_else(|| SketchPirError::Attestation("RAA PIR runs on production rings only".into()))?;
    let mut records = Vec::with_capacity(slots);
    for _ in 0..slots {
        let sketch = fetch_raa_sketch_via_single_server_pir(plp, &oracle.raa_root, floor.tau_probes, floor.t_sparse, oracle, entropy)
            .map_err(SketchPirError::Stream)?;
        records.push(
            PackedSketchRecord::new(*plp, oracle.target_mask.clone(), sketch)
                .map_err(|e| SketchPirError::Wire(format!("fetched sketch does not form a record: {e:?}")))?,
        );
    }
    let mut writer = DsketchWriter::create(out, key, &expect.crs)?;
    writer.append_packed_sketch_bank(entry_name, &records, binding)?;
    let size = writer.finish()?;
    // The bank as written must pass the same chain binding a later load applies.
    crate::dsketch::DsketchReader::open(out, key)?.provenance().check_model_record(expect.model)?;
    Ok(size)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::stream_reinspire::PackedDirectStreamSketch;
    use dreggference_wire::receipt::{manifest_tree, sha256, ManifestEntry};

    const CRS: [u8; 32] = [0x2E; 32];

    fn weight(k: usize, n: usize, seed: u64) -> IntWeight {
        let mut s = seed;
        let w = (0..k * n)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (((s >> 33) % 15) as i64 - 7) as i8
            })
            .collect();
        IntWeight::from_integers(k, n, w).unwrap()
    }

    fn layer(seed: u64) -> (PackedStreamLayerParams, StreamMaskPublic, IntWeight) {
        let p = StreamParams::insecure_test(64);
        let w = weight(32, 24, seed);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 2, &w, 2, 32).unwrap();
        (srv.public, mask, w)
    }

    #[test]
    fn packed_layer_and_mask_codecs_round_trip_and_refuse_tampering() {
        let (plp, mask, w) = layer(0x11);
        let bytes = encode_packed_layer(&plp);
        assert!(decode_packed_layer(&bytes, true).unwrap() == plp);
        assert!(decode_packed_layer(&bytes, false).is_err(), "a test ring needs explicit opt-in");
        let mut bad = bytes.clone();
        bad[bytes.len() - 1] ^= 0x7F;
        assert!(decode_packed_layer(&bad, true).is_err(), "block_cols past the ring");
        assert!(decode_packed_layer(&bytes[..bytes.len() - 1], true).is_err());
        let mb = encode_mask(&mask);
        assert!(decode_mask(&mb, plp.base.params.n, plp.out_blocks).unwrap() == mask);
        assert!(decode_mask(&mb, plp.base.params.n, plp.out_blocks + 1).is_err());
        // A decoded layer and mask still form a record with a real sketch (digests agree).
        let sk = PackedDirectStreamSketch::build(&plp, &w, &SeedSource::OsEntropy).unwrap();
        PackedSketchRecord::new(decode_packed_layer(&bytes, true).unwrap(), decode_mask(&mb, 64, plp.out_blocks).unwrap(), sk)
            .unwrap();
    }

    fn record(num_layers: u32, k: u32, n: u32, w_mat_root: [u8; 32], registrar: &SigningKey) -> ModelRecord {
        ModelRecord {
            model_id: 77,
            registrar: registrar.verifying_key().to_bytes(),
            ptq1_merkle_root: [3; 32],
            dim_m: 1,
            dim_k: k,
            dim_n: n,
            dim_r: 128,
            num_layers,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump: 0,
            w_mat_root,
            h_mat_root: [0; 32],
            case_a_len: 0,
            scale_mode: 1,
            scale_shift_s: 0,
        }
    }

    /// The registrar's statement binds the RAA root to the chain: every substitution a PIR server
    /// or a relabelling attacker could make is refused, before any PIR query.
    #[test]
    fn raa_attestation_binds_raa_root_and_layer_to_onchain_w_mat_root() {
        let (plp, _, _) = layer(0x21);
        let (other_plp, _, _) = layer(0x22);
        let registrar = SigningKey::from_bytes(&[0x41; 32]);
        let program = [0x50; 32];
        let (w_root, raa_root) = ([0xA1; 32], [0xB2; 32]);
        let (k, n) = (plp.base.k as u32, plp.base.n_cols as u32);
        let rec = record(1, k, n, w_root, &registrar);
        let att = RaaSketchAttestation::sign(&registrar, program, 77, 0, &plp, w_root, raa_root, Vec::new());
        let binding = att.verify(&program, &rec, &plp, &raa_root).unwrap();
        assert_eq!((binding.w_mat_root, binding.w_digest), (Some(w_root), plp.base.w_digest));
        // JSON round trip.
        assert_eq!(RaaSketchAttestation::from_json(&att.to_json()).unwrap(), att);

        assert!(att.verify(&[0x51; 32], &rec, &plp, &raa_root).is_err(), "other program");
        assert!(att.verify(&program, &rec, &other_plp, &raa_root).is_err(), "other layer");
        assert!(att.verify(&program, &rec, &plp, &[0xB3; 32]).is_err(), "other RAA root");
        let mut moved = rec;
        moved.w_mat_root = [0xA2; 32];
        assert!(att.verify(&program, &moved, &plp, &raa_root).is_err(), "other weights on chain");
        let mut other_model = rec;
        other_model.model_id = 78;
        assert!(att.verify(&program, &other_model, &plp, &raa_root).is_err());
        let impostor = SigningKey::from_bytes(&[0x42; 32]);
        let forged = RaaSketchAttestation::sign(&impostor, program, 77, 0, &plp, w_root, raa_root, Vec::new());
        assert!(forged.verify(&program, &rec, &plp, &raa_root).is_err(), "not the registrar");
        let mut flipped = att.clone();
        flipped.raa_root[0] ^= 1;
        assert!(flipped.verify(&program, &rec, &plp, &flipped.raa_root.clone()).is_err(), "signature covers the root");

        // Matrix 1 of a three-matrix model: proven by its ModelManifest path, not by the signature.
        let entries: Vec<ManifestEntry> = (0..3u32)
            .map(|i| ManifestEntry { matrix_idx: i, dim_k: k, dim_n: n, matrix_ptq1_root: if i == 1 { w_root } else { [i as u8; 32] } })
            .collect();
        let (mroot, path) = manifest_tree(sha256, &entries, 1).unwrap();
        let rec3 = record(3, 0, 0, mroot, &registrar);
        let att1 = RaaSketchAttestation::sign(&registrar, program, 77, 1, &plp, w_root, raa_root, path.clone());
        att1.verify(&program, &rec3, &plp, &raa_root).unwrap();
        let mut bad_path = att1.clone();
        bad_path.manifest_path[0][0] ^= 1;
        assert!(bad_path.verify(&program, &rec3, &plp, &raa_root).is_err());
        let wrong_idx = RaaSketchAttestation::sign(&registrar, program, 77, 2, &plp, w_root, raa_root, path);
        assert!(wrong_idx.verify(&program, &rec3, &plp, &raa_root).is_err());
    }

    /// The service's wire answers are exactly the in-process host's answers.
    #[test]
    fn raa_pir_service_wire_round_trips_through_the_oracle_codec() {
        let p = StreamParams::insecure_test(64);
        let w = weight(32, 16, 0x31);
        let svc = RaaPirService::build(&p, &CRS, 5, &w, 1).unwrap();
        let wire = svc.layer_wire();
        let oracle = HttpRaaPirOracle::from_layer_wire(ureq::agent(), String::new(), &wire, true).unwrap();
        assert!(oracle.target_layer == svc.target_layer && oracle.target_mask == svc.target_mask);
        assert_eq!(oracle.raa_root, svc.raa_root);
        let (pir_plp, pir_mask) = svc.host.pir_layer();
        assert!(oracle.pir_layer().0 == pir_plp && oracle.pir_layer().1 == pir_mask);
        assert!(HttpRaaPirOracle::from_layer_wire(ureq::agent(), String::new(), &wire, false).is_err());

        let session = dark_pouw::stream_reinspire::StreamSession::new_single(&pir_plp.base.params, &pir_plp.base.seed, &SeedSource::OsEntropy).unwrap();
        let mut x = vec![0i8; pir_plp.base.k];
        x[3] = 1;
        let (query, _pending) = session.query_packed_rows(pir_plp, &x, 1).unwrap();
        let ksk = session.upload()[0].clone();
        let req = RaaPirQueryWire {
            query_hex: hex(&query.to_bytes()),
            ksk_hex: hex(&StagePackedKskBin::encode("raa-pir", 1, pir_plp.block_cols as u32, &ksk).unwrap()),
        };
        let direct = svc.host.answer_pir_query(&query, &ksk).unwrap();
        let via_wire = PackedStreamResponse::from_bytes(&unhex(&svc.answer_wire(&req).unwrap().response_hex).unwrap()).unwrap();
        assert_eq!(via_wire.to_bytes(), direct.to_bytes());
    }
}
