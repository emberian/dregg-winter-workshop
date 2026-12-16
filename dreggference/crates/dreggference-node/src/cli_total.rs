// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Command line for confidential Ternary Bonsai 2.5 inference (`bonsai-infer`, `bonsai-reference`).

use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;

use dark_pouw::xof::SeedSource;
use dregg_id::ed448::Ed448SigningKey;
use dregg_onion::blind_stream::{
    decode_public_key, BlindRoute, BLIND_PUBLIC_KEY_LEN,
};
use dregg_onion::hornet::WorkerPublicKey;
use ed25519_dalek::SigningKey;
use rand_core::{OsRng, RngCore};

use dreggference_wire::tab_voucher::DEFAULT_MAX_STEP_TICKS;

use crate::bonsai_engine::{
    cosine_f32, dpw_worker_pubkey_from_env, generate_greedy, generate_greedy_verifiable,
    parse_dpw_worker_pubkey_hex, VerifiableTokenMode, VerifiableTokenProof,
    BonsaiGenerationResult, BonsaiGgufModel, BonsaiProjStats, BonsaiProjectionBackend,
    BonsaiRunConfig, BonsaiStepReport, ClearFp32Backend, GrieflessBonsaiBackend,
    InProcessStreamReinsPireBackend, PendingWorkerEd448Evidence, StreamDisputeConfig,
    TcpDarkPouwStreamWorker, TcpDarkPouwWorkerBackend, WorkerEd448AuthConfig,
};
use crate::chain::load_keypair_file;
use crate::channel::{hex_decode_fixed, hex_encode, PqTabPayer, MAX_TAB_SYNC_LEASE_TICKS};
use crate::dpw_packed_gpu::{
    DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedQAuthConfig, DpwPackedTabPayer,
    DEFAULT_TAB_SYNC_LEASE_TICKS,
};
use crate::dsketch::{
    build_dsketch_bank_from_gguf, build_dsketch_from_gguf, validate_dsketch_bank_from_gguf,
    validate_dsketch_from_gguf, DsketchBuildSpec, SketchMacKey, DEFAULT_SKETCH_BANK_SLOTS,
    SKETCH_BANK_MAX_SLOTS,
};
use crate::gguf_import::ScaleQuantMode;
use crate::inference::{InferenceError, SecurityTier};
use crate::mtp_conveyor::{
    generate_speculative_blk64, MtpConveyorConfig, MtpConveyorStats, VerifyMode,
    MAX_SPECULATIVE_TOKENS,
};
use crate::row_bucket::RowBucket;
use crate::slot_clock::SlotClock;
use crate::stream_failover::FailoverConfig;

mod packed_tab;
pub mod packed_audit;

pub const USAGE: &str = r#"
CONFIDENTIAL TERNARY BONSAI 2.5 (PTQ1_0 GGUF, ChunkBuf W=32 GDN + GQA + blk.64 MTP):
  bonsai-infer           --gguf FILE --worker HOST:PORT --worker-pubkey HEX114
                         [--standby-worker HOST:PORT --standby-worker-pubkey HEX114
                          (--standby-worker-operator PUBKEY | --standby-mldsa44-pin HEX64)]...
                         [--failover-deadline-ms N] [--failover-hedge-ms N]
                         [--pin-manifest-root HEX] [--tokens ID1,ID2,...] [--max-new 8]
                         [--security 80|128] [--chunk-w 8|16|32] [--act-bits 8|10]
                         [--cluster-genesis HEX64 [--crs-epoch N]]
                         [--packed-gpu 1|2|4|8 [--mtp T] [--no-barrier-multi]
                          [--blind-tunnel INGRESS_ADDR,INGRESS_PK_HEX,EGRESS_ADDR,EGRESS_PK_HEX]
                          [--dsketch FILE | --dsketch-cache FILE | --sketch-bank FILE [--sketch-bank-slots N]]
                          [--sketch-keyfile FILE]
                          [--worker-operator PUBKEY | --mldsa44-pin HEX64]
                          [--tab-session FILE [--tab-fee N] [--tab-sync-lease T]
                          [--tab-window TICKS MS] [--tab-voucher-out FILE]]]
                         [--stream-lm-head | --local-cpu-lm-head] [--verify-fp32 | --verifiable-token]
                         [--dispute-keypair KP [--channel HEX] [--model-id N] [--min-slot N]
                          [--fee N] [--dispute-evidence-out FILE]
                          [--drive-dispute-court PUBKEY --challenger-keypair KP]]
                         [--in-process-dev [--prove=stapled] [--bsgs]]
                         Run end-to-end confidential StreamReinsPIRe Bonsai 2.5 inference over DPW1 TCP
                         to a pinned remote Ed448 worker (requires --worker + 114-hex --worker-pubkey or
                         DPW_WORKER_PUBKEY by default; pass --in-process-dev explicitly for local
                         in-process development). Repeat --standby-worker + --standby-worker-pubkey to
                         enable GrieflessStreamWorkerPool failover across warm standbys with automatic
                         evidence outbox. Pass --dispute-keypair to sign Ed448 DRGCHN/QAUTH/v1
                         authorizations (291 B), verify Ed448 DRGCHN/SRCPT/v2 WorkerStreamReceipts
                         (4,135 B), and optionally save rejected answers with --dispute-evidence-out.
                         Direct and standby runs export summaries. Packed DRGPKEV1 bundles support
                         local review. Opening a bonded case also requires Ed25519 client
                         authorization and deployment records. A failed sketch alone cannot assign fault.
                         With --in-process-dev, --drive-dispute-court PUBKEY --challenger-keypair KP
                         also opens each rejected projection as a bond-direct Dispute58 case over
                         JSON-RPC (ML-DSA-44 receipt job, OPEN_BOND_DISPUTE on --program-id, court
                         rounds in PUBKEY) and drives it to a verdict as the challenger.
                         Pass --packed-gpu R to run every trunk projection as an S4 multi-row packed
                         GPU query (R activation rows per ring) on one pinned worker. With
                         --tab-session FILE (written by open-tab) the worker is paid from that
                         DRGTAB01 escrow. --channel and --model-id default to the session's escrow
                         address and model. Overrides must agree, including --fee with --tab-fee.
                         Connecting may release advance credit before the first answer. Every
                         verified packed query incurs --tab-fee atomic units
                         (default: the escrow's unit price, one tick per query), each release is
                         covered by FILE before its DTIK0001 tick is sent (one write of FILE covers
                         the next --tab-sync-lease ticks, default 16, maximum 16; FILE stores the
                         exact released position separately so a crash never releases unused lease
                         ticks; 0 writes FILE on every release). --tab-window TICKS MS paces new
                         tick releases over each rolling MS interval. Reapply at every run. On
                         resume prior ticks count as recent for one interval. The run ends by
                         printing the DVCH0001 voucher for every tick released (hex, also written
                         to --tab-voucher-out) after checking it against the escrow's claim rule.
                         --mtp T (2..=8, T <= R) decodes through the blk.64 MTP speculative
                         conveyor with exact greedy verification (models with an MTP head).
                         Each projection's packed queries go out as one DPW_MSG_QUERY_PACKED_MULTI
                         barrier that also carries the ticks for the previous one (the worker
                         serves at most one unpaid barrier); --no-barrier-multi sends one query
                         and one tick per round trip. --worker-operator reads the operator's
                         OperatorNodeIdentity (--rpc-url, --program-id) and refuses a worker whose
                         HELLO ML-DSA-44 key is not the pinned one, or an operator with no pin;
                         --mldsa44-pin gives that pin directly. --blind-tunnel carries the packed
                         DPW1 byte stream through the two pinned DRGBLND1 relays to --worker; each
                         relay public key is the 2,480-hex key printed by blind-relay. --dsketch loads a prebuilt DRGSKT04
                         cache and fails closed on any GGUF weight or packed-layer mismatch;
                         --dsketch-cache validates the same file when present, otherwise stream-builds
                         and atomically persists it before registering the first packed matrix.
                         --verifiable-token decodes the whole run in the bit-exact portable mode
                         (integer ChunkBuf GDN, portable exp/ln/softplus/RoPE, canonical argmax,
                         streamed or ColMaxNorm7 LM head) and prints one commitment line per token
                         (token id, BLAKE3 digest of every layer activation, BLAKE3 digest of the
                         logits) so two runs on any machines can be compared byte for byte; it
                         refuses --mtp and --verify-fp32, whose platform math is outside that mode.
                         --sketch-bank keeps N (default 8) independent single-use probe slots per
                         matrix (built from the GGUF when absent), verifies every reply through the
                         bank and durably retires a slot a worker reply burns; it needs
                         --dispute-keypair (stream receipts). Every cache is MACed under the client
                         secret --sketch-keyfile (default: auto-created 0600 sketch-mac.key in
                         $DREGG_STATE_DIR, $XDG_STATE_HOME/dreggference or ~/.local/state/dreggference)
                         and refused under any other CRS seed (--cluster-genesis/--crs-epoch).
  bonsai-audit           --evidence FILE --pins FILE [--gguf TRUSTED_FILE]
                         Offline check of DRGPKEV1 packed captures against independent purchase pins.
                         Supply one pins JSON object per record, in order, as an array. Fields
                         worker_ed448, client_ed448 (57-byte hex), mldsa44_pin, tab (32-byte hex),
                         seq, model_id, matrix_idx, fee, min_slot, observed_slot, expiry_slot,
                         max_slot_skew, security (80 or 128), packed_rows, active_rows, k, n_cols.
                         For model replay also supply crs_seed (32-byte hex), include_mtp and
                         stream_lm_head (booleans) matching the agreed worker manifest.
                         Ed448 QAUTH and ML-DSA-44 receipts do not supply Ed25519 court authority.
                         No RPC, decryption, transfer, fraud verdict or proof of tab funding.
  bonsai-reference       --gguf FILE [--tokens ID1,ID2,...] [--max-new 8] [--mtp T]
                         Run cleartext exact FP32 Bonsai 2.5 reference inference directly on a PTQ1_0 GGUF.
"#;

pub fn handles(sub: &str) -> bool {
    matches!(sub, "bonsai-infer" | "bonsai-reference" | "bonsai-audit")
}

struct Flags(std::vec::IntoIter<String>);

impl Flags {
    fn next(&mut self) -> Option<String> {
        self.0.next()
    }
    fn value(&mut self, flag: &str) -> Result<String, String> {
        self.0.next().ok_or_else(|| format!("missing value for {flag}"))
    }
    fn parsed<T: FromStr>(&mut self, flag: &str) -> Result<T, String> {
        self.value(flag)?.parse().map_err(|_| format!("bad value for {flag}"))
    }
}

fn need<T>(v: Option<T>, flag: &str) -> Result<T, String> {
    v.ok_or_else(|| format!("missing {flag}"))
}

fn signing_key(path: &str) -> Result<SigningKey, String> {
    let kp = load_keypair_file(path.as_ref()).map_err(|e| e.to_string())?;
    Ok(SigningKey::from_bytes(&kp.to_bytes()[..32].try_into().expect("32")))
}

fn ed448_signing_key(path: &std::path::Path) -> Result<Ed448SigningKey, String> {
    let raw = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if raw.len() == 57 {
        let seed: [u8; 57] = raw.try_into().expect("57");
        return Ok(Ed448SigningKey::from_seed(seed));
    }
    if let Ok(s) = std::str::from_utf8(&raw) {
        let trimmed = s.trim();
        if let Ok(seed) = hex_decode_fixed::<57>(trimmed) {
            return Ok(Ed448SigningKey::from_seed(seed));
        }
        if let Ok(bytes) = serde_json::from_str::<Vec<u8>>(trimmed) {
            if bytes.len() == 57 || bytes.len() == 114 {
                let seed: [u8; 57] = bytes[..57].try_into().expect("57");
                return Ok(Ed448SigningKey::from_seed(seed));
            }
        }
    }
    Err(format!(
        "{}: expected 57-byte Ed448 seed (57 raw bytes, 114 hex chars, or 57/114-byte JSON array)",
        path.display()
    ))
}

pub fn run(sub: &str, rpc_url: &str, program_id: Option<&str>, args: Vec<String>) -> Result<(), String> {
    let args = Flags(args.into_iter());
    match sub {
        "bonsai-audit" => packed_audit::run(args),
        "bonsai-infer" => bonsai_infer(args, rpc_url, program_id),
        "bonsai-reference" => bonsai_reference(args),
        other => Err(format!("unknown subcommand '{other}'")),
    }
}

fn parse_token_csv(s: &str) -> Result<Vec<u32>, String> {
    s.split(',')
        .filter(|p| !p.trim().is_empty())
        .map(|p| p.trim().parse::<u32>().map_err(|_| format!("bad token id '{p}'")))
        .collect()
}

fn default_bonsai_prompt(model: &BonsaiGgufModel) -> Vec<u32> {
    model
        .lookup_exact_tokens(&["The", "Ġcapital", "Ġof", "ĠFrance", "Ġis"])
        .unwrap_or_else(|| vec![1, 2, 3, 4])
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BonsaiDisputeCliOpts {
    keypair_path: PathBuf,
    channel: Option<[u8; 32]>,
    model_id: Option<u64>,
    min_slot: u64,
    fee: Option<u64>,
    evidence_out: Option<PathBuf>,
    drive: Option<BonsaiDriveDisputeCliOpts>,
}

/// On-chain adjudication of the `Dispute58` evidence a run records (`--drive-dispute-court`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct BonsaiDriveDisputeCliOpts {
    /// Address of the `Dispute58` column-court program.
    court: String,
    challenger_keypair: PathBuf,
}

/// Payment of a `--packed-gpu` run from a `DRGTAB01` escrow session file.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BonsaiTabCliOpts {
    session: PathBuf,
    /// Atomic units owed per verified packed query (`None`: the escrow's unit price).
    fee_per_query: Option<u64>,
    /// Releases one write of the session file covers (`0`: a write per release).
    sync_lease_ticks: u32,
    window: Option<(u32, u64)>,
    voucher_out: Option<PathBuf>,
}

#[derive(Clone, Debug)]
struct BonsaiInferCliOpts {
    gguf: PathBuf,
    tokens: Option<Vec<u32>>,
    max_new: usize,
    run_cfg: BonsaiRunConfig,
    mode: BonsaiInferMode,
    dispute: Option<BonsaiDisputeCliOpts>,
    tab: Option<BonsaiTabCliOpts>,
    /// `Some(T)`: decode through the `blk.64` MTP speculative conveyor, `T` tokens per round.
    mtp_tokens: Option<usize>,
    verify_fp32: bool,
    /// `Some`: decode in the bit-exact whole-token mode and print per-token commitments.
    verifiable_token: Option<VerifiableTokenMode>,
    /// Proof mode (`--prove=stapled` attaches Four-Russians ternary sumcheck + 1-uniform VRF proofs).
    prove_mode: crate::verifiable_math::ProveMode,
    /// Use acyclic `8x4` BSGS subring Module-EpochPIR (`InProcessBsgsStreamReinsPireBackend`).
    bsgs: bool,
    mldsa44_pin: Option<MldsaPinSource>,
    barrier_multi: bool,
    dsketch: Option<PathBuf>,
    dsketch_cache: Option<PathBuf>,
    sketch_bank: Option<PathBuf>,
    sketch_bank_slots: usize,
    sketch_keyfile: Option<PathBuf>,
    blind_tunnel: Option<BlindTunnelCliOpts>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BlindTunnelCliOpts {
    ingress_addr: String,
    ingress_pk: WorkerPublicKey,
    egress_addr: String,
    egress_pk: WorkerPublicKey,
}

fn parse_blind_tunnel(value: &str) -> Result<BlindTunnelCliOpts, String> {
    let parts: Vec<_> = value.split(',').collect();
    if parts.len() != 4 || parts.iter().any(|p| p.is_empty()) {
        return Err("--blind-tunnel requires INGRESS_ADDR,INGRESS_PK_HEX,EGRESS_ADDR,EGRESS_PK_HEX".into());
    }
    let decode = |text: &str, role: &str| {
        let raw = hex_decode_fixed::<BLIND_PUBLIC_KEY_LEN>(text)
            .map_err(|e| format!("{role} relay public key: {e}"))?;
        decode_public_key(&raw).map_err(|e| format!("{role} relay public key: {e}"))
    };
    Ok(BlindTunnelCliOpts {
        ingress_addr: parts[0].to_string(),
        ingress_pk: decode(parts[1], "ingress")?,
        egress_addr: parts[2].to_string(),
        egress_pk: decode(parts[3], "egress")?,
    })
}

/// Where the packed client takes the worker operator's `ML-DSA-44` pin from.
#[derive(Clone, Debug, PartialEq, Eq)]
enum MldsaPinSource {
    /// `OperatorNodeIdentity.mldsa44_pk_hash` of this operator, read over RPC.
    OnChain(String),
    Given([u8; 32]),
}

/// The `ML-DSA-44` pin of `operator`'s verified `OperatorNodeIdentity`; an operator without one
/// is refused.
fn onchain_mldsa44_pin(
    rpc_url: &str,
    program_id: Option<&str>,
    operator: &str,
    worker_pubkey: &[u8; 57],
    session: Option<&PqTabPayer>,
) -> Result<[u8; 32], String> {
    use crate::chain::{ChainClient, RpcChainClient};
    use dreggference_sdk::ed448_slash::node_id_pda;
    use dreggference_wire::ed448_slash::OperatorNodeIdentity;
    use solana_address::Address;
    let program_id: Address = program_id
        .ok_or("--worker-operator reads the chain: pass --program-id")?
        .parse()
        .map_err(|_| "--program-id is not a valid address".to_string())?;
    let operator: Address = operator
        .parse()
        .map_err(|_| format!("--worker-operator {operator} is not a valid address"))?;
    let rpc = RpcChainClient::new(rpc_url).map_err(|e| e.to_string())?;
    let id = rpc
        .get_account_data(&node_id_pda(&program_id, &operator).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or_else(|| format!("operator {operator} has no OperatorNodeIdentity on chain"))?;
    if id.operator != operator.to_bytes() || id.ed448_pk != *worker_pubkey {
        return Err("worker Ed448 identity does not match the selected operator".into());
    }
    if session.is_some_and(|s| s.open_args().worker_ed448_id != id.operator_id) {
        return Err("tab names another operator identity or an earlier key generation".into());
    }
    if id.verified != 1 {
        return Err(format!("operator {operator} has not proven possession of its Ed448 identity"));
    }
    if id.mldsa44_pk_hash == [0u8; 32] {
        return Err(format!("operator {operator} has no ML-DSA-44 pin and could never be slashed"));
    }
    Ok(id.mldsa44_pk_hash)
}

// Credit admission needs a fresh confirmed observation. The receipt clock
// deliberately tolerates source outages and therefore cannot authorize a tab.
fn confirmed_tab_slot(rpc_url: &str, min_slot: u64, expiry: u64) -> Result<u64, String> {
    use crate::chain::{ChainClient, RpcChainClient};
    let slot = RpcChainClient::new(rpc_url)
        .and_then(|rpc| rpc.get_slot())
        .map_err(|_| "cannot confirm current slot for tab payment".to_string())?;
    if slot < min_slot {
        return Err("confirmed slot precedes --min-slot for tab payment".into());
    }
    if slot >= expiry {
        return Err("tab expired before attaching the worker".into());
    }
    Ok(slot)
}

/// The client's live slot for a run: starts at `start` (or the RPC's slot, if later), advances by
/// wall clock, and re-anchors on `rpc_url`'s `getSlot` every 10 s and on every slot-skew refresh,
/// so receipts signed at the live chain slot stay inside `max_slot_skew` for the whole run.
fn live_slot_clock(rpc_url: &str, start: u64, confirmed: Option<u64>) -> SlotClock {
    use crate::chain::{ChainClient, RpcChainClient};
    let read = |url: &str| RpcChainClient::new(url).ok()?.get_slot().ok();
    let first = confirmed.or_else(|| read(rpc_url)).unwrap_or(0);
    let url = rpc_url.to_string();
    SlotClock::wall_with_source(start.max(first), Duration::from_secs(10), move || read(&url))
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct StandbyWorkerEndpoint {
    addr: String,
    worker_pubkey: [u8; 57],
    /// Where this standby operator's ML-DSA-44 receipt-key pin comes from.
    mldsa44_pin: MldsaPinSource,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum BonsaiInferMode {
    RemoteWorker {
        addr: String,
        worker_pubkey: [u8; 57],
        standbys: Vec<StandbyWorkerEndpoint>,
        failover_deadline_ms: u64,
        failover_hedge_ms: Option<u64>,
        manifest_root: Option<[u8; 32]>,
        /// `Some(R)`: drive the worker's S4 multi-row packed GPU path with `R` rows per query.
        packed_gpu_rows: Option<usize>,
    },
    InProcessDev,
}

fn parse_bonsai_infer_args(mut args: Flags) -> Result<BonsaiInferCliOpts, String> {
    let mut gguf: Option<PathBuf> = None;
    let mut tokens_opt: Option<Vec<u32>> = None;
    let mut max_new = 8usize;
    let mut run_cfg = BonsaiRunConfig::default();
    let mut stream_lm_head = None;
    let mut worker_addr: Option<String> = None;
    let mut worker_pk: Option<[u8; 57]> = None;
    let mut standby_addrs: Vec<String> = Vec::new();
    let mut standby_pks: Vec<[u8; 57]> = Vec::new();
    let mut standby_pins: Vec<MldsaPinSource> = Vec::new();
    let mut cluster_genesis = [0u8; 32];
    let mut crs_epoch = 0u64;
    let mut failover_deadline_ms: Option<u64> = None;
    let mut failover_hedge_ms: Option<u64> = None;
    let mut packed_gpu_rows: Option<usize> = None;
    let mut manifest_root: Option<[u8; 32]> = None;
    let mut dispute_kp: Option<PathBuf> = None;
    let mut dispute_channel: Option<[u8; 32]> = None;
    let mut dispute_model_id = None;
    let mut dispute_min_slot = None;
    let mut dispute_fee = None;
    let mut dispute_evidence_out: Option<PathBuf> = None;
    let mut drive_dispute_court: Option<String> = None;
    let mut challenger_kp: Option<PathBuf> = None;
    let mut in_process_dev = false;
    let mut verify_fp32 = false;
    let mut verifiable_token = false;
    let mut prove_mode = crate::verifiable_math::ProveMode::None;
    let mut bsgs = false;
    let mut mldsa44_pin: Option<MldsaPinSource> = None;
    let mut barrier_multi = true;
    let mut tab_session: Option<PathBuf> = None;
    let mut tab_fee: Option<u64> = None;
    let mut tab_window = None;
    let mut tab_sync_lease: Option<u32> = None;
    let mut tab_voucher_out: Option<PathBuf> = None;
    let mut mtp_tokens: Option<usize> = None;
    let mut dsketch: Option<PathBuf> = None;
    let mut dsketch_cache: Option<PathBuf> = None;
    let mut sketch_bank: Option<PathBuf> = None;
    let mut sketch_bank_slots: Option<usize> = None;
    let mut sketch_keyfile: Option<PathBuf> = None;
    let mut blind_tunnel: Option<BlindTunnelCliOpts> = None;

    while let Some(f) = args.next() {
        if let Some(val) = f.strip_prefix("--prove=") {
            prove_mode = crate::verifiable_math::ProveMode::parse(val)?;
            continue;
        }
        match f.as_str() {
            "--prove" => {
                prove_mode = crate::verifiable_math::ProveMode::parse(&args.value(&f)?)?;
            }
            "--bsgs" => bsgs = true,
            "--gguf" => gguf = Some(PathBuf::from(args.value(&f)?)),
            "--tokens" => tokens_opt = Some(parse_token_csv(&args.value(&f)?)?),
            "--max-new" => max_new = args.parsed(&f)?,
            "--security" => {
                run_cfg.security = SecurityTier::parse_bits(args.parsed(&f)?).map_err(|e| e.to_string())?;
            }
            "--chunk-w" => run_cfg.chunk_w = args.parsed(&f)?,
            "--cluster-genesis" => cluster_genesis = hex_decode_fixed::<32>(&args.value(&f)?)?,
            "--crs-epoch" => crs_epoch = args.parsed(&f)?,
            "--act-bits" => run_cfg.act_bits = args.parsed(&f)?,
            "--packed-gpu" => packed_gpu_rows = Some(args.parsed(&f)?),
            "--blind-tunnel" => blind_tunnel = Some(parse_blind_tunnel(&args.value(&f)?)?),
            "--dsketch" => dsketch = Some(PathBuf::from(args.value(&f)?)),
            "--dsketch-cache" => dsketch_cache = Some(PathBuf::from(args.value(&f)?)),
            "--sketch-bank" => sketch_bank = Some(PathBuf::from(args.value(&f)?)),
            "--sketch-bank-slots" => sketch_bank_slots = Some(args.parsed(&f)?),
            "--sketch-keyfile" => sketch_keyfile = Some(PathBuf::from(args.value(&f)?)),
            "--tab-session" => tab_session = Some(PathBuf::from(args.value(&f)?)),
            "--tab-fee" => tab_fee = Some(args.parsed(&f)?),
            "--tab-window" => {
                let ticks: u32 = args.parsed(&f)?;
                let millis: u64 = args.parsed(&f)?;
                if ticks == 0 || millis == 0 || tab_window.is_some() {
                    return Err("--tab-window takes one positive TICKS MS pair".into());
                }
                tab_window = Some((ticks, millis));
            }
            "--tab-sync-lease" => {
                let lease: u32 = args.parsed(&f)?;
                if lease > MAX_TAB_SYNC_LEASE_TICKS {
                    return Err(format!(
                        "--tab-sync-lease must be at most {MAX_TAB_SYNC_LEASE_TICKS}"
                    ));
                }
                tab_sync_lease = Some(lease);
            }
            "--tab-voucher-out" => tab_voucher_out = Some(PathBuf::from(args.value(&f)?)),
            "--mtp" => mtp_tokens = Some(args.parsed(&f)?),
            "--no-decayed-ef" => run_cfg.decayed_ef = false,
            "--stream-lm-head" => stream_lm_head = Some(true),
            "--local-cpu-lm-head" | "--no-stream-lm-head" => stream_lm_head = Some(false),
            "--worker" | "--worker-tcp" => worker_addr = Some(args.value(&f)?),
            "--worker-pubkey" | "--pin-worker-pubkey" => {
                worker_pk = Some(parse_dpw_worker_pubkey_hex(&args.value(&f)?).map_err(|e| e.to_string())?);
            }
            "--standby-worker" => standby_addrs.push(args.value(&f)?),
            "--standby-worker-operator" => standby_pins.push(MldsaPinSource::OnChain(args.value(&f)?)),
            "--standby-mldsa44-pin" => standby_pins
                .push(MldsaPinSource::Given(hex_decode_fixed::<32>(&args.value(&f)?)?)),
            "--standby-worker-pubkey" => {
                standby_pks.push(parse_dpw_worker_pubkey_hex(&args.value(&f)?).map_err(|e| e.to_string())?);
            }
            "--failover-deadline-ms" => failover_deadline_ms = Some(args.parsed(&f)?),
            "--failover-hedge-ms" => failover_hedge_ms = Some(args.parsed(&f)?),
            "--pin-manifest-root" => {
                manifest_root = Some(hex_decode_fixed::<32>(&args.value(&f)?)?);
            }
            "--dispute-keypair" => dispute_kp = Some(PathBuf::from(args.value(&f)?)),
            "--channel" => dispute_channel = Some(hex_decode_fixed::<32>(&args.value(&f)?)?),
            "--model-id" => dispute_model_id = Some(args.parsed(&f)?),
            "--min-slot" => dispute_min_slot = Some(args.parsed(&f)?),
            "--fee" => dispute_fee = Some(args.parsed(&f)?),
            "--dispute-evidence-out" => dispute_evidence_out = Some(PathBuf::from(args.value(&f)?)),
            "--drive-dispute-court" => drive_dispute_court = Some(args.value(&f)?),
            "--challenger-keypair" => challenger_kp = Some(PathBuf::from(args.value(&f)?)),
            "--in-process-dev" => in_process_dev = true,
            "--verify-fp32" => verify_fp32 = true,
            "--verifiable-token" => verifiable_token = true,
            "--worker-operator" | "--mldsa44-pin" if mldsa44_pin.is_some() => {
                return Err("choose exactly one primary --worker-operator or --mldsa44-pin".into());
            }
            "--worker-operator" => mldsa44_pin = Some(MldsaPinSource::OnChain(args.value(&f)?)),
            "--mldsa44-pin" => {
                mldsa44_pin = Some(MldsaPinSource::Given(hex_decode_fixed::<32>(&args.value(&f)?)?))
            }
            "--no-barrier-multi" => barrier_multi = false,
            other => return Err(format!("unknown flag for bonsai-infer: {other}")),
        }
    }

    // Remote DPW1 only executes the ordinary projection path. Never let a
    // worker connect or a tab attach under a different requested guarantee.
    if !in_process_dev {
        if prove_mode == crate::verifiable_math::ProveMode::Stapled {
            return Err("--prove=stapled requires --in-process-dev for whole-pass replay".into());
        }
        if bsgs {
            return Err("--bsgs requires --in-process-dev for Bonsai inference".into());
        }
    }
    if bsgs && (drive_dispute_court.is_some() || dispute_evidence_out.is_some()) {
        return Err("--bsgs does not support --drive-dispute-court or --dispute-evidence-out".into());
    }
    if prove_mode == crate::verifiable_math::ProveMode::Stapled && max_new == 0 {
        return Err("--prove=stapled requires --max-new greater than zero".into());
    }
    let gguf = need(gguf, "--gguf")?;
    // Remote workers already own the large projection; only explicit in-process development keeps
    // the historical client-CPU default. Tiny synthetic workers can opt out with either negation.
    run_cfg.stream_lm_head = stream_lm_head.unwrap_or(worker_addr.is_some() || packed_gpu_rows.is_some());
    // The public matrix seed is the client's deployment and epoch: every worker registration and
    // every sketch (cached or built) uses the derived CRS, so a stale-epoch cache cannot load.
    if crs_epoch != 0 && cluster_genesis == [0u8; 32] {
        return Err("--crs-epoch requires a nonzero --cluster-genesis".into());
    }
    if cluster_genesis != [0u8; 32] {
        run_cfg.crs_seed = dark_pouw::stream_reinspire::derive_epoch_stream_crs(
            &crate::http_node::STREAM_CRS,
            &cluster_genesis,
            crs_epoch,
        );
    }
    run_cfg.validate().map_err(|e| e.to_string())?;

    if standby_addrs.len() != standby_pks.len() {
        return Err(format!(
            "each --standby-worker must be paired with a pinned --standby-worker-pubkey (got {} addrs vs {} pubkeys)",
            standby_addrs.len(),
            standby_pks.len()
        ));
    }
    if failover_deadline_ms == Some(0) {
        return Err("--failover-deadline-ms must be > 0".into());
    }
    if failover_hedge_ms == Some(0) {
        return Err("--failover-hedge-ms must be > 0".into());
    }

    let dispute_kp_given = dispute_kp.is_some();
    let drive = match (drive_dispute_court, challenger_kp) {
        (Some(court), Some(challenger_keypair)) => {
            if !dispute_kp_given || !in_process_dev {
                return Err(
                    "--drive-dispute-court adjudicates the SignedStreamReceipt evidence of an --in-process-dev run recorded with --dispute-keypair".into(),
                );
            }
            Some(BonsaiDriveDisputeCliOpts { court, challenger_keypair })
        }
        (None, None) => None,
        _ => return Err("--drive-dispute-court and --challenger-keypair go together".into()),
    };
    let dispute = match dispute_kp {
        Some(keypair_path) => Some(BonsaiDisputeCliOpts {
            keypair_path,
            channel: dispute_channel,
            model_id: dispute_model_id,
            min_slot: dispute_min_slot.unwrap_or(0),
            fee: dispute_fee,
            evidence_out: dispute_evidence_out,
            drive,
        }),
        None => {
            for (flag, supplied) in [
                ("--channel", dispute_channel.is_some()),
                ("--model-id", dispute_model_id.is_some()),
                ("--min-slot", dispute_min_slot.is_some()),
                ("--fee", dispute_fee.is_some()),
                ("--dispute-evidence-out", dispute_evidence_out.is_some()),
            ] {
                if supplied {
                    return Err(format!("{flag} requires --dispute-keypair for signed query authorization"));
                }
            }
            None
        }
    };

    let mode = if in_process_dev {
        if worker_addr.is_some()
            || worker_pk.is_some()
            || !standby_addrs.is_empty()
            || !standby_pks.is_empty()
            || failover_deadline_ms.is_some()
            || failover_hedge_ms.is_some()
            || manifest_root.is_some()
            || packed_gpu_rows.is_some()
            || blind_tunnel.is_some()
        {
            return Err(
                "cannot combine --in-process-dev with --worker / --worker-pubkey / --standby-worker / --standby-worker-pubkey / --pin-manifest-root".into(),
            );
        }
        BonsaiInferMode::InProcessDev
    } else {
        let addr = worker_addr.ok_or_else(|| {
            "bonsai-infer requires --worker HOST:PORT and --worker-pubkey HEX114 for confidential outsourcing (or pass --in-process-dev explicitly for local development)"
        })?;
        let worker_pubkey = match worker_pk {
            Some(pk) => pk,
            None => dpw_worker_pubkey_from_env()
                .map_err(|e| e.to_string())?
                .ok_or_else(|| {
                    "bonsai-infer requires --worker-pubkey HEX114 (or DPW_WORKER_PUBKEY=HEX114) to pin the remote worker's 57-byte Ed448 identity"
                        .to_string()
                })?,
        };
        // Each standby answers to its own operator's pin: a failover receipt under any other
        // ML-DSA-44 key could be disowned in court.
        if standby_pins.len() != standby_addrs.len() {
            return Err(format!(
                "{} --standby-worker but {} --standby-worker-operator/--standby-mldsa44-pin: pin every standby's ML-DSA-44 key, in order",
                standby_addrs.len(),
                standby_pins.len()
            ));
        }
        if !standby_addrs.is_empty() && mldsa44_pin.is_none() {
            return Err("standby failover verifies every receipt against its operator's ML-DSA-44 pin: pass --worker-operator or --mldsa44-pin for the primary".into());
        }
        let standbys = standby_addrs
            .into_iter()
            .zip(standby_pks)
            .zip(standby_pins)
            .map(|((addr, worker_pubkey), mldsa44_pin)| StandbyWorkerEndpoint { addr, worker_pubkey, mldsa44_pin })
            .collect::<Vec<_>>();
        if let Some(r) = packed_gpu_rows {
            if !matches!(r, 1 | 2 | 4 | 8) {
                return Err("--packed-gpu takes a packing factor R in {1, 2, 4, 8}".into());
            }
            if !standbys.is_empty() {
                return Err(
                    "--packed-gpu has no standby failover: --standby-worker would be ignored, so it is refused".into(),
                );
            }
        }
        BonsaiInferMode::RemoteWorker {
            addr,
            worker_pubkey,
            standbys,
            failover_deadline_ms: failover_deadline_ms.unwrap_or(30_000),
            failover_hedge_ms,
            manifest_root,
            packed_gpu_rows,
        }
    };

    let packed_rows = match &mode {
        BonsaiInferMode::RemoteWorker { packed_gpu_rows, .. } => *packed_gpu_rows,
        BonsaiInferMode::InProcessDev => None,
    };
    if dsketch.is_some() && dsketch_cache.is_some() {
        return Err("--dsketch and --dsketch-cache are mutually exclusive".into());
    }
    if (dsketch.is_some() || dsketch_cache.is_some()) && packed_rows.is_none() {
        return Err("--dsketch and --dsketch-cache require --packed-gpu R".into());
    }
    if sketch_bank.is_some() {
        if dsketch.is_some() || dsketch_cache.is_some() {
            return Err("--sketch-bank replaces --dsketch / --dsketch-cache".into());
        }
        if packed_rows.is_none() {
            return Err("--sketch-bank requires --packed-gpu R".into());
        }
        // A burned slot's dispute export carries the worker's stream receipt; receipts come with QAUTH.
        if !dispute_kp_given {
            return Err("--sketch-bank verifies through worker stream receipts: pass --dispute-keypair".into());
        }
    } else if sketch_bank_slots.is_some() {
        return Err("--sketch-bank-slots requires --sketch-bank FILE".into());
    }
    let sketch_bank_slots = sketch_bank_slots.unwrap_or(DEFAULT_SKETCH_BANK_SLOTS);
    if !(1..=SKETCH_BANK_MAX_SLOTS).contains(&sketch_bank_slots) {
        return Err(format!("--sketch-bank-slots takes 1..={SKETCH_BANK_MAX_SLOTS}"));
    }
    if sketch_keyfile.is_some() && dsketch.is_none() && dsketch_cache.is_none() && sketch_bank.is_none() {
        return Err("--sketch-keyfile authenticates --dsketch / --dsketch-cache / --sketch-bank".into());
    }
    if blind_tunnel.is_some() && packed_rows.is_none() {
        return Err("--blind-tunnel carries packed DPW1 inference; pass --packed-gpu R".into());
    }
    let tab = match tab_session {
        Some(session) => {
            if packed_rows.is_none() {
                return Err("--tab-session pays a --packed-gpu worker; pass --packed-gpu R".into());
            }
            if tab_fee == Some(0) {
                return Err("--tab-fee must be > 0".into());
            }
            // A signed answer can be attributed to the pinned worker. Court admission is separate.
            if !dispute_kp_given {
                return Err(
                    "--tab-session pays a worker: pass --dispute-keypair so every paid answer carries an authenticated ML-DSA-44 stream receipt".into(),
                );
            }
            if mldsa44_pin.is_none() {
                return Err(
                    "--tab-session pays a worker: pin its operator's on-chain ML-DSA-44 key with --worker-operator or --mldsa44-pin".into(),
                );
            }
            Some(BonsaiTabCliOpts {
                session,
                fee_per_query: tab_fee,
                window: tab_window,
                sync_lease_ticks: tab_sync_lease.unwrap_or(DEFAULT_TAB_SYNC_LEASE_TICKS),
                voucher_out: tab_voucher_out,
            })
        }
        None => {
            if tab_window.is_some() || tab_fee.is_some() || tab_sync_lease.is_some() || tab_voucher_out.is_some() {
                return Err(
                    "--tab-window, --tab-fee, --tab-sync-lease and --tab-voucher-out require --tab-session FILE".into(),
                );
            }
            None
        }
    };
    if verifiable_token {
        if mtp_tokens.is_some() {
            return Err(
                "--verifiable-token decodes one token per pass under the portable definition; --mtp speculative decoding uses platform math and is refused".into(),
            );
        }
        if verify_fp32 {
            return Err(
                "--verifiable-token refuses --verify-fp32: that check reruns the ExactFp32 GDN platform-math reference, which is outside the bit-exact mode; compare the commitments of two --verifiable-token runs instead".into(),
            );
        }
    }
    if let Some(t) = mtp_tokens {
        let rows = packed_rows.ok_or("--mtp runs on a --packed-gpu worker; pass --packed-gpu R")?;
        check_mtp_tokens(t)?;
        if t > rows {
            return Err(format!("--mtp {t} needs --packed-gpu R >= {t} (one packed query per round)"));
        }
    }

    Ok(BonsaiInferCliOpts {
        gguf,
        tokens: tokens_opt,
        max_new,
        run_cfg,
        mode,
        dispute,
        tab,
        mtp_tokens,
        verify_fp32,
        verifiable_token: verifiable_token.then_some(VerifiableTokenMode::ChunkBuf),
        prove_mode,
        bsgs,
        mldsa44_pin,
        barrier_multi,
        dsketch,
        dsketch_cache,
        sketch_bank,
        sketch_bank_slots,
        sketch_keyfile,
        blind_tunnel,
    })
}

fn check_mtp_tokens(t: usize) -> Result<(), String> {
    if (2..=MAX_SPECULATIVE_TOKENS).contains(&t) {
        Ok(())
    } else {
        Err(format!("--mtp takes a round width T in 2..={MAX_SPECULATIVE_TOKENS}"))
    }
}

/// One decode run: its result, the MTP conveyor statistics of a speculative run, and the
/// per-token commitments of a `--verifiable-token` run (empty otherwise).
type GenerationRun = (BonsaiGenerationResult, Option<MtpConveyorStats>, Vec<VerifiableTokenProof>);

/// Greedy decoding on `backend`: sequential, with `mtp = Some(T)` through the `blk.64` MTP
/// speculative conveyor under exact greedy verification, or with `verifiable = Some(mode)` in the
/// bit-exact whole-token mode (which refuses MTP and `ExactFp32` GDN).
fn run_generation<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt: &[u32],
    max_new: usize,
    run_cfg: &BonsaiRunConfig,
    exact_fp32_gdn: bool,
    local_lm: Option<(ScaleQuantMode, u8)>,
    mtp: Option<usize>,
    verifiable: Option<VerifiableTokenMode>,
) -> Result<GenerationRun, InferenceError> {
    if let Some(mode) = verifiable {
        if mtp.is_some() {
            return Err(InferenceError::Gguf(
                "verifiable whole-token mode does not run the MTP speculative conveyor".into(),
            ));
        }
        if exact_fp32_gdn {
            return Err(InferenceError::Gguf(
                "verifiable whole-token mode forbids ExactFp32 GDN state".into(),
            ));
        }
        let res = generate_greedy_verifiable(model, backend, prompt, max_new, run_cfg, local_lm, mode)?;
        return Ok((res.generation, None, res.token_proofs));
    }
    let Some(spec_tokens) = mtp else {
        return generate_greedy(model, backend, prompt, max_new, run_cfg, exact_fp32_gdn, local_lm)
            .map(|res| (res, None, Vec::new()));
    };
    if model.mtp.is_none() {
        return Err(InferenceError::Gguf(
            "--mtp needs an MTP block stored as PTQ1_0 or Q4_0; this GGUF has none".into(),
        ));
    }
    let res = generate_speculative_blk64(
        model,
        backend,
        prompt,
        max_new,
        MtpConveyorConfig {
            spec_tokens,
            verify_mode: VerifyMode::Greedy,
            run_cfg: run_cfg.clone(),
            use_exact_fp32_gdn: exact_fp32_gdn,
            local_lm_quant: local_lm,
        },
    )?;
    Ok((
        BonsaiGenerationResult {
            prompt_tokens: res.prompt_tokens,
            generated_tokens: res.generated_tokens,
            final_logits: res.final_logits,
            text: res.text,
            stats: res.proj_stats,
            steps: res.steps,
        },
        Some(res.conveyor_stats),
        Vec::new(),
    ))
}

/// Run multi-step `--prove=stapled` generation, pre-committing all `PTQ1_0` model weights
/// independently BEFORE inference and verifying EVERY generated token's `DRGSTPL1` proof bundle
/// (zero fallback to unproven `run_generation`).
fn run_stapled_generation<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    inner: B,
    prompt: &[u32],
    max_new: usize,
    run_cfg: &BonsaiRunConfig,
    label: &str,
) -> Result<(BonsaiGenerationResult, B), (String, B)> {
    let all_weights = model.worker_weights(false, true);
    let (shared_cache, expected_model_commit, expected_proj_count) =
        match crate::bonsai_engine::precommit_stapled_model_weights(&all_weights) {
            Ok(v) => v,
            Err(e) => return Err((e.to_string(), inner)),
        };
    // The local verifier replays the whole pass from the same weights it committed itself.
    let committed = crate::bonsai_engine::StapledReplayModel::from_precommitted(
        model,
        &shared_cache,
        expected_model_commit,
        expected_proj_count,
    );
    let mut stapled = crate::bonsai_engine::StapledBonsaiBackend::with_shared_cache(
        inner,
        model.config.name.clone(),
        run_cfg.act_bits,
        None,
        shared_cache,
        expected_model_commit,
    );
    let prompt_digest = crate::verifiable_math::stapled_prompt_digest_for_tokens(prompt);
    let mut replay =
        match crate::bonsai_engine::StapledReplayVerifier::new(&committed, run_cfg, prompt, prompt_digest) {
            Ok(r) => r,
            Err(e) => return Err((e.to_string(), stapled.inner)),
        };
    let mut chain = crate::verifiable_math::StapledStepChain::new(prompt_digest);
    let mut st = crate::bonsai_engine::BonsaiModelState::new_for_model(
        model,
        run_cfg.chunk_buf_config(),
    );
    let total_steps = max_new;
    let mut generated_tokens = Vec::with_capacity(total_steps);
    let mut final_logits = Vec::new();
    let mut steps = Vec::with_capacity(total_steps);
    let mut total_bundle_bytes = 0usize;

    for step in 0..total_steps {
        let step_tokens: Vec<u32> = if step == 0 {
            prompt.to_vec()
        } else {
            vec![*generated_tokens.last().unwrap()]
        };
        let client_nonce =
            dark_pouw::xof::SeedSource::OsEntropy.draw(b"dreggference/cli/stapled-client");
        let server_nonce =
            dark_pouw::xof::SeedSource::OsEntropy.draw(b"dreggference/cli/stapled-server");
        let server_commit =
            bonsai_model::four_russians_sumcheck::VrfServerCommitment::commit(&server_nonce);
        let t0 = std::time::Instant::now();
        let pass = match crate::bonsai_engine::run_stapled_bonsai_pass(
            model,
            &mut stapled,
            &mut st,
            &step_tokens,
            &chain,
            65_536,
            client_nonce,
            server_commit,
            server_nonce,
            step as u64,
            None,
        ) {
            Ok(p) => p,
            Err(e) => return Err((e.to_string(), stapled.inner)),
        };
        if let Err(e) =
            replay.verify_next_step(&pass.bundle, client_nonce, server_commit, step as u64, 65_536)
        {
            return Err((
                format!("stapled DRGSTPL1 whole-pass replay failed at step {step}: {e}"),
                stapled.inner,
            ));
        }
        chain.advance(step as u64, pass.bundle.selected_token);
        total_bundle_bytes = total_bundle_bytes.saturating_add(pass.bundle.to_bytes().len());
        generated_tokens.push(pass.bundle.selected_token);
        final_logits = pass.logits;
        steps.push(BonsaiStepReport {
            rows: step_tokens.len(),
            emitted: 1,
            wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
            stats_after: stapled.stats(),
        });
    }
    println!(
        "prove=stapled ({label}) OK, whole-pass replay verified | steps={total_steps} projections_per_step={expected_proj_count} total_bundle_bytes={total_bundle_bytes}B",
    );
    let text = model.decode_tokens_lossy(&generated_tokens);
    let stats = stapled.stats();
    Ok((
        BonsaiGenerationResult {
            prompt_tokens: prompt.to_vec(),
            generated_tokens,
            final_logits,
            text,
            stats,
            steps,
        },
        stapled.inner,
    ))
}

/// Per-pass wall time and wire volume, then the decode passes (everything after the prompt pass)
/// summed and divided by the tokens they emitted.
fn print_step_reports(steps: &[BonsaiStepReport], infer_label: &str, prestage_label: &str) {
    let mut prev = BonsaiProjStats::default();
    let (mut wall_ms, mut emitted, mut up, mut down, mut scan_ms, mut pack_ms) =
        (0f64, 0usize, 0usize, 0usize, 0f64, 0f64);
    for (i, st) in steps.iter().enumerate() {
        let a = &st.stats_after;
        let d_up = (a.query_bytes + a.ksk_upload_bytes) - (prev.query_bytes + prev.ksk_upload_bytes);
        let d_down = a.response_bytes - prev.response_bytes;
        println!(
            "pass {i} | rows={} emitted={} wall_ms={:.0} packed_queries={} up_bytes={} (query={} ksk={}) down_bytes={} {infer_label}_ms={:.0} {prestage_label}_ms={:.0}",
            st.rows,
            st.emitted,
            st.wall_ms,
            a.packed_queries - prev.packed_queries,
            d_up,
            a.query_bytes - prev.query_bytes,
            a.ksk_upload_bytes - prev.ksk_upload_bytes,
            d_down,
            a.infer_ms - prev.infer_ms,
            a.prestage_ms - prev.prestage_ms,
        );
        if i > 0 {
            wall_ms += st.wall_ms;
            emitted += st.emitted;
            up += d_up;
            down += d_down;
            scan_ms += a.infer_ms - prev.infer_ms;
            pack_ms += a.prestage_ms - prev.prestage_ms;
        }
        prev = *a;
    }
    if emitted > 0 {
        let n = emitted as f64;
        println!(
            "decode | passes={} tokens={emitted} s_per_token={:.3} up_MB_per_token={:.3} down_MB_per_token={:.3} {infer_label}_s_per_token={:.3} {prestage_label}_s_per_token={:.3}",
            steps.len() - 1,
            wall_ms / 1e3 / n,
            up as f64 / 1e6 / n,
            down as f64 / 1e6 / n,
            scan_ms / 1e3 / n,
            pack_ms / 1e3 / n,
        );
    }
}

fn print_conveyor_stats(cs: &MtpConveyorStats) {
    println!(
        "mtp-conveyor | rounds={} proposed_drafts={} accepted_drafts={} accepted_tokens={} rollbacks={} mean_tokens_per_round={:.3}",
        cs.rounds,
        cs.total_proposed_drafts,
        cs.total_accepted_drafts,
        cs.total_accepted_tokens,
        cs.rollbacks,
        cs.mean_accepted_per_round(),
    );
}

/// Close out the payment of a `--packed-gpu` run: the voucher for every tick the session has
/// released must be the one the worker acknowledged and must settle under the escrow's claim rule.
fn report_tab_settlement(
    payer: &DpwPackedTabPayer,
    ticks_at_start: u32,
    voucher_out: Option<&std::path::Path>,
) -> Result<(), String> {
    let session = payer.session();
    let unit_price = session.open_args().unit_price;
    let Some(voucher) = session.released_voucher().map_err(|e| e.to_string())? else {
        println!("tab | escrow={} released_ticks=0 (nothing owed)", session.tab());
        return Ok(());
    };
    if let Some(ack) = payer.last_ack() {
        if ack.highest_tick != voucher.tick
            || ack.accrued_payout != u64::from(voucher.tick) * unit_price
        {
            return Err(format!(
                "worker acknowledged tick {} / {} atoms, the session released tick {}",
                ack.highest_tick, ack.accrued_payout, voucher.tick
            ));
        }
    }
    let payout = session.claim_voucher_at_open(&voucher).map_err(|e| e.to_string())?;
    let voucher_hex = hex_encode(&voucher.to_wire_bytes());
    if let Some(path) = voucher_out {
        crate::channel::write_private_atomic(path, format!("{voucher_hex}\n").as_bytes())
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    println!(
        "tab | escrow={} unit_price={unit_price} fee_per_query={} ticks_at_start={ticks_at_start} ticks_released={} ticks_sent={} ticks_acked={} blocked_queries={} owed={} remaining={} claim_check_payout={payout}",
        session.tab(),
        payer.fee_per_query(),
        voucher.tick,
        payer.sent_ticks(),
        payer.confirmed_ticks(),
        payer.blocked_on_tamper(),
        session.accepted_fee(),
        session.remaining_budget(),
    );
    println!("tab-voucher={voucher_hex}");
    Ok(())
}

fn export_pending_dispute_evidence(
    path: &std::path::Path,
    pending: &[crate::stream_dispute::PendingDispute58Evidence],
) -> Result<(), String> {
    let summaries: Vec<_> = pending.iter().map(|e| e.to_summary()).collect();
    let json = serde_json::to_vec_pretty(&summaries).map_err(|e| e.to_string())?;
    crate::channel::write_private_atomic(path, &json).map_err(|e| format!("{}: {e}", path.display()))
}

/// Slot skew tolerated between a recorded receipt's `issued_slot` and the slot it is judged at
/// (the `max_slot_skew` the in-process recorder runs with).
const IN_PROCESS_DISPUTE_MAX_SLOT_SKEW: u64 = 64;

/// Open and adjudicate every pending `Dispute58` evidence bundle of `backend` on the cluster at
/// `rpc_url`: bond-direct on `program_id` (`OPEN_BOND_DISPUTE` behind the challenger's `ML-DSA-44`
/// receipt job), with the court rounds in `drive.court`. The worker is a remote party here, so a
/// round it leaves unanswered is claimed as a timeout. Each case is left decided for
/// `SETTLE_BOND_SLASH` / `RELEASE_BOND_DISPUTE`. The open carries no manifest opening, which fits
/// a model registered with a single matrix.
fn drive_pending_disputes_on_chain(
    rpc_url: &str,
    program_id: Option<&str>,
    drive: &BonsaiDriveDisputeCliOpts,
    observed_slot: u64,
    max_slot_skew: u64,
    backend: &mut InProcessStreamReinsPireBackend,
    trunk: &[&crate::bonsai_engine::BonsaiPtq1Weight],
) -> Result<(), String> {
    use crate::chain::RpcChainClient;
    use crate::stream_dispute::{Dispute58Counterparty, Dispute58Opening};
    use solana_address::Address;
    let pending = match backend.dispute_recorder() {
        Some(rec) => rec.pending_disputes().to_vec(),
        None => Vec::new(),
    };
    if pending.is_empty() {
        return Ok(());
    }
    let program_id: Address = program_id
        .ok_or("--drive-dispute-court opens OPEN_BOND_DISPUTE: pass --program-id")?
        .parse()
        .map_err(|_| "--program-id is not a valid address".to_string())?;
    let court: Address = drive
        .court
        .parse()
        .map_err(|_| format!("--drive-dispute-court {} is not a valid address", drive.court))?;
    let challenger = load_keypair_file(&drive.challenger_keypair).map_err(|e| e.to_string())?;
    let mut rpc = RpcChainClient::new(rpc_url).map_err(|e| e.to_string())?;
    rpc.verify_not_mainnet().map_err(|e| e.to_string())?;
    for ev in &pending {
        let weight = trunk
            .iter()
            .copied()
            .find(|w| w.name == ev.weight_name)
            .ok_or_else(|| format!("no trunk weight named {}", ev.weight_name))?;
        let expected = backend
            .expected_receipt_for(ev)
            .ok_or_else(|| "dispute recorder has no pinned in-process worker".to_string())?;
        let commits = backend.commitments_for(weight).map_err(|e| e.to_string())?;
        let challenger_side = ev.challenger(&commits)?;
        let out = challenger_side.drive_dispute58_with_executor(
            ev,
            &expected,
            &mut rpc,
            court,
            &Dispute58Opening::Bond {
                program_id,
                manifest: None,
                h_manifest: None,
                pq_step_rows: dreggference_sdk::pq_receipt::DEFAULT_STEP_ROWS,
            },
            &challenger,
            Dispute58Counterparty::Remote,
            observed_slot,
            max_slot_skew,
            None,
            None,
        )?;
        println!(
            "dispute58 | weight={} case={} verdict={:?} fault={:?} txs={} max_tx_bytes={}",
            ev.weight_name, out.pda, out.verdict, out.fault_kind, out.tx_count, out.max_tx_bytes
        );
    }
    Ok(())
}

fn export_pending_worker_ed448_evidence(
    path: &std::path::Path,
    pending: &[PendingWorkerEd448Evidence],
) -> Result<(), String> {
    let summaries: Vec<_> = pending.iter().map(|e| e.to_summary()).collect();
    let json = serde_json::to_vec_pretty(&summaries).map_err(|e| e.to_string())?;
    crate::channel::write_private_atomic(path, &json).map_err(|e| format!("{}: {e}", path.display()))
}

/// Write every packed-GPU slash bundle the client captured (receipt verified, then the sketch
/// rejected the response) to `path`. Nothing is written when there is none.
fn export_packed_gpu_slash_evidence(
    path: &std::path::Path,
    params: &dark_pouw::stream_reinspire::StreamParams,
    evidence: &[crate::dpw_packed_gpu::DpwPackedGpuSlashEvidence],
) -> Result<(), String> {
    if evidence.is_empty() {
        return Ok(());
    }
    let bundles: Vec<_> = evidence.iter().map(|e| e.to_json(params)).collect();
    let json = serde_json::to_vec_pretty(&bundles).map_err(|e| e.to_string())?;
    crate::channel::write_private_atomic(path, &json).map_err(|e| format!("{}: {e}", path.display()))
}

/// Which client sketch cache a packed run verifies through.
enum PackedSketchCache {
    Dsketch(PathBuf),
    Bank(PathBuf),
}

#[allow(clippy::too_many_arguments)]
fn prepare_packed_dsketch(
    gguf: &Path,
    run_cfg: &BonsaiRunConfig,
    dsketch: Option<&Path>,
    dsketch_cache: Option<&Path>,
    sketch_bank: Option<(&Path, usize)>,
    key: &SketchMacKey,
    weights: &[&crate::bonsai_engine::BonsaiPtq1Weight],
    packed_rows: usize,
) -> Result<Option<PackedSketchCache>, String> {
    let spec = DsketchBuildSpec {
        params: run_cfg.stream_params(),
        crs: run_cfg.crs_seed,
        packed_rows,
        tensors: weights
            .iter()
            .enumerate()
            .map(|(i, w)| (w.name.clone(), i as u64))
            .collect(),
    };
    if let Some((path, slots)) = sketch_bank {
        if path.exists() {
            validate_dsketch_bank_from_gguf(gguf, path, key, &spec).map_err(|e| e.to_string())?;
        } else {
            let report = build_dsketch_bank_from_gguf(gguf, path, key, &spec, slots, &SeedSource::OsEntropy)
                .map_err(|e| e.to_string())?;
            println!(
                "sketch-bank | built banks={} slots={slots} bytes={} out={}",
                report.entries.len(),
                report.file_bytes,
                path.display()
            );
        }
        return Ok(Some(PackedSketchCache::Bank(path.to_path_buf())));
    }
    let (path, auto_build) = match (dsketch, dsketch_cache) {
        (Some(path), None) => (path, false),
        (None, Some(path)) => (path, true),
        (None, None) => return Ok(None),
        (Some(_), Some(_)) => unreachable!("parser rejects simultaneous cache modes"),
    };
    if auto_build {
        if let Err(err) = validate_dsketch_from_gguf(gguf, path, key, &spec) {
            println!("dsketch-cache | rebuilding {} after validation: {err}", path.display());
            let report = build_dsketch_from_gguf(gguf, path, key, &spec, &SeedSource::OsEntropy)
                .map_err(|e| e.to_string())?;
            println!(
                "dsketch-cache | built entries={} bytes={} max_tensor_bytes={} out={}",
                report.entries.len(),
                report.file_bytes,
                report.max_tensor_bytes,
                path.display()
            );
        }
    } else {
        validate_dsketch_from_gguf(gguf, path, key, &spec).map_err(|e| e.to_string())?;
    }
    Ok(Some(PackedSketchCache::Dsketch(path.to_path_buf())))
}

fn bonsai_infer(args: Flags, rpc_url: &str, program_id: Option<&str>) -> Result<(), String> {
    let mut opts = parse_bonsai_infer_args(args)?;
    // Resolve the exact paid statement before RPC, model setup, or worker credit.
    let payment = packed_tab::bind(&mut opts, program_id)?;
    // With a chain configured, a remote worker must answer to an on-chain pin: a client that
    // skipped the check would pay an operator it could never get slashed.
    if opts.mldsa44_pin.is_none() && program_id.is_some() && matches!(opts.mode, BonsaiInferMode::RemoteWorker { .. }) {
        return Err(
            "--program-id is set: pass --worker-operator PUBKEY (or --mldsa44-pin HEX64) so the worker's ML-DSA-44 key is checked against its on-chain pin"
                .into(),
        );
    }
    let expected_mldsa44_pk_hash = match &opts.mldsa44_pin {
        None => None,
        Some(MldsaPinSource::Given(pin)) => Some(*pin),
        Some(MldsaPinSource::OnChain(operator)) => {
            let BonsaiInferMode::RemoteWorker { worker_pubkey, .. } = &opts.mode else {
                return Err("--worker-operator requires a remote worker".into());
            };
            Some(onchain_mldsa44_pin(
                rpc_url, program_id, operator, worker_pubkey, payment.as_ref().map(|(s, _)| s),
            )?)
        }
    };
    let model = BonsaiGgufModel::load(&opts.gguf, true).map_err(|e| e.to_string())?;
    let prompt = opts.tokens.unwrap_or_else(|| default_bonsai_prompt(&model));
    let local_lm = if opts.run_cfg.stream_lm_head {
        None
    } else {
        Some((ScaleQuantMode::ColMaxNorm7, opts.run_cfg.act_bits))
    };

    let mut failover_summary: Option<(u64, usize, u64, u64)> = None;
    let mut conveyor_stats: Option<MtpConveyorStats> = None;
    let mut token_proofs: Vec<VerifiableTokenProof> = Vec::new();
    let mut packed_summary: Option<String> = None;
    let blind_tunnel = opts.blind_tunnel.clone();
    let conf = match opts.mode {
        BonsaiInferMode::RemoteWorker {
            addr,
            worker_pubkey,
            standbys,
            failover_deadline_ms,
            failover_hedge_ms,
            manifest_root,
            packed_gpu_rows,
        } => {
            let min_slot = opts.dispute.as_ref().map_or(0, |d| d.min_slot);
            let confirmed = payment.as_ref()
                .map(|(session, _)| confirmed_tab_slot(rpc_url, min_slot, session.open_args().expiry_slot))
                .transpose()?;
            let slot_clock = live_slot_clock(rpc_url, min_slot, confirmed);
            let worker_auth_cfg = match &opts.dispute {
                Some(d) => {
                    let client_sk = ed448_signing_key(&d.keypair_path)?;
                    Some((
                        WorkerEd448AuthConfig {
                            channel: d.channel.unwrap_or_default(),
                            model_id: d.model_id.unwrap_or(1),
                            fee_per_query: d.fee.unwrap_or_default(),
                            client_sk,
                            current_slot: d.min_slot,
                            max_slot_skew: 64,
                            expected_mldsa44_pk_hash,
                            retain_honest_evidence: false,
                        },
                        d.evidence_out.clone(),
                    ))
                }
                None => None,
            };
            if let Some(packed_rows) = packed_gpu_rows {
                let t_setup = std::time::Instant::now();
                let weights = model.worker_weights(opts.mtp_tokens.is_some(), opts.run_cfg.stream_lm_head);
                let sketch_key = if opts.dsketch.is_some() || opts.dsketch_cache.is_some() || opts.sketch_bank.is_some() {
                    Some(SketchMacKey::load_or_create(opts.sketch_keyfile.as_deref()).map_err(|e| e.to_string())?)
                } else {
                    None
                };
                let sketch_cache = match &sketch_key {
                    Some(key) => prepare_packed_dsketch(
                        &opts.gguf,
                        &opts.run_cfg,
                        opts.dsketch.as_deref(),
                        opts.dsketch_cache.as_deref(),
                        opts.sketch_bank.as_deref().map(|p| (p, opts.sketch_bank_slots)),
                        key,
                        &weights,
                        packed_rows,
                    )?,
                    None => None,
                };
                let prestage_next_session =
                    opts.mtp_tokens.is_some() || prompt.len() + opts.max_new > packed_rows;
                let evidence_out = worker_auth_cfg.as_ref().and_then(|(_, ev)| ev.clone());
                let qauth = worker_auth_cfg.map(|(w, _)| DpwPackedQAuthConfig {
                    channel: w.channel,
                    model_id: w.model_id,
                    fee_per_query: w.fee_per_query,
                    client_ed448_sk: w.client_sk,
                    current_slot: w.current_slot,
                    max_slot_skew: w.max_slot_skew,
                });
                let packed_cfg = DpwPackedGpuConfig {
                    params: opts.run_cfg.stream_params(),
                    crs_seed: opts.run_cfg.crs_seed,
                    packed_rows,
                    act_bits: opts.run_cfg.act_bits,
                    expected_manifest_root: manifest_root,
                    prestage_next_session,
                    expected_mldsa44_pk_hash,
                    barrier_multi: opts.barrier_multi,
                    qauth,
                    // A speculative round pads to `spec_tokens` rows, so the worker never sees how
                    // many drafts were accepted; plain decode/prefill pads to a power of two.
                    row_bucket: opts.mtp_tokens.map_or(RowBucket::PowerOfTwo, RowBucket::Fixed),
                    slot_clock: Some(slot_clock.clone()),
                    ..DpwPackedGpuConfig::default()
                };
                let mut backend = match &blind_tunnel {
                    Some(tunnel) => {
                        let route = BlindRoute {
                            ingress_addr: &tunnel.ingress_addr,
                            ingress_pk: &tunnel.ingress_pk,
                            egress_addr: &tunnel.egress_addr,
                            egress_pk: &tunnel.egress_pk,
                            worker_addr: &addr,
                        };
                        DpwPackedGpuClient::connect_blind_pinned(&route, worker_pubkey, packed_cfg)
                    }
                    None => DpwPackedGpuClient::connect_pinned(&addr, worker_pubkey, packed_cfg),
                }
                .map_err(|e| e.to_string())?;
                match (sketch_cache, &sketch_key) {
                    (Some(PackedSketchCache::Dsketch(path)), Some(key)) => {
                        backend.load_dsketch(&path, key).map_err(|e| e.to_string())?;
                    }
                    (Some(PackedSketchCache::Bank(path)), Some(key)) => {
                        backend.load_sketch_bank(&path, key).map_err(|e| e.to_string())?;
                    }
                    _ => {}
                }
                let mut ticks_at_start = 0u32;
                if let (Some(tab), Some((session, fee))) = (&opts.tab, payment) {
                    let open = session.open_args();
                    // Building a cache can take minutes. Recheck immediately
                    // before attaching, even when the periodic refresh is not due.
                    let fresh = confirmed_tab_slot(rpc_url, confirmed.unwrap_or(min_slot), open.expiry_slot)?;
                    slot_clock.observe(fresh);
                    if slot_clock.now() >= open.expiry_slot {
                        return Err("tab expired before attaching the worker".into());
                    }
                    eprintln!(
                        "tab | escrow={} model={} query_fee={fee} unit_price={} remaining={} worker may request advance credit before first answer",
                        session.tab(), open.model_id, open.unit_price, session.remaining_budget(),
                    );
                    ticks_at_start = session.released_ticks();
                    let session = match tab.window {
                        Some((ticks, ms)) => session.with_release_window(ticks, std::time::Duration::from_millis(ms))
                            .map_err(|e| e.to_string())?,
                        None => session,
                    };
                    let payer = DpwPackedTabPayer::new(session, fee)
                        .map_err(|e| e.to_string())?
                        .with_release_lease(tab.sync_lease_ticks);
                    let attached = backend
                        .attach_tab_payer(payer, DEFAULT_MAX_STEP_TICKS)
                        .map_err(|e| e.to_string())?;
                    println!(
                        "tab-attach | session={} ticks_at_start={ticks_at_start} worker_tick={} resynced_ticks={} claim_ticks={} max_step_ticks={}",
                        tab.session.display(),
                        attached.worker_tick,
                        attached.resynced_ticks,
                        attached.claim_ticks,
                        attached.max_step_ticks,
                    );
                }
                let (setup_ms, (res, cs, proofs)) = packed_tab::run_and_close(
                    &mut backend,
                    ticks_at_start,
                    opts.tab.as_ref().and_then(|tab| tab.voucher_out.as_deref()),
                    evidence_out.as_deref(),
                    &opts.run_cfg.stream_params(),
                    |backend| {
                        for w in weights {
                            backend.prepare_weight(w).map_err(|e| format!("register weight: {e}"))?;
                        }
                        let setup_ms = t_setup.elapsed().as_secs_f64() * 1e3;
                        let generated = run_generation(
                            &model,
                            backend,
                            &prompt,
                            opts.max_new,
                            &opts.run_cfg,
                            false,
                            local_lm,
                            opts.mtp_tokens,
                            opts.verifiable_token,
                        ).map_err(|e| e.to_string())?;
                        Ok((setup_ms, generated))
                    },
                )?;
                conveyor_stats = cs;
                token_proofs = proofs;
                let st = DpwPackedGpuClient::stats(&backend);
                packed_summary = Some(format!(
                    "packed-gpu | backend={:?} rows_per_query={packed_rows} weight_registration_ms={setup_ms:.0} sessions_staged={} packed_queries={} barriers={} rejected_queries={} dsketch_hits={} worker_scan_ms={:.0} worker_mask_wait_ms={:.0} worker_mask_pack_ms={:.0} tab_ticks_released={} tab_ticks_blocked={}",
                    backend.worker_info.backend,
                    st.staged_ksks,
                    st.packed_queries,
                    st.multi_barriers,
                    st.rejected_queries,
                    st.dsketch_hits,
                    st.total_scan_ms,
                    st.total_wait_pack_ms,
                    st.total_pack_ms,
                    st.tab_ticks_released,
                    st.tab_ticks_blocked,
                ));
                res
            } else if standbys.is_empty() {
                let mut backend = TcpDarkPouwWorkerBackend::connect_pinned(
                    &addr,
                    opts.run_cfg.clone(),
                    worker_pubkey,
                    manifest_root,
                )
                .map_err(|e| e.to_string())?;
                let evidence_out = if let Some((wcfg, ev_out)) = worker_auth_cfg {
                    backend.enable_worker_ed448_receipts(wcfg);
                    ev_out
                } else {
                    None
                };
                let trunk = model.worker_weights(false, opts.run_cfg.stream_lm_head);
                if let Some(rec) = backend.worker_auth_recorder_mut() {
                    rec.set_slot_clock(slot_clock.clone());
                    rec.register_model_weights(&trunk);
                }
                backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
                match run_generation(&model, &mut backend, &prompt, opts.max_new, &opts.run_cfg, false, local_lm, None, opts.verifiable_token) {
                    Ok((res, _, proofs)) => {
                        token_proofs = proofs;
                        res
                    }
                    Err(err) => {
                        if let (Some(path), Some(rec)) = (evidence_out.as_deref(), backend.worker_auth_recorder()) {
                            if !rec.pending_disputes().is_empty() {
                                export_pending_worker_ed448_evidence(path, rec.pending_disputes())?;
                            }
                        }
                        return Err(err.to_string());
                    }
                }
            } else {
                let deadline = Duration::from_millis(failover_deadline_ms);
                let hedge_after = failover_hedge_ms.map(Duration::from_millis);
                let primary_pin = expected_mldsa44_pk_hash
                    .ok_or("standby failover needs the primary's ML-DSA-44 pin (--worker-operator or --mldsa44-pin)")?;
                let mut workers = Vec::with_capacity(1 + standbys.len());
                workers.push(
                    TcpDarkPouwStreamWorker::connect_pinned(
                        &addr,
                        opts.run_cfg.clone(),
                        worker_pubkey,
                        primary_pin,
                        manifest_root,
                        Some(deadline),
                    )
                    .map_err(|e| e.to_string())?,
                );
                for sb in &standbys {
                    let pin = match &sb.mldsa44_pin {
                        MldsaPinSource::Given(pin) => *pin,
                        MldsaPinSource::OnChain(operator) => onchain_mldsa44_pin(rpc_url, program_id, operator, &sb.worker_pubkey, None)?,
                    };
                    workers.push(
                        TcpDarkPouwStreamWorker::connect_pinned(
                            &sb.addr,
                            opts.run_cfg.clone(),
                            sb.worker_pubkey,
                            pin,
                            manifest_root,
                            Some(deadline),
                        )
                        .map_err(|e| e.to_string())?,
                    );
                }
                // Resume the channel above every sequence any of these workers already signed,
                // so a restarted client never reuses one (the workers refuse that as equivocation).
                let mut resume_from = 1u64;
                for w in &workers {
                    resume_from = resume_from.max(w.last_signed_seq().map_err(|e| e.to_string())?.saturating_add(1));
                }
                let (client_sk, channel, model_id, slot, fee, max_skew, evidence_out) =
                    match worker_auth_cfg {
                        Some((wcfg, ev_out)) => (
                            wcfg.client_sk,
                            wcfg.channel,
                            wcfg.model_id,
                            wcfg.current_slot,
                            wcfg.fee_per_query,
                            wcfg.max_slot_skew,
                            ev_out,
                        ),
                        None => {
                            let mut seed = [0u8; 57];
                            OsRng.fill_bytes(&mut seed);
                            (Ed448SigningKey::from_seed(seed), [0u8; 32], 1, 0, 0, 64, None)
                        }
                    };
                let failover_cfg = FailoverConfig {
                    params: opts.run_cfg.stream_params(),
                    crs: opts.run_cfg.crs_seed,
                    rows: 1,
                    channel,
                    model_id,
                    fee,
                    max_skew,
                    deadline,
                    suspect_cooldown: Duration::from_secs(30),
                    hedge_after,
                };
                let mut backend = GrieflessBonsaiBackend::new(
                    opts.run_cfg.clone(),
                    failover_cfg,
                    client_sk,
                    workers,
                    slot,
                )
                .map_err(|e| e.to_string())?;
                backend.set_slot_clock(slot_clock.clone());
                backend.set_row_bucket(RowBucket::PowerOfTwo);
                backend.resume_seq(resume_from);
                let trunk = model.worker_weights(false, opts.run_cfg.stream_lm_head);
                backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
                let gen_res = run_generation(
                    &model,
                    &mut backend,
                    &prompt,
                    opts.max_new,
                    &opts.run_cfg,
                    false,
                    local_lm,
                    None,
                    opts.verifiable_token,
                );
                let _ = backend.judge();
                if let Some(path) = evidence_out.as_deref() {
                    if !backend.outbox().is_empty() {
                        let pending: Vec<_> = backend
                            .outbox()
                            .iter()
                            .map(|ev| backend.slash_evidence_to_worker_ed448_pending(ev, None))
                            .collect();
                        export_pending_worker_ed448_evidence(path, &pending)?;
                    }
                }
                let fst = backend.failover_stats();
                failover_summary = Some((
                    fst.failovers,
                    backend.outbox().len(),
                    fst.user_visible_aborts,
                    fst.sketches_retired,
                ));
                let (res, _, proofs) = gen_res.map_err(|e| e.to_string())?;
                token_proofs = proofs;
                res
            }
        }
        BonsaiInferMode::InProcessDev => {
            let dispute_cfg = match &opts.dispute {
                Some(d) => {
                    let client_sk = signing_key(&d.keypair_path.to_string_lossy())?;
                    Some((
                        StreamDisputeConfig {
                            channel: d.channel.unwrap_or_default(),
                            model_id: d.model_id.unwrap_or(1),
                            fee_per_query: d.fee.unwrap_or_default(),
                            client_sk,
                            current_slot: d.min_slot,
                            max_slot_skew: 64,
                            expected_mldsa44_pk_hash,
                            retain_honest_evidence: false,
                        },
                        d.evidence_out.clone(),
                    ))
                }
                None => None,
            };
            if opts.bsgs {
                let mut bsgs_backend =
                    crate::bonsai_engine::InProcessBsgsStreamReinsPireBackend::new(opts.run_cfg.clone())
                        .map_err(|e| e.to_string())?;
                if let Some((dcfg, _)) = dispute_cfg {
                    let dev_worker_sk = SigningKey::from_bytes(&[0xD5; 32]);
                    bsgs_backend = bsgs_backend.with_dispute_recording(dcfg, dev_worker_sk);
                }
                let stream_lm_head = opts.run_cfg.stream_lm_head
                    || opts.prove_mode == crate::verifiable_math::ProveMode::Stapled;
                let trunk = model.worker_weights(true, stream_lm_head);
                for &w in &trunk {
                    bsgs_backend.prepare_weight(w).map_err(|e| e.to_string())?;
                }
                if opts.prove_mode == crate::verifiable_math::ProveMode::Stapled {
                    let (res, _bsgs_inner) = run_stapled_generation(
                        &model,
                        bsgs_backend,
                        &prompt,
                        opts.max_new,
                        &opts.run_cfg,
                        "bsgs",
                    )
                    .map_err(|(e, _)| e)?;
                    res
                } else {
                    let (res, _, proofs) = run_generation(
                        &model,
                        &mut bsgs_backend,
                        &prompt,
                        opts.max_new,
                        &opts.run_cfg,
                        false,
                        local_lm,
                        None,
                        opts.verifiable_token,
                    )
                    .map_err(|e| e.to_string())?;
                    token_proofs = proofs;
                    res
                }
            } else {
                let mut backend = InProcessStreamReinsPireBackend::new(opts.run_cfg.clone());
                let evidence_out = if let Some((dcfg, ev_out)) = dispute_cfg {
                    let dev_worker_sk = SigningKey::from_bytes(&[0xD5; 32]);
                    backend.enable_dispute_recording(dcfg, dev_worker_sk);
                    ev_out
                } else {
                    None
                };
                let stream_lm_head = opts.run_cfg.stream_lm_head
                    || opts.prove_mode == crate::verifiable_math::ProveMode::Stapled;
                let trunk = model.worker_weights(true, stream_lm_head);
                if let Some(rec) = backend.dispute_recorder_mut() {
                    rec.register_model_weights(&trunk);
                }
                backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
                if opts.prove_mode == crate::verifiable_math::ProveMode::Stapled {
                    match run_stapled_generation(
                        &model,
                        backend,
                        &prompt,
                        opts.max_new,
                        &opts.run_cfg,
                        "stream",
                    ) {
                        Ok((res, _inner)) => res,
                        Err((err, mut inner)) => {
                            if let (Some(path), Some(rec)) = (evidence_out.as_deref(), inner.dispute_recorder()) {
                                if !rec.pending_disputes().is_empty() {
                                    export_pending_dispute_evidence(path, rec.pending_disputes())?;
                                }
                            }
                            if let Some(d) = &opts.dispute {
                                if let Some(drive) = &d.drive {
                                    drive_pending_disputes_on_chain(
                                        rpc_url,
                                        program_id,
                                        drive,
                                        d.min_slot,
                                        IN_PROCESS_DISPUTE_MAX_SLOT_SKEW,
                                        &mut inner,
                                        &trunk,
                                    )?;
                                }
                            }
                            return Err(err);
                        }
                    }
                } else {
                    match run_generation(&model, &mut backend, &prompt, opts.max_new, &opts.run_cfg, false, local_lm, None, opts.verifiable_token) {
                        Ok((res, _, proofs)) => {
                            token_proofs = proofs;
                            res
                        }
                        Err(err) => {
                            if let (Some(path), Some(rec)) = (evidence_out.as_deref(), backend.dispute_recorder()) {
                                if !rec.pending_disputes().is_empty() {
                                    export_pending_dispute_evidence(path, rec.pending_disputes())?;
                                }
                            }
                            if let Some(d) = &opts.dispute {
                                if let Some(drive) = &d.drive {
                                    drive_pending_disputes_on_chain(
                                        rpc_url,
                                        program_id,
                                        drive,
                                        d.min_slot,
                                        IN_PROCESS_DISPUTE_MAX_SLOT_SKEW,
                                        &mut backend,
                                        &trunk,
                                    )?;
                                }
                            }
                            return Err(err.to_string());
                        }
                    }
                }
            }
        }
    };

    println!(
        "bonsai-infer OK | model={} layers={} tier={} chunk_w={} act_bits={} queries={} limbs={} sk_reads={} receipts={} stream_receipts={} setup_ms={:.0} prestage_ms={:.0} infer_ms={:.0}",
        model.config.name,
        model.config.num_layers,
        opts.run_cfg.security.name(),
        opts.run_cfg.chunk_w,
        opts.run_cfg.act_bits,
        conf.stats.stream_queries,
        conf.stats.total_limbs,
        conf.stats.sk_reads,
        conf.stats.verified_receipts,
        conf.stats.verified_stream_receipts,
        conf.stats.setup_ms,
        conf.stats.prestage_ms,
        conf.stats.infer_ms
    );
    if let Some((failovers, outbox_len, aborts, sketches_retired)) = failover_summary {
        println!(
            "griefless-pool | failovers={failovers} slash_outbox={outbox_len} user_visible_aborts={aborts} sketches_retired={sketches_retired}"
        );
    }
    if let Some(summary) = packed_summary {
        println!("{summary}");
        print_step_reports(&conf.steps, "worker_scan", "worker_mask_pack");
    }
    if let Some(ref cs) = conveyor_stats {
        print_conveyor_stats(cs);
    }
    println!("prompt_tokens={:?}", conf.prompt_tokens);
    println!("generated_tokens={:?}", conf.generated_tokens);
    if let Some(ref txt) = conf.text {
        println!("text={txt:?}");
    }
    if let Some(mode) = opts.verifiable_token {
        print_token_proofs(mode, &token_proofs);
    }
    if opts.verify_fp32 {
        let mut fp32 = ClearFp32Backend::default();
        let ref_res = generate_greedy(&model, &mut fp32, &prompt, opts.max_new, &opts.run_cfg, true, None)
            .map_err(|e| e.to_string())?;
        let cos = cosine_f32(&ref_res.final_logits, &conf.final_logits);
        let exact = ref_res.generated_tokens == conf.generated_tokens;
        println!("verify-fp32 | exact_top1_parity={exact} final_logit_cosine={cos:.6}");
        if !exact || cos <= 0.9999 {
            return Err(format!(
                "verify-fp32 failed: exact={exact} cos={cos:.6} ref={:?} conf={:?}",
                ref_res.generated_tokens, conf.generated_tokens
            ));
        }
    }
    Ok(())
}

/// One `verifiable-token` line per emitted token: index, token id, activation digest, logit digest.
fn print_token_proofs(mode: VerifiableTokenMode, proofs: &[VerifiableTokenProof]) {
    println!("verifiable-token | mode={mode:?} tokens={}", proofs.len());
    for (i, p) in proofs.iter().enumerate() {
        println!(
            "verifiable-token {i} | token={} activation_digest={} logit_digest={}",
            p.token_id,
            hex_encode(&p.activation_digest),
            hex_encode(&p.logit_digest),
        );
    }
}

fn bonsai_reference(mut args: Flags) -> Result<(), String> {
    let mut gguf: Option<PathBuf> = None;
    let mut tokens_opt: Option<Vec<u32>> = None;
    let mut max_new = 8usize;
    let mut mtp_tokens: Option<usize> = None;
    while let Some(f) = args.next() {
        match f.as_str() {
            "--gguf" => gguf = Some(PathBuf::from(args.value(&f)?)),
            "--tokens" => tokens_opt = Some(parse_token_csv(&args.value(&f)?)?),
            "--max-new" => max_new = args.parsed(&f)?,
            "--mtp" => {
                let t = args.parsed(&f)?;
                check_mtp_tokens(t)?;
                mtp_tokens = Some(t);
            }
            "--verifiable-token" => {
                return Err(
                    "bonsai-reference runs the ExactFp32 GDN platform-math reference; --verifiable-token is a bonsai-infer mode".into(),
                );
            }
            other => return Err(format!("unknown flag for bonsai-reference: {other}")),
        }
    }
    let gguf = need(gguf, "--gguf")?;
    let model = BonsaiGgufModel::load(&gguf, true).map_err(|e| e.to_string())?;
    let prompt = tokens_opt.unwrap_or_else(|| default_bonsai_prompt(&model));
    let mut fp32 = ClearFp32Backend::default();
    let cfg = BonsaiRunConfig::default();
    let (res, conveyor_stats, _) =
        run_generation(&model, &mut fp32, &prompt, max_new, &cfg, true, None, mtp_tokens, None)
            .map_err(|e| e.to_string())?;
    println!(
        "bonsai-reference OK | model={} layers={} infer_ms={:.0}",
        model.config.name, model.config.num_layers, res.stats.infer_ms
    );
    print_step_reports(&res.steps, "projection", "prestage");
    if let Some(ref cs) = conveyor_stats {
        print_conveyor_stats(cs);
    }
    println!("prompt_tokens={:?}", res.prompt_tokens);
    println!("generated_tokens={:?}", res.generated_tokens);
    if let Some(ref txt) = res.text {
        println!("text={txt:?}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flags(args: &[&str]) -> Flags {
        Flags(args.iter().map(|s| (*s).to_string()).collect::<Vec<_>>().into_iter())
    }

    #[test]
    fn cli_total_handles_only_unified_bonsai_subcommands() {
        assert!(handles("bonsai-infer"));
        assert!(handles("bonsai-reference"));
        assert!(handles("bonsai-audit"));
        for removed in [
            "shard-serve",
            "quorum-query",
            "chat-export",
            "chat-serve",
            "chat-query",
            "chat-reference",
        ] {
            assert!(!handles(removed), "legacy subcommand {removed} must be purged");
        }
    }

    #[test]
    fn stapled_generation_respects_max_new() {
        let parse = |n| parse_bonsai_infer_args(flags(&[
            "--gguf", "m.gguf", "--in-process-dev", "--prove=stapled", "--max-new", n,
        ]));
        assert!(parse("0").unwrap_err().contains("--max-new"));
        assert_eq!(parse("1").unwrap().max_new, 1);
    }

    #[test]
    fn dispute_exports_replace_privately_or_leave_prior_evidence_intact() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("proof.json");
        let tmp = dir.path().join(format!(".proof.json.{}.tmp", std::process::id()));
        for ed448 in [false, true] {
            let export = || if ed448 {
                export_pending_worker_ed448_evidence(&path, &[])
            } else {
                export_pending_dispute_evidence(&path, &[])
            };
            std::fs::write(&path, b"[1]").unwrap();
            std::fs::create_dir(&tmp).unwrap();
            assert!(export().is_err());
            assert_eq!(std::fs::read(&path).unwrap(), b"[1]");
            std::fs::remove_dir(&tmp).unwrap();
            export().unwrap();
            assert_eq!(std::fs::read(&path).unwrap(), b"[]");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o077, 0);
            }
        }
    }

    #[test]
    fn query_admission_rejects_unsupported_remote_bonsai_modes() {
        for mode in ["--bsgs", "--prove=stapled", "--prove=four-russians"] {
            let args = flags(&["--gguf", "missing.gguf", "--worker", "unreachable", mode]);
            let err = parse_bonsai_infer_args(args).unwrap_err();
            assert!(err.contains("requires --in-process-dev"), "{err}");
        }
        let args = flags(&[
            "--gguf", "m.gguf", "--in-process-dev", "--bsgs", "--dispute-keypair", "k",
            "--dispute-evidence-out", "evidence.json",
        ]);
        let err = parse_bonsai_infer_args(args).unwrap_err();
        assert!(err.contains("--dispute-evidence-out"), "{err}");
    }

    #[test]
    fn bonsai_infer_verifiable_token_selects_portable_mode_and_refuses_platform_math_paths() {
        let plain = parse_bonsai_infer_args(flags(&["--gguf", "m.gguf", "--in-process-dev"])).unwrap();
        assert_eq!(plain.verifiable_token, None);
        let opts =
            parse_bonsai_infer_args(flags(&["--gguf", "m.gguf", "--in-process-dev", "--verifiable-token"])).unwrap();
        assert_eq!(opts.verifiable_token, Some(VerifiableTokenMode::ChunkBuf));

        let err = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--verifiable-token",
            "--verify-fp32",
        ]))
        .unwrap_err();
        assert!(err.contains("--verify-fp32"), "{err}");

        let pk_hex = hex_encode(&Ed448SigningKey::from_seed([0x11u8; 57]).verifying_key().0);
        let packed_mtp = ["--gguf", "m.gguf", "--worker", "127.0.0.1:9100", "--worker-pubkey", &pk_hex, "--packed-gpu", "4", "--mtp", "2"];
        parse_bonsai_infer_args(flags(&packed_mtp)).expect("--mtp alone is admissible");
        let mut with_vt = packed_mtp.to_vec();
        with_vt.push("--verifiable-token");
        let err = parse_bonsai_infer_args(flags(&with_vt)).unwrap_err();
        assert!(err.contains("--mtp"), "{err}");

        let err = bonsai_reference(flags(&["--gguf", "m.gguf", "--verifiable-token"])).unwrap_err();
        assert!(err.contains("bonsai-infer mode"), "{err}");

        // `--prove=stapled`, `--prove stapled`, and `--bsgs` parse cleanly; invalid `--prove` fails.
        let stapled_eq = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--prove=stapled",
            "--bsgs",
        ]))
        .unwrap();
        assert_eq!(stapled_eq.prove_mode, crate::verifiable_math::ProveMode::Stapled);
        assert!(stapled_eq.bsgs);
        let stapled_sp = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--prove",
            "stapled",
        ]))
        .unwrap();
        assert_eq!(stapled_sp.prove_mode, crate::verifiable_math::ProveMode::Stapled);
        assert!(!stapled_sp.bsgs);
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--prove=invalid-mode",
        ]))
        .is_err());
    }

    #[test]
    fn bonsai_infer_requires_pinned_worker_by_default_and_gates_in_process_dev() {
        let pk_expected = Ed448SigningKey::from_seed([0x11u8; 57]).verifying_key().0;
        let pk_hex = hex_encode(&pk_expected);
        assert_eq!(pk_hex.len(), 114);

        // Default invocation without --worker or --in-process-dev MUST fail (never silently run local!).
        assert!(parse_bonsai_infer_args(flags(&["--gguf", "m.gguf"])).is_err());

        // Remote worker without --worker-pubkey MUST fail (pinning is mandatory!).
        if std::env::var_os("DPW_WORKER_PUBKEY").is_none() {
            assert!(
                parse_bonsai_infer_args(flags(&["--gguf", "m.gguf", "--worker", "127.0.0.1:9100"])).is_err()
            );
        }

        // Legacy 64-hex Ed25519 pubkey or non-canonical 114-hex Ed448 bytes MUST fail closed!
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &"11".repeat(32),
        ]))
        .is_err());
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &"11".repeat(57),
        ]))
        .is_err());

        // Combining --in-process-dev with --worker MUST fail.
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--in-process-dev",
        ]))
        .is_err());

        // Invalid --chunk-w MUST fail at CLI parse time.
        assert!(
            parse_bonsai_infer_args(flags(&["--gguf", "m.gguf", "--in-process-dev", "--chunk-w", "0"])).is_err()
        );

        // Valid remote worker + pinned 57-byte Ed448 pubkey succeeds.
        let remote = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
        ]))
        .expect("remote worker with pinned Ed448 pubkey");
        assert!(remote.run_cfg.stream_lm_head, "remote workers stream the vocabulary projection by default");
        assert_eq!(
            remote.mode,
            BonsaiInferMode::RemoteWorker {
                addr: "127.0.0.1:9100".into(),
                worker_pubkey: pk_expected,
                standbys: Vec::new(),
                failover_deadline_ms: 30_000,
                failover_hedge_ms: None,
                packed_gpu_rows: None,
                manifest_root: None,
            }
        );

        // Repeatable --standby-worker + --standby-worker-pubkey pairs parse cleanly.
        let sb1_pk = Ed448SigningKey::from_seed([0x22u8; 57]).verifying_key().0;
        let sb2_pk = Ed448SigningKey::from_seed([0x33u8; 57]).verifying_key().0;
        let sb1_hex = hex_encode(&sb1_pk);
        let sb2_hex = hex_encode(&sb2_pk);
        let pooled = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--standby-worker",
            "127.0.0.1:9101",
            "--standby-worker-pubkey",
            &sb1_hex,
            "--standby-worker",
            "127.0.0.1:9102",
            "--standby-worker-pubkey",
            &sb2_hex,
            "--mldsa44-pin",
            &"11".repeat(32),
            "--standby-mldsa44-pin",
            &"22".repeat(32),
            "--standby-worker-operator",
            "Operator33",
            "--failover-deadline-ms",
            "15000",
            "--failover-hedge-ms",
            "250",
        ]))
        .expect("repeatable standby workers parse cleanly");
        assert_eq!(
            pooled.mode,
            BonsaiInferMode::RemoteWorker {
                addr: "127.0.0.1:9100".into(),
                worker_pubkey: pk_expected,
                standbys: vec![
                    StandbyWorkerEndpoint {
                        addr: "127.0.0.1:9101".into(),
                        worker_pubkey: sb1_pk,
                        mldsa44_pin: MldsaPinSource::Given([0x22; 32]),
                    },
                    StandbyWorkerEndpoint {
                        addr: "127.0.0.1:9102".into(),
                        worker_pubkey: sb2_pk,
                        mldsa44_pin: MldsaPinSource::OnChain("Operator33".into()),
                    },
                ],
                failover_deadline_ms: 15_000,
                failover_hedge_ms: Some(250),
                manifest_root: None,
                packed_gpu_rows: None,
            }
        );

        // A standby without its own ML-DSA-44 pin is refused, even with the primary pinned.
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--mldsa44-pin",
            &"11".repeat(32),
            "--standby-worker",
            "127.0.0.1:9101",
            "--standby-worker-pubkey",
            &sb1_hex,
        ]))
        .is_err());

        // Unpinned --standby-worker without matching --standby-worker-pubkey MUST fail closed!
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--standby-worker",
            "127.0.0.1:9101",
        ]))
        .is_err());

        // Combining --standby-worker with --in-process-dev MUST fail closed!
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--standby-worker",
            "127.0.0.1:9101",
            "--standby-worker-pubkey",
            &sb1_hex,
        ]))
        .is_err());

        // Zero failover deadline or hedge MUST fail closed!
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--failover-deadline-ms",
            "0",
        ]))
        .is_err());
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--failover-hedge-ms",
            "0",
        ]))
        .is_err());

        // Explicit --in-process-dev succeeds for local development.
        let dev = parse_bonsai_infer_args(flags(&["--gguf", "m.gguf", "--in-process-dev"]))
            .expect("explicit --in-process-dev");
        assert_eq!(dev.mode, BonsaiInferMode::InProcessDev);
        assert!(!dev.run_cfg.stream_lm_head, "in-process synthetic runs keep the client-local default");
        assert!(dev.dispute.is_none());

        // --dispute-evidence-out without --dispute-keypair MUST fail closed.
        let ch_hex = "aa".repeat(32);
        assert!(parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--dispute-evidence-out",
            "ev.json",
        ]))
        .is_err());

        // Tab payment and the MTP conveyor ride on the packed GPU path only.
        let packed = |extra: &[&str]| {
            let mut v = vec!["--gguf", "m.gguf", "--worker", "127.0.0.1:9100", "--worker-pubkey", &pk_hex];
            v.extend_from_slice(extra);
            parse_bonsai_infer_args(flags(&v))
        };
        let pin_hex = "ab".repeat(32);
        let paid = packed(&[
            "--packed-gpu", "8", "--mtp", "8", "--tab-session", "tab.session", "--tab-fee", "25",
            "--tab-window", "8", "1000", "--tab-voucher-out", "v.hex", "--dispute-keypair", "client.ed448", "--mldsa44-pin", &pin_hex,
        ])
        .expect("paid packed GPU run");
        // Fable #4: paying without recourse is refused (no QAUTH, or no operator ML-DSA-44 pin).
        assert!(packed(&["--worker-operator", "operator", "--mldsa44-pin", &pin_hex])
            .unwrap_err().contains("exactly one"));
        let no_qauth = packed(&["--packed-gpu", "8", "--tab-session", "tab.session", "--mldsa44-pin", &pin_hex]);
        assert!(no_qauth.unwrap_err().contains("--dispute-keypair"));
        let no_pin = packed(&["--packed-gpu", "8", "--tab-session", "tab.session", "--dispute-keypair", "client.ed448"]);
        assert!(no_pin.unwrap_err().contains("ML-DSA-44"));
        assert!(paid.run_cfg.stream_lm_head);
        for opt_out in ["--local-cpu-lm-head", "--no-stream-lm-head"] {
            let local = packed(&[opt_out]).expect("explicit client-local lm_head");
            assert!(!local.run_cfg.stream_lm_head, "{opt_out} must override the remote default");
        }
        let streamed_dev = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--in-process-dev",
            "--stream-lm-head",
        ]))
        .expect("explicit in-process streamed lm_head");
        assert!(streamed_dev.run_cfg.stream_lm_head);
        assert_eq!(
            paid.tab,
            Some(BonsaiTabCliOpts {
                session: PathBuf::from("tab.session"),
                fee_per_query: Some(25),
                window: Some((8, 1000)),
                sync_lease_ticks: DEFAULT_TAB_SYNC_LEASE_TICKS,
                voucher_out: Some(PathBuf::from("v.hex")),
            })
        );
        assert_eq!(paid.mtp_tokens, Some(8));
        assert!(packed(&["--packed-gpu", "8", "--tab-window", "1", "10"]).is_err());
        assert!(packed(&["--tab-window", "0", "100"]).unwrap_err().contains("positive"));
        assert!(packed(&["--tab-session", "tab.session"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--tab-fee", "25"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--tab-session", "t", "--tab-fee", "0", "--dispute-keypair", "k", "--mldsa44-pin", &pin_hex]).is_err());
        assert!(packed(&["--mtp", "4"]).is_err());
        assert!(packed(&["--packed-gpu", "4", "--mtp", "8"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--mtp", "1"]).is_err());

        let strict_cache = packed(&["--packed-gpu", "8", "--dsketch", "model.dsketch"])
            .expect("strict DRGSKT04 cache");
        assert_eq!(strict_cache.dsketch, Some(PathBuf::from("model.dsketch")));
        assert_eq!(strict_cache.dsketch_cache, None);
        let auto_cache = packed(&["--packed-gpu", "4", "--dsketch-cache", "auto.dsketch"])
            .expect("automatic DRGSKT04 cache");
        assert_eq!(auto_cache.dsketch_cache, Some(PathBuf::from("auto.dsketch")));
        assert!(packed(&["--dsketch", "model.dsketch"]).is_err());
        assert!(packed(&["--dsketch-cache", "auto.dsketch"]).is_err());
        assert!(packed(&[
            "--packed-gpu", "8", "--dsketch", "model.dsketch", "--dsketch-cache", "auto.dsketch",
        ])
        .is_err());

        // `--sketch-bank`: packed mode only, never with another cache, and only with stream receipts.
        let bank = packed(&[
            "--packed-gpu", "8", "--sketch-bank", "bank.dsketch", "--sketch-bank-slots", "4",
            "--dispute-keypair", "client.ed448", "--sketch-keyfile", "client.key",
        ])
        .expect("sketch-bank run");
        assert_eq!(bank.sketch_bank, Some(PathBuf::from("bank.dsketch")));
        assert_eq!(bank.sketch_bank_slots, 4);
        assert_eq!(bank.sketch_keyfile, Some(PathBuf::from("client.key")));
        let default_slots = packed(&["--packed-gpu", "8", "--sketch-bank", "b", "--dispute-keypair", "k"]).unwrap();
        assert_eq!(default_slots.sketch_bank_slots, DEFAULT_SKETCH_BANK_SLOTS);
        assert!(packed(&["--packed-gpu", "8", "--sketch-bank", "b"]).unwrap_err().contains("--dispute-keypair"));
        assert!(packed(&["--sketch-bank", "b", "--dispute-keypair", "k"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--sketch-bank", "b", "--dsketch", "m", "--dispute-keypair", "k"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--sketch-bank", "b", "--sketch-bank-slots", "65", "--dispute-keypair", "k"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--sketch-bank-slots", "4"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--sketch-keyfile", "client.key"]).is_err());

        // Valid Dispute58 flags parse cleanly on remote worker mode.
        let with_d58 = parse_bonsai_infer_args(flags(&[
            "--gguf",
            "m.gguf",
            "--worker",
            "127.0.0.1:9100",
            "--worker-pubkey",
            &pk_hex,
            "--dispute-keypair",
            "client.json",
            "--channel",
            &ch_hex,
            "--model-id",
            "7",
            "--min-slot",
            "12345",
            "--fee",
            "500",
            "--dispute-evidence-out",
            "ev.json",
        ]))
        .expect("valid Dispute58 flags");
        assert_eq!(
            with_d58.dispute,
            Some(BonsaiDisputeCliOpts {
                keypair_path: PathBuf::from("client.json"),
                channel: Some([0xAA; 32]),
                model_id: Some(7),
                min_slot: 12345,
                fee: Some(500),
                evidence_out: Some(PathBuf::from("ev.json")),
                drive: None,
            })
        );
    }
}
