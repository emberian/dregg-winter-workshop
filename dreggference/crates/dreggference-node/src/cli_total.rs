// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Command line for confidential Ternary Bonsai 2.5 inference (`bonsai-infer`, `bonsai-reference`).

use std::path::PathBuf;
use std::str::FromStr;
use std::time::Duration;

use dregg_id::ed448::Ed448SigningKey;
use ed25519_dalek::SigningKey;
use rand_core::{OsRng, RngCore};

use dreggference_wire::tab_voucher::DEFAULT_MAX_STEP_TICKS;

use crate::bonsai_engine::{
    cosine_f32, dpw_worker_pubkey_from_env, generate_greedy, parse_dpw_worker_pubkey_hex,
    BonsaiGenerationResult, BonsaiGgufModel, BonsaiProjStats, BonsaiProjectionBackend,
    BonsaiRunConfig, BonsaiStepReport, ClearFp32Backend, GrieflessBonsaiBackend,
    InProcessStreamReinsPireBackend, PendingWorkerEd448Evidence, StreamDisputeConfig,
    TcpDarkPouwStreamWorker, TcpDarkPouwWorkerBackend, WorkerEd448AuthConfig,
};
use crate::chain::load_keypair_file;
use crate::channel::{hex_decode_fixed, hex_encode, PqTabPayer};
use crate::dpw_packed_gpu::{DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedTabPayer};
use crate::gguf_import::ScaleQuantMode;
use crate::inference::{InferenceError, SecurityTier};
use crate::mtp_conveyor::{
    generate_speculative_blk64, MtpConveyorConfig, MtpConveyorStats, VerifyMode,
    MAX_SPECULATIVE_TOKENS,
};
use crate::stream_failover::FailoverConfig;

pub const USAGE: &str = r#"
CONFIDENTIAL TERNARY BONSAI 2.5 (PTQ1_0 GGUF, ChunkBuf W=32 GDN + GQA + blk.64 MTP):
  bonsai-infer           --gguf FILE --worker HOST:PORT --worker-pubkey HEX114
                         [--standby-worker HOST:PORT --standby-worker-pubkey HEX114]...
                         [--failover-deadline-ms N] [--failover-hedge-ms N]
                         [--pin-manifest-root HEX] [--tokens ID1,ID2,...] [--max-new 8]
                         [--security 80|128] [--chunk-w 8|16|32] [--act-bits 8|10]
                         [--packed-gpu 1|2|4|8 [--mtp T]
                          [--tab-session FILE [--tab-fee N] [--tab-voucher-out FILE]]]
                         [--stream-lm-head] [--verify-fp32]
                         [--dispute-keypair KP [--channel HEX] [--model-id N] [--min-slot N]
                          [--fee N] [--dispute-evidence-out FILE]]
                         [--in-process-dev]
                         Run end-to-end confidential StreamReinsPIRe Bonsai 2.5 inference over DPW1 TCP
                         to a pinned remote Ed448 worker (requires --worker + 114-hex --worker-pubkey or
                         DPW_WORKER_PUBKEY by default; pass --in-process-dev explicitly for local
                         in-process development). Repeat --standby-worker + --standby-worker-pubkey to
                         enable GrieflessStreamWorkerPool failover across warm standbys with automatic
                         slashing outbox. Pass --dispute-keypair to sign Ed448 DRGCHN/QAUTH/v1
                         authorizations (291 B), verify Ed448 DRGCHN/SRCPT/v1 WorkerStreamReceipts
                         (371 B), and export evidence JSON on any pre-decrypt sketch rejection.
                         Pass --packed-gpu R to run every trunk projection as an S4 multi-row packed
                         GPU query (R activation rows per ring) on one pinned worker. With
                         --tab-session FILE (written by open-tab) the worker is paid from that
                         DRGTAB01 escrow: its PayWord verifier is registered on the worker, every
                         packed query that passes its pre-decrypt check owes --tab-fee atomic units
                         (default: the escrow's unit price, one tick per query), each release is
                         recorded in FILE before its DTIK0001 tick is sent, and the run ends by
                         printing the DVCH0001 voucher for every tick released (hex, also written
                         to --tab-voucher-out) after checking it against the escrow's claim rule.
                         --mtp T (2..=8, T <= R) decodes through the blk.64 MTP speculative
                         conveyor with exact greedy verification (models with an MTP head).
  bonsai-reference       --gguf FILE [--tokens ID1,ID2,...] [--max-new 8] [--mtp T]
                         Run cleartext exact FP32 Bonsai 2.5 reference inference directly on a PTQ1_0 GGUF.
"#;

pub fn handles(sub: &str) -> bool {
    matches!(sub, "bonsai-infer" | "bonsai-reference")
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

pub fn run(sub: &str, _rpc_url: &str, _program_id: Option<&str>, args: Vec<String>) -> Result<(), String> {
    let args = Flags(args.into_iter());
    match sub {
        "bonsai-infer" => bonsai_infer(args),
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
    channel: [u8; 32],
    model_id: u64,
    min_slot: u64,
    fee: u64,
    evidence_out: Option<PathBuf>,
}

/// Payment of a `--packed-gpu` run from a `DRGTAB01` escrow session file.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BonsaiTabCliOpts {
    session: PathBuf,
    /// Atomic units owed per verified packed query (`None`: the escrow's unit price).
    fee_per_query: Option<u64>,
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
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct StandbyWorkerEndpoint {
    addr: String,
    worker_pubkey: [u8; 57],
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
    let mut worker_addr: Option<String> = None;
    let mut worker_pk: Option<[u8; 57]> = None;
    let mut standby_addrs: Vec<String> = Vec::new();
    let mut standby_pks: Vec<[u8; 57]> = Vec::new();
    let mut failover_deadline_ms: Option<u64> = None;
    let mut failover_hedge_ms: Option<u64> = None;
    let mut packed_gpu_rows: Option<usize> = None;
    let mut manifest_root: Option<[u8; 32]> = None;
    let mut dispute_kp: Option<PathBuf> = None;
    let mut dispute_channel: Option<[u8; 32]> = None;
    let mut dispute_model_id = 1u64;
    let mut dispute_min_slot = 0u64;
    let mut dispute_fee = 0u64;
    let mut dispute_evidence_out: Option<PathBuf> = None;
    let mut in_process_dev = false;
    let mut verify_fp32 = false;
    let mut tab_session: Option<PathBuf> = None;
    let mut tab_fee: Option<u64> = None;
    let mut tab_voucher_out: Option<PathBuf> = None;
    let mut mtp_tokens: Option<usize> = None;

    while let Some(f) = args.next() {
        match f.as_str() {
            "--gguf" => gguf = Some(PathBuf::from(args.value(&f)?)),
            "--tokens" => tokens_opt = Some(parse_token_csv(&args.value(&f)?)?),
            "--max-new" => max_new = args.parsed(&f)?,
            "--security" => {
                run_cfg.security = SecurityTier::parse_bits(args.parsed(&f)?).map_err(|e| e.to_string())?;
            }
            "--chunk-w" => run_cfg.chunk_w = args.parsed(&f)?,
            "--act-bits" => run_cfg.act_bits = args.parsed(&f)?,
            "--packed-gpu" => packed_gpu_rows = Some(args.parsed(&f)?),
            "--tab-session" => tab_session = Some(PathBuf::from(args.value(&f)?)),
            "--tab-fee" => tab_fee = Some(args.parsed(&f)?),
            "--tab-voucher-out" => tab_voucher_out = Some(PathBuf::from(args.value(&f)?)),
            "--mtp" => mtp_tokens = Some(args.parsed(&f)?),
            "--no-decayed-ef" => run_cfg.decayed_ef = false,
            "--stream-lm-head" => run_cfg.stream_lm_head = true,
            "--worker" | "--worker-tcp" => worker_addr = Some(args.value(&f)?),
            "--worker-pubkey" | "--pin-worker-pubkey" => {
                worker_pk = Some(parse_dpw_worker_pubkey_hex(&args.value(&f)?).map_err(|e| e.to_string())?);
            }
            "--standby-worker" => standby_addrs.push(args.value(&f)?),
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
            "--model-id" => dispute_model_id = args.parsed(&f)?,
            "--min-slot" => dispute_min_slot = args.parsed(&f)?,
            "--fee" => dispute_fee = args.parsed(&f)?,
            "--dispute-evidence-out" => dispute_evidence_out = Some(PathBuf::from(args.value(&f)?)),
            "--in-process-dev" => in_process_dev = true,
            "--verify-fp32" => verify_fp32 = true,
            other => return Err(format!("unknown flag for bonsai-infer: {other}")),
        }
    }

    let gguf = need(gguf, "--gguf")?;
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
    let dispute = match dispute_kp {
        Some(keypair_path) => Some(BonsaiDisputeCliOpts {
            keypair_path,
            channel: dispute_channel.unwrap_or([0u8; 32]),
            model_id: dispute_model_id,
            min_slot: dispute_min_slot,
            fee: dispute_fee,
            evidence_out: dispute_evidence_out,
        }),
        None => {
            if dispute_channel.is_some() || dispute_evidence_out.is_some() {
                return Err(
                    "--channel and --dispute-evidence-out require --dispute-keypair to enable Dispute58 QAUTH + SignedStreamReceipt recording".into(),
                );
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
        let standbys = standby_addrs
            .into_iter()
            .zip(standby_pks)
            .map(|(addr, worker_pubkey)| StandbyWorkerEndpoint { addr, worker_pubkey })
            .collect::<Vec<_>>();
        if let Some(r) = packed_gpu_rows {
            if !matches!(r, 1 | 2 | 4 | 8) {
                return Err("--packed-gpu takes a packing factor R in {1, 2, 4, 8}".into());
            }
            if !standbys.is_empty() || dispute_kp_given {
                return Err(
                    "--packed-gpu drives one pinned worker; it cannot be combined with --standby-worker or --dispute-keypair".into(),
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
    let tab = match tab_session {
        Some(session) => {
            if packed_rows.is_none() {
                return Err("--tab-session pays a --packed-gpu worker; pass --packed-gpu R".into());
            }
            if tab_fee == Some(0) {
                return Err("--tab-fee must be > 0".into());
            }
            Some(BonsaiTabCliOpts {
                session,
                fee_per_query: tab_fee,
                voucher_out: tab_voucher_out,
            })
        }
        None => {
            if tab_fee.is_some() || tab_voucher_out.is_some() {
                return Err("--tab-fee and --tab-voucher-out require --tab-session FILE".into());
            }
            None
        }
    };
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
    })
}

fn check_mtp_tokens(t: usize) -> Result<(), String> {
    if (2..=MAX_SPECULATIVE_TOKENS).contains(&t) {
        Ok(())
    } else {
        Err(format!("--mtp takes a round width T in 2..={MAX_SPECULATIVE_TOKENS}"))
    }
}

/// Greedy decoding on `backend`: sequential, or with `mtp = Some(T)` through the `blk.64` MTP
/// speculative conveyor under exact greedy verification.
fn run_generation<B: BonsaiProjectionBackend>(
    model: &BonsaiGgufModel,
    backend: &mut B,
    prompt: &[u32],
    max_new: usize,
    run_cfg: &BonsaiRunConfig,
    exact_fp32_gdn: bool,
    local_lm: Option<(ScaleQuantMode, u8)>,
    mtp: Option<usize>,
) -> Result<(BonsaiGenerationResult, Option<MtpConveyorStats>), InferenceError> {
    let Some(spec_tokens) = mtp else {
        return generate_greedy(model, backend, prompt, max_new, run_cfg, exact_fp32_gdn, local_lm)
            .map(|res| (res, None));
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
        std::fs::write(path, format!("{voucher_hex}\n")).map_err(|e| format!("{}: {e}", path.display()))?;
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
    std::fs::write(path, json).map_err(|e| format!("{}: {e}", path.display()))
}

fn export_pending_worker_ed448_evidence(
    path: &std::path::Path,
    pending: &[PendingWorkerEd448Evidence],
) -> Result<(), String> {
    let summaries: Vec<_> = pending.iter().map(|e| e.to_summary()).collect();
    let json = serde_json::to_vec_pretty(&summaries).map_err(|e| e.to_string())?;
    std::fs::write(path, json).map_err(|e| format!("{}: {e}", path.display()))
}

fn bonsai_infer(args: Flags) -> Result<(), String> {
    let opts = parse_bonsai_infer_args(args)?;
    let model = BonsaiGgufModel::load(&opts.gguf, true).map_err(|e| e.to_string())?;
    let prompt = opts.tokens.unwrap_or_else(|| default_bonsai_prompt(&model));
    let local_lm = if opts.run_cfg.stream_lm_head {
        None
    } else {
        Some((ScaleQuantMode::ColMaxNorm7, opts.run_cfg.act_bits))
    };

    let mut failover_summary: Option<(u64, usize, u64, u64)> = None;
    let mut conveyor_stats: Option<MtpConveyorStats> = None;
    let mut packed_summary: Option<String> = None;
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
            let worker_auth_cfg = match &opts.dispute {
                Some(d) => {
                    let client_sk = ed448_signing_key(&d.keypair_path)?;
                    Some((
                        WorkerEd448AuthConfig {
                            channel: d.channel,
                            model_id: d.model_id,
                            fee_per_query: d.fee,
                            client_sk,
                            current_slot: d.min_slot,
                            max_slot_skew: 64,
                            retain_honest_evidence: false,
                        },
                        d.evidence_out.clone(),
                    ))
                }
                None => None,
            };
            if let Some(packed_rows) = packed_gpu_rows {
                let prestage_next_session =
                    opts.mtp_tokens.is_some() || prompt.len() + opts.max_new > packed_rows;
                let mut backend = DpwPackedGpuClient::connect_pinned(
                    &addr,
                    worker_pubkey,
                    DpwPackedGpuConfig {
                        params: opts.run_cfg.stream_params(),
                        crs_seed: opts.run_cfg.crs_seed,
                        packed_rows,
                        act_bits: opts.run_cfg.act_bits,
                        expected_manifest_root: manifest_root,
                        prestage_next_session,
                        ..DpwPackedGpuConfig::default()
                    },
                )
                .map_err(|e| e.to_string())?;
                let mut ticks_at_start = 0u32;
                if let Some(tab) = &opts.tab {
                    let session = PqTabPayer::resume(&tab.session).map_err(|e| e.to_string())?;
                    ticks_at_start = session.released_ticks();
                    let fee = tab.fee_per_query.unwrap_or(session.open_args().unit_price);
                    let payer = DpwPackedTabPayer::new(session, fee).map_err(|e| e.to_string())?;
                    let attached = backend
                        .attach_tab_payer(payer, DEFAULT_MAX_STEP_TICKS)
                        .map_err(|e| e.to_string())?;
                    println!(
                        "tab-attach | session={} ticks_at_start={ticks_at_start} worker_tick={} resynced_ticks={} max_step_ticks={}",
                        tab.session.display(),
                        attached.worker_tick,
                        attached.resynced_ticks,
                        attached.max_step_ticks,
                    );
                }
                let t_setup = std::time::Instant::now();
                let weights = if opts.mtp_tokens.is_some() {
                    model.trunk_weights()
                } else {
                    model.trunk_only_weights()
                };
                for w in weights {
                    backend.prepare_weight(w).map_err(|e| e.to_string())?;
                }
                let setup_ms = t_setup.elapsed().as_secs_f64() * 1e3;
                let generated = run_generation(
                    &model,
                    &mut backend,
                    &prompt,
                    opts.max_new,
                    &opts.run_cfg,
                    false,
                    local_lm,
                    opts.mtp_tokens,
                );
                // Ticks released before a failure are still owed: settle the report either way.
                let settled = match (&opts.tab, backend.tab_payer()) {
                    (Some(tab), Some(payer)) => {
                        report_tab_settlement(payer, ticks_at_start, tab.voucher_out.as_deref())
                    }
                    _ => Ok(()),
                };
                let (res, cs) = generated.map_err(|e| e.to_string())?;
                settled?;
                conveyor_stats = cs;
                let st = DpwPackedGpuClient::stats(&backend);
                packed_summary = Some(format!(
                    "packed-gpu | backend={:?} rows_per_query={packed_rows} weight_registration_ms={setup_ms:.0} sessions_staged={} packed_queries={} rejected_queries={} worker_scan_ms={:.0} worker_mask_wait_ms={:.0} worker_mask_pack_ms={:.0} tab_ticks_released={} tab_ticks_blocked={}",
                    backend.worker_info.backend,
                    st.staged_ksks,
                    st.packed_queries,
                    st.rejected_queries,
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
                let trunk = model.trunk_only_weights();
                if let Some(rec) = backend.worker_auth_recorder_mut() {
                    rec.register_model_weights(&trunk);
                }
                backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
                match generate_greedy(&model, &mut backend, &prompt, opts.max_new, &opts.run_cfg, false, local_lm) {
                    Ok(res) => res,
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
                let mut workers = Vec::with_capacity(1 + standbys.len());
                workers.push(
                    TcpDarkPouwStreamWorker::connect_pinned(
                        &addr,
                        opts.run_cfg.clone(),
                        worker_pubkey,
                        manifest_root,
                        Some(deadline),
                    )
                    .map_err(|e| e.to_string())?,
                );
                for sb in &standbys {
                    workers.push(
                        TcpDarkPouwStreamWorker::connect_pinned(
                            &sb.addr,
                            opts.run_cfg.clone(),
                            sb.worker_pubkey,
                            manifest_root,
                            Some(deadline),
                        )
                        .map_err(|e| e.to_string())?,
                    );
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
                let trunk = model.trunk_only_weights();
                backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
                let gen_res = generate_greedy(
                    &model,
                    &mut backend,
                    &prompt,
                    opts.max_new,
                    &opts.run_cfg,
                    false,
                    local_lm,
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
                gen_res.map_err(|e| e.to_string())?
            }
        }
        BonsaiInferMode::InProcessDev => {
            let dispute_cfg = match &opts.dispute {
                Some(d) => {
                    let client_sk = signing_key(&d.keypair_path.to_string_lossy())?;
                    Some((
                        StreamDisputeConfig {
                            channel: d.channel,
                            model_id: d.model_id,
                            fee_per_query: d.fee,
                            client_sk,
                            current_slot: d.min_slot,
                            max_slot_skew: 64,
                            retain_honest_evidence: false,
                        },
                        d.evidence_out.clone(),
                    ))
                }
                None => None,
            };
            let mut backend = InProcessStreamReinsPireBackend::new(opts.run_cfg.clone());
            let evidence_out = if let Some((dcfg, ev_out)) = dispute_cfg {
                let dev_worker_sk = SigningKey::from_bytes(&[0xD5; 32]);
                backend.enable_dispute_recording(dcfg, dev_worker_sk);
                ev_out
            } else {
                None
            };
            let trunk = model.trunk_weights();
            if let Some(rec) = backend.dispute_recorder_mut() {
                rec.register_model_weights(&trunk);
            }
            backend.prepare_all_parallel(&trunk).map_err(|e| e.to_string())?;
            match generate_greedy(&model, &mut backend, &prompt, opts.max_new, &opts.run_cfg, false, local_lm) {
                Ok(res) => res,
                Err(err) => {
                    if let (Some(path), Some(rec)) = (evidence_out.as_deref(), backend.dispute_recorder()) {
                        if !rec.pending_disputes().is_empty() {
                            export_pending_dispute_evidence(path, rec.pending_disputes())?;
                        }
                    }
                    return Err(err.to_string());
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
            other => return Err(format!("unknown flag for bonsai-reference: {other}")),
        }
    }
    let gguf = need(gguf, "--gguf")?;
    let model = BonsaiGgufModel::load(&gguf, true).map_err(|e| e.to_string())?;
    let prompt = tokens_opt.unwrap_or_else(|| default_bonsai_prompt(&model));
    let mut fp32 = ClearFp32Backend::default();
    let cfg = BonsaiRunConfig::default();
    let (res, conveyor_stats) =
        run_generation(&model, &mut fp32, &prompt, max_new, &cfg, true, None, mtp_tokens)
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
                    },
                    StandbyWorkerEndpoint {
                        addr: "127.0.0.1:9102".into(),
                        worker_pubkey: sb2_pk,
                    },
                ],
                failover_deadline_ms: 15_000,
                failover_hedge_ms: Some(250),
                manifest_root: None,
                packed_gpu_rows: None,
            }
        );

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
        let paid = packed(&[
            "--packed-gpu", "8", "--mtp", "8", "--tab-session", "tab.session", "--tab-fee", "25",
            "--tab-voucher-out", "v.hex",
        ])
        .expect("paid packed GPU run");
        assert_eq!(
            paid.tab,
            Some(BonsaiTabCliOpts {
                session: PathBuf::from("tab.session"),
                fee_per_query: Some(25),
                voucher_out: Some(PathBuf::from("v.hex")),
            })
        );
        assert_eq!(paid.mtp_tokens, Some(8));
        assert!(packed(&["--tab-session", "tab.session"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--tab-fee", "25"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--tab-session", "t", "--tab-fee", "0"]).is_err());
        assert!(packed(&["--mtp", "4"]).is_err());
        assert!(packed(&["--packed-gpu", "4", "--mtp", "8"]).is_err());
        assert!(packed(&["--packed-gpu", "8", "--mtp", "1"]).is_err());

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
                channel: [0xAA; 32],
                model_id: 7,
                min_slot: 12345,
                fee: 500,
                evidence_out: Some(PathBuf::from("ev.json")),
            })
        );
    }
}
