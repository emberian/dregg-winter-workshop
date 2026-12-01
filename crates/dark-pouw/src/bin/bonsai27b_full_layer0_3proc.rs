// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `Ternary Bonsai 2.5 27B` full layer 0 (Gated-DeltaNet + SwiGLU) on three custodian OS processes.
//!
//! The client (this process) tokenizes a real chat-templated prompt with the pack's BPE tokenizer, looks up
//! the real embedding rows, splits them into additive `Fp61` shares and sends one share to each of three
//! custodian processes (`--custodian i`, self-exec), which form a `UnixStream` mesh and evaluate
//! `Embedding -> RMSNorm -> Gated-DeltaNet -> residual -> RMSNorm -> SwiGLU -> residual` on shares
//! ([`layer::run_block`]). Every byte on every socket is counted. The client reconstructs the output and
//! compares it with the `f64` reference forward of the same weights.
//!
//! - Mode A: every projection is evaluated by each custodian on its own share (8 `u8 x s8` byte-limb planes,
//!   0 bytes); products and nonlinearities use dealer-assisted 3PC with one-round vector-payload `DPF` splines.
//!   Every wire carries a MAC share ([`mpc::Au`]); every opening is MAC-checked in a batched per-stage check,
//!   Beaver correlations are sacrificed, and the client checks the output MAC before accepting `y`.
//! - Mode B: as Mode A, but `out_proj` is outsourced to a fourth OS process (miner) as a `Q5` Matrix-LWE
//!   `Dark-PoUW` job ([`modeb`]).
//!
//! - Mode s: as Mode A, but no custodian sees the weights: the client, as model owner, deals the projections
//!   (rotation folded in), `in_proj_a`/`in_proj_b`, the norm weights and the conv taps once as 2-of-3 replicated
//!   shares; every projection stage is an `rss_matmul` batch checked by one Freivalds test, and the vectors enter
//!   through `mul_map` (`bonsai27b_full_layer0_3proc/rss.rs`). `A_log`/`dt_bias` (inside the gate spline tables)
//!   are still loaded by every custodian.
//!
//! Usage: `bonsai27b_full_layer0_3proc [--mode a|b|s|as|both] [--threads N] [--t N] [--trace] [--dealer-free] [--trunc-dual] [--spline-dual] [--fold-norm] [--tree chain|tree:W --draft B [--tree-leak-check]] [--json PATH]`
//! (`--norm-defer-in FI`, mode a: the input RMSNorm's scalar multiplies the projection outputs, see `layer::NormDefer`;
//! `--fold-norm`, mode s: the owner folds the RMSNorm and gated-norm weights into the dealt projections, so the norms
//! make no product by a secret weight; `--tree`: the last `B` of the `--t` tokens are a draft tree verified in one pass,
//! compared row by row with the per-path reference, see `layer::Ancestry`)
//! (`--dealer-free`: spline masks and `DPF` keys from `dark_nonlin::dpf_dkg3`, see `bonsai27b_full_layer0_3proc/dealerfree.rs`;
//! `--trunc-dual`: the old two-dealer truncation with its carry check instead of the bit-dealt one; `--spline-dual`: the
//! old two-dealer spline with its tolerance check instead of the bit-dealt one, see `vgates.rs`)
//! `bonsai27b_full_layer0_3proc --suite [--t N] [--json PATH]` runs the malicious-custodian suite: one OS-process
//! run per deviation class with the real checks, and one with the checks it targets disabled.
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

#[path = "bonsai27b_full_layer0_3proc/attn_rns.rs"]
#[allow(dead_code)]
mod attn_rns;
#[path = "bonsai27b_full_layer0_3proc/layer.rs"]
mod layer;
#[path = "bonsai27b_full_layer0_3proc/argmax.rs"]
mod argmax;
#[path = "bonsai27b_full_layer0_3proc/full_run.rs"]
mod full_run;
#[path = "bonsai27b_full_layer0_3proc/model_rns.rs"]
mod model_rns;
#[path = "bonsai27b_full_layer0_3proc/layer_rns.rs"]
mod layer_rns;
#[path = "bonsai27b_full_layer0_3proc/model.rs"]
mod model;
#[path = "bonsai27b_full_layer0_3proc/model_full.rs"]
mod model_full;
#[path = "bonsai27b_full_layer0_3proc/modeb.rs"]
mod modeb;
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;

use dark_nonlin::field61::{fp61_add, fp61_sub, P61};
use dark_pouw::bonsai_ternary_pouw::{signed_fwht_f32, IntWeight, HADAMARD_BLOCK};
use model::*;

use mpc::{fp_from_i128, fp_signed, Party, TAMPER_DELTA};
use net::*;
use std::collections::BTreeMap;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

const CALIB: &str = "Calibration text for public activation bounds: The quick brown fox jumps over the lazy dog while a committee of engineers reviews quarterly budgets, renewable energy contracts, and the maintenance schedule for regional rail lines, then drafts a memo summarizing risks, open questions, and next steps for each department.";

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn model_dir() -> PathBuf {
    std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B"))
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().unwrap();
    let dir = PathBuf::from(arg(args, "--dir").unwrap());
    let mode_b = arg(args, "--mode").as_deref() == Some("b");
    // `--mode s`: Mode A with secret weights (`layer::SecretWeights`), dealt by the client as model owner.
    let secret = arg(args, "--mode").as_deref() == Some("s");
    let trace = args.iter().any(|a| a == "--trace");
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
    let fb: u32 = arg(args, "--fb").map(|s| s.parse().unwrap()).unwrap_or(10);
    dark_pouw::par::set_num_threads(threads);
    let t_off = Instant::now();
    let mut net = Mesh::start(id, &dir, mode_b).map_err(|e| format!("mesh: {e}"))?;
    // Pairwise seeds: the lower id samples and sends (setup traffic, not visible to the client).
    let mut pair = [[0u8; 32]; 3];
    for j in 0..3 {
        if j == id {
            continue;
        }
        if id < j {
            pair[j] = urandom32();
            net.send_to(j, pair[j].to_vec(), Traffic::Offline);
        } else {
            pair[j].copy_from_slice(&net.recv_from(j, Traffic::Offline));
        }
    }
    let mut p = Party::new(net, pair, urandom32());
    p.tamper_onehot = args.iter().any(|a| a == "--tamper-onehot") && id == 0;
    p.tamper = arg(args, "--tamper");
    if secret && p.tamper.as_deref() == Some("linear") {
        return Err("--tamper linear deviates in the public projection, which mode s does not run (its product deviations are rss_local, rss_forward, rss_weight_copy, rss_weight_copy_product)".into());
    }
    // A rushing custodian that deviates in a Beaver opening and echoes its peers' MAC-check digests back.
    if p.tamper.as_deref() == Some("echo_mul_open") {
        p.tamper = Some("mul_open".into());
        p.echo_digests = true;
    }
    p.dealer_free = args.iter().any(|a| a == "--dealer-free");
    p.trunc_dual = args.iter().any(|a| a == "--trunc-dual");
    if p.dealer_free && p.trunc_dual {
        // trunc_lin's mask and floors are dealt by one custodian, and its dual check has the floor-bias selective
        // failure (review finding, Devin P2): --dealer-free truncates with trunc_x on dealer-free bits only.
        return Err("--dealer-free cannot be combined with --trunc-dual (trunc_lin deals its mask and floors)".into());
    }
    p.spline_dual = args.iter().any(|a| a == "--spline-dual");
    if !p.spline_dual && !p.dealer_free && p.tamper.as_deref() == Some("spline_dealer") {
        return Err("--tamper spline_dealer targets the old two-dealer spline: add --spline-dual".into());
    }
    // These deviations exist only in the old construction; under the default they could never fire.
    if !p.trunc_dual && matches!(p.tamper.as_deref(), Some("trunc_dealer" | "bias_and_hide" | "cube_tuple" | "floor_bias")) {
        return Err(format!("--tamper {} targets the old two-dealer truncation: add --trunc-dual", p.tamper.as_deref().unwrap()));
    }
    for w in arg(args, "--weaken").iter().flat_map(|w| w.split(',')) {
        match w {
            "mac" => p.checks.mac = false,
            "sacrifice" => p.checks.sacrifice = false,
            "dual" => p.checks.dual = false,
            "bits" => p.checks.bits = false,
            "bind" => p.checks.bind = false,
            "range" => p.checks.range = false,
            "digest" => p.checks.digest_labels = false,
            "freivalds" => p.checks.freivalds = false,
            "fingerprint" => p.checks.fingerprint = false,
            "settle" => p.checks.settle = false,
            "msg" => p.checks.msg = false,
            "pcg_verify" => p.checks.pcg_verify = false,
            "pcg_order" => p.checks.pcg_order = false,
            _ => return Err(format!("unknown --weaken {w}")),
        }
    }
    if let Some(spec) = arg(args, "--lora") {
        return lora_custodian(p, threads, &spec, t_off);
    }
    if args.iter().any(|a| a == "--full-model") {
        let nl: usize = arg(args, "--layers").map(|s| s.parse().map_err(|_| "bad --layers")).transpose()?.unwrap_or(64);
        dark_pouw::par::set_num_threads(threads);
        let calib = arg(args, "--calib").map(PathBuf::from);
        let tl: Option<usize> = arg(args, "--tamper-layer").map(|s| s.parse().map_err(|_| "bad --tamper-layer")).transpose()?;
        return full_run::full_custodian(p, &model_dir(), nl, calib.as_deref(), tl);
    }
    let block = block_kind(args, &[arg(args, "--mode").as_deref().unwrap_or("a")])?;
    let m = if secret { Layer0::load_public(&model_dir())? } else { Layer0::load(&model_dir())? };
    let mut plan = layer::Plan::new(&m);
    if args.iter().any(|a| a == "--fold-norm") && !secret {
        return Err("--fold-norm without --mode s".into());
    }
    if let Some(v) = arg(args, "--norm-defer-in") {
        if secret || mode_b {
            return Err("--norm-defer-in is built for mode a".into());
        }
        let f: Vec<u32> = v.split(':').map(|x| x.parse().map_err(|_| "bad --norm-defer-in")).collect::<Result<_, _>>()?;
        if f.len() != 3 {
            return Err("--norm-defer-in FI:VBX:QBITS".into());
        }
        plan.norm_defer_in = Some(layer::NormDefer::new(f[0], f[1], f[2])?);
    }
    // Secret weights: this custodian's replicated shares from the owner, before READY (setup).
    let t_w = Instant::now();
    if secret {
        let msgs = (0..layer::SECRET_SHAPES.len()).map(|_| p.net.client.recv().map_err(|e| e.to_string())).collect::<Result<Vec<_>, _>>()?;
        plan.secret = Some(layer::SecretWeights::from_messages(&msgs)?);
        plan.fold_norm = args.iter().any(|a| a == "--fold-norm");
    }
    let secret_setup_ms = t_w.elapsed().as_secs_f64() * 1e3;
    // Preprocessing (input-independent, before the client's input exists): the public token count fixes the
    // spline schedule.
    let t_pub: usize = arg(args, "--tokens").ok_or("--tokens missing")?.parse().map_err(|_| "bad --tokens")?;
    // The public token forest: a chain unless the client verifies a draft tree.
    let parents = match arg(args, "--tree-parents") {
        Some(v) => parse_parents(&v)?,
        None => layer::chain(t_pub),
    };
    if parents.len() != t_pub {
        return Err(format!("--tree-parents names {} tokens, --tokens {t_pub}", parents.len()));
    }
    let mut anc = layer::Ancestry::new(&parents)?;
    if args.iter().any(|a| a == "--tree-leak-sibling") {
        anc.leak_one_non_ancestor()?;
    }
    let t_pre = Instant::now();
    if p.dealer_free {
        p.net.set_stage("preprocess");
        p.preprocess_splines(&layer::spline_schedule_tree(&plan, &anc));
        // Dealer-free truncation masks per dealer (counts from an earlier run's masks_used).
        if let Ok(v) = std::env::var("BONSAI3P_MASK_PREFILL") {
            let c: Vec<usize> = v.split(',').map(|x| x.parse().expect("BONSAI3P_MASK_PREFILL: three counts")).collect();
            assert_eq!(c.len(), 3, "BONSAI3P_MASK_PREFILL: three counts");
            p.prefill_masks([c[0], c[1], c[2]]);
        }
    }
    let preprocess_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    // Client input header: t. The input itself arrives later as the public x0 - rho (masked input, below).
    let hdr = p.net.client.recv().map_err(|e| e.to_string())?;
    let t = u64::from_le_bytes(hdr[..8].try_into().unwrap()) as usize;
    assert_eq!(t, t_pub, "client input does not match the preprocessed token count");
    let mut mb = if mode_b { Some(modeb::ModeBCustodian::new(&mut p, &m.out, fb, t)) } else { None };
    drop(m);
    let offline_ms = t_off.elapsed().as_secs_f64() * 1e3;
    // Self-check of the limb GEMM against the exact i128 sum on a few entries of a random share (the head of this
    // custodian's input-mask stream).
    if !secret {
        let probe_in = p.input_mask_share(t.min(2) * D);
        let xr = layer::rotate(&probe_in, t.min(2), &plan.gate.signs);
        let probe = plan.gate.gemm(&xr, t.min(2));
        for &(r, j) in &[(0usize, 0usize), (0, 1234), (t.min(2) - 1, 17407)] {
            assert_eq!(probe[r * plan.gate.n + j], plan.gate.entry_ref(&xr, r, j), "limb GEMM self-check");
        }
    }
    let t_on = Instant::now();
    // Masked client input: the custodians authenticate a random [rho] (each contributes rho_p), send their value and
    // MAC shares of rho to the client, and receive the public x0 - rho; [x0] = [rho] + (x0 - rho). A custodian that
    // reports a wrong rho_p shifts the input, and the client rejects at the end, when it learns Delta and checks the
    // rho MACs next to the output MACs. No custodian ever holds a share of x0 that it could replace before
    // authentication.
    let online_ms = match block {
        Block::Bits => {
            let rho_p = p.input_mask_share(t * D);
            p.net.set_stage("input_auth");
            let ra = p.auth3(&rho_p);
            let mut rv = ra.v.clone();
            if p.fire("input_rho") {
                rv[0] = fp61_add(rv[0], TAMPER_DELTA);
            }
            let mut rmsg = b"RHOS".to_vec();
            rmsg.extend(enc_u64(&rv));
            rmsg.extend(enc_u64(&ra.m));
            p.net.client.send(&rmsg).map_err(|e| e.to_string())?;
            let pub_in = dec_u64(&p.net.client.recv().map_err(|e| e.to_string())?);
            assert_eq!(pub_in.len(), t * D, "client sent a masked input of the wrong length");
            let x0a = p.add_public_vec(&ra, &pub_in);
            let y = {
                let mut hook = |pp: &mut Party, gr: &mpc::Au, tt: usize| mb.as_mut().unwrap().run(pp, gr, tt);
                let h: layer::OutProjHook = if mode_b { Some(&mut hook) } else { None };
                layer::run_block_tree(&mut p, &plan, &x0a, &anc, trace, h)
            };
            let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
            let mut yv = y.v.clone();
            if p.fire("output") {
                yv[0] = fp61_add(yv[0], TAMPER_DELTA);
            }
            p.open_to_client("y", layer::FX, &yv);
            p.send_output_macs(&y);
            online_ms
        }
        Block::Fp61Generic => run_generic::<mpc::ring::Fp61>(&mut p, &plan, &anc, t, trace, t_on, None)?,
        Block::TwoPlane => {
            let mut hook = |pp: &mut Party, gr: &mpc::ring::Aw<mpc::ring::Zm>, tt: usize| mb.as_mut().unwrap().run_zm(pp, gr, tt);
            let h: layer_rns::OutProjHookR<'_, mpc::ring::Zm> = if mode_b { Some(&mut hook) } else { None };
            run_generic::<mpc::ring::Zm>(&mut p, &plan, &anc, t, trace, t_on, h)?
        }
    };
    let peer = p.net.peer_bytes();
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"exchanges\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds, s.exchanges))
        .collect();
    let mbj = mb.as_ref().map(|m| format!(",\"mode_b\":{{\"hint_bytes\":{},\"fingerprint_bytes\":{},\"offline_ms\":{:.1},\"fb\":{},\"delta_bits\":{},\"fail_log2\":{:.1}}}", m.hint_bytes, m.fingerprint_bytes, m.offline_ms, m.fb, m.plan.jr.delta_bits, m.plan.fail_log2)).unwrap_or_default();
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"secret_weights\":{secret},\"fold_norm\":{},\"norm_weight_products\":{},\"secret_weight_setup_ms\":{secret_setup_ms:.1},\"offline_ms\":{offline_ms:.1},\"online_ms\":{online_ms:.1},\"spline_gates_as_any_role\":{},\"spline_gates_dual_checked\":{},\
\"mac_checked_openings\":{},\"sacrifice_residuals\":{},\"reauthenticated_elements\":{},\"tamper\":{:?},\"tamper_fired\":{},\"dealer_free\":{},\"block\":\"{:?}\",\"trunc\":\"{}\",\"rns_truncated_elements\":{},\"rns_stat_dist_bound\":{:e},\"range_checked_elements\":{},\"bit_checked_elements\":{},\"dealt_correlation_elements\":{},\"delay_us\":[{},{}],\"stubs\":{:?},\"components_inclusive_ms\":{{{}}},\"masks_used\":{:?},\"masks_inline\":{:?},\"spline\":\"{}\",\"spline_bound_elements\":{},\"preprocess_ms\":{preprocess_ms:.1},\"dkg_ms\":{:.1},\
\"aes_backend\":\"{:?}\",\"peer_bytes\":[{}],\"client_bytes\":{{\"sent\":{},\"recv\":{}}},\"stages\":{{{}}},\"ops\":{}{mbj}}}",
        plan.fold_norm,
        layer::NORM_WEIGHT_PRODUCTS.load(std::sync::atomic::Ordering::Relaxed),
        p.spline_gates,
        p.one_hot_gates,
        p.mac_checked,
        p.sacrificed,
        p.reauthed,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        p.dealer_free,
        block,
        if p.trunc_dual { "dual" } else { "bits" },
        p.rns_truncated,
        p.rns_stat_dist,
        p.range_checked,
        p.bit_checked,
        p.dealt_elements.load(std::sync::atomic::Ordering::Relaxed),
        net::injected_delay_us(net::Traffic::Online),
        net::injected_delay_us(net::Traffic::Offline),
        p.stubs,
        p.comp_ms.iter().map(|(k, v)| format!("\"{k}\":{v:.1}")).collect::<Vec<_>>().join(","),
        p.masks_used,
        p.masks_inline,
        if p.spline_dual || p.dealer_free { "dual" } else { "bits" },
        p.spline_bound,
        p.dkg_ms,
        p.ggm.backend(),
        peer.iter().map(|(s, r)| format!("{{\"sent\":{s},\"recv\":{r}}}")).collect::<Vec<_>>().join(","),
        p.net.client.sent,
        p.net.client.recv,
        stages.join(","),
        layer_rns::ops_json(),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

/// Which Mode A block a run evaluates.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Block {
    /// `--trunc-bits`: today's [`layer::run_block_tree`] (bit-dealt truncation), with every mode and option.
    Bits,
    /// `--trunc-bits --fp61-generic`: the ring-generic block ([`layer_rns`]) at `R = Fp61`, the end-to-end check of the
    /// port against [`layer::run_block_tree`] (same per-stage bytes and rounds).
    Fp61Generic,
    /// The default for mode a: the ring-generic block at `R = Zm` (two planes over `M = p61 m61`), `trunc_rns`
    /// truncations and `spline_v2` splines.
    TwoPlane,
}

/// Options the ring-generic block does not implement.
const GENERIC_UNSUPPORTED: [&str; 7] = ["--dealer-free", "--fold-norm", "--norm-defer-in", "--trunc-dual", "--spline-dual", "--suite", "--suite-modeb"];

/// The block a run uses, from its arguments and modes; refuses, never falls back, on a combination the chosen block does
/// not implement.
fn block_kind(args: &[String], modes: &[&str]) -> Result<Block, String> {
    let has = |k: &str| args.iter().any(|a| a == k);
    if has("--fp61-generic") {
        if !has("--trunc-bits") {
            return Err("--fp61-generic runs the ring-generic block at Fp61 (bit-dealt truncation): add --trunc-bits".into());
        }
        if let Some(m) = modes.iter().find(|&&m| m != "a") {
            return Err(format!("--fp61-generic: the ring-generic block covers mode a only, not --mode {m} (pass --mode a)"));
        }
        if let Some(o) = GENERIC_UNSUPPORTED.iter().find(|o| has(o)) {
            return Err(format!("--fp61-generic: the ring-generic block does not implement {o}"));
        }
        return Ok(Block::Fp61Generic);
    }
    if has("--trunc-bits") {
        return Ok(Block::Bits);
    }
    let fix = "add --trunc-bits to run today's bit-dealt truncation path";
    if let Some(m) = modes.iter().find(|&&m| m != "a" && m != "b") {
        let what = if modes.len() > 1 { format!("--mode {} (the default without --mode is a and b)", modes.join(",")) } else { format!("--mode {m}") };
        return Err(format!("{what}: the two-plane block (the default) covers modes a and b only; {fix}"));
    }
    if let Some(o) = GENERIC_UNSUPPORTED.iter().find(|o| has(o)) {
        return Err(format!("{o} is not implemented by the two-plane block (the default); {fix}"));
    }
    if let Some(c) = arg(args, "--tamper").or_else(|| arg(args, "--deviate").map(|d| d.split(':').next().unwrap_or("").to_string())) {
        if !TWO_PLANE_CLASSES.contains(&c.as_str()) {
            return Err(format!("deviation class {c} has no site in the two-plane block (classes there: {}); {fix}", TWO_PLANE_CLASSES.join(", ")));
        }
    }
    if has("--tamper-onehot") {
        return Err(format!("--tamper-onehot targets the bit-dealt spline; the two-plane spline's dealer blend is --tamper rs_blend; {fix}"));
    }
    Ok(Block::TwoPlane)
}

/// Deviation classes with a site in the two-plane block: the ring-generic primitives (ringmpc.rs), `trunc_rns` and its
/// range check (rnsgates.rs), `spline_v2` (rnsspline.rs), Mode B (`modeb.rs` / `coheld5.rs`), and the driver's
/// input/output and projection sites.
const TWO_PLANE_CLASSES: [&str; 42] = [
    "input_auth", "input_rho", "output", "linear", "mul_triple", "mac_corr", "mul_open", "mul_out", "sq_triple", "sq_open", "sq_mac_corr", "square_out", "to_pair", "mm_triple", "matmul_open", "mm_mac_corr", "fs_triple", "fs_open", "fs_mac_corr", "gdn_open", "rns_pair_mask", "rns_pair_mac",
    "rns_open", "rns_open_q", "rns_equivocate", "range_tuple2", "rs_dealer_q", "rs_blend", "rs_mac", "rs_eval_q", "rs_point", "rs_payload", "rs_payload_q", "rs_sq_tuple", "echo_mul_open",
    "modeb_key", "modeb_msg", "modeb_body", "modeb_dec", "modeb_miner", "msg_tuple", "wrap_tuple",
];

/// Mode A/B online phase over ring `R` ([`layer_rns`]): the masked client input (`auth3` of `rho`, its value and MAC shares
/// to the client, the public `x0 - rho` back), the block, then the output and its MACs. At `R = Fp61` every message is
/// the [`Block::Bits`] path's. Returns the online time up to the output.
fn run_generic<R: layer_rns::BlockRing>(p: &mut Party, plan: &layer::Plan, anc: &layer::Ancestry, t: usize, trace: bool, t_on: Instant, out_hook: layer_rns::OutProjHookR<'_, R>) -> Result<f64, String> {
    let rho = p.input_mask_share_r::<R>(t * D);
    let pr = layer_rns::PlanR::new(plan);
    p.net.set_stage("input_auth");
    let ra = p.auth3_r::<R>(&rho);
    let mut rv = ra.v.clone();
    if p.fire("input_rho") {
        rv[0] = R::add(rv[0], R::from_i128(TAMPER_DELTA as i128));
    }
    let mut rmsg = b"RHOS".to_vec();
    rmsg.extend(R::enc(&rv));
    rmsg.extend(R::enc(&ra.m));
    p.net.client.send(&rmsg).map_err(|e| e.to_string())?;
    let pub_in = R::dec(&p.net.client.recv().map_err(|e| e.to_string())?);
    assert_eq!(pub_in.len(), t * D, "client sent a masked input of the wrong length");
    let x0a = p.add_public_vec_r::<R>(&ra, &pub_in);
    let y = if std::env::args().any(|a| a == "--gdn-decode-check") {
        // The carried-state GDN mixer against the one-pass block: h1 of all t tokens at once, then of t - 1 tokens
        // followed by a one-token decode step on the carried state; both opened as "h1" (the client compares each with
        // the f64 reference), and the output y from the decode path.
        assert_eq!(anc.pairs.len(), t * (t - 1) / 2, "--gdn-decode-check runs on a chain");
        let mut full = layer_rns::GdnPast::<R>::new();
        let h1a = layer_rns::gdn_mixer_r::<R>(p, plan, &pr, &x0a, &mut full, false);
        p.open_to_client_r::<R>("h1", layer::FX, &h1a.v);
        let mut st = layer_rns::GdnPast::<R>::new();
        let mut h1b = layer_rns::gdn_mixer_r::<R>(p, plan, &pr, &x0a.range(0..(t - 1) * D), &mut st, false);
        h1b.extend(&layer_rns::gdn_mixer_r::<R>(p, plan, &pr, &x0a.range((t - 1) * D..t * D), &mut st, false));
        p.open_to_client_r::<R>("h1", layer::FX, &h1b.v);
        layer_rns::mlp_r::<R>(p, &pr.mlp, &h1b, t, false)
    } else {
        layer_rns::run_block_tree_r::<R>(p, plan, &pr, &x0a, anc, trace, out_hook)
    };
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    let mut yv = y.v.clone();
    if p.fire("output") {
        yv[0] = R::add(yv[0], R::from_i128(TAMPER_DELTA as i128));
    }
    p.open_to_client_r::<R>("y", layer::FX, &yv);
    p.send_output_macs_r::<R>(&y);
    Ok(online_ms)
}

// ------------------------------------------------------------------------------------------------------
// Client
// ------------------------------------------------------------------------------------------------------

struct ModeResult {
    mode: String,
    wall_ms: f64,
    /// From sending the input shares to receiving every custodian's output and stats.
    online_wall_ms: f64,
    cos_y: f64,
    max_abs_err_y: f64,
    y: Vec<f32>,
    client_mac_ok: Option<bool>,
    stage_cos: Vec<(String, f64)>,
    custodians: Vec<String>,
    miner: Option<String>,
}

/// `--tree-parents`: comma-separated parent indices, `-1` for a root.
fn parse_parents(v: &str) -> Result<Vec<u32>, String> {
    v.split(',').map(|x| if x == "-1" { Ok(layer::TREE_ROOT) } else { x.parse::<u32>().map_err(|_| format!("bad parent {x}")) }).collect()
}

/// A prompt chain of `p` tokens and `b` draft nodes after it: `chain` (one candidate per position) or `tree:W` (the
/// last prompt token has `W` candidate children, every later node at most 2, filled breadth-first).
fn draft_forest(p: usize, b: usize, shape: &str) -> Result<Vec<u32>, String> {
    let mut par = layer::chain(p);
    if shape == "chain" {
        par.extend((0..b).map(|i| (p + i - 1) as u32));
        return Ok(par);
    }
    let w: usize = shape.strip_prefix("tree:").and_then(|v| v.parse().ok()).filter(|&w| w >= 1).ok_or(format!("--tree {shape}: chain or tree:W with W >= 1"))?;
    let mut kids = vec![0usize; p + b];
    let mut next = p - 1;
    while par.len() < p + b {
        let cap = if next == p - 1 { w } else { 2 };
        if kids[next] >= cap {
            next += 1;
            continue;
        }
        kids[next] += 1;
        par.push(next as u32);
    }
    Ok(par)
}

fn decode(v: u64, frac: u32) -> f64 {
    fp_signed(v) as f64 / (2f64).powi(frac as i32)
}

/// Reference tensor for a traced stage, in the layout the custodians open.
fn ref_stage(r: &RefOut, name: &str) -> Option<Vec<f32>> {
    let t = r.t;
    Some(match name {
        "xn1" => r.xn1.clone(),
        "qkv" => r.qkv.clone(),
        "conv_act" => r.conv_act.clone(),
        "qkn" => (0..t).flat_map(|i| r.q[i * KEY_DIM..(i + 1) * KEY_DIM].iter().chain(&r.k[i * KEY_DIM..(i + 1) * KEY_DIM]).copied().collect::<Vec<_>>()).collect(),
        "beta" => r.beta.clone(),
        "g" => r.g.clone(),
        "core" => r.core.clone(),
        "gated" => r.gated.clone(),
        "attn" => r.attn.clone(),
        "h1" => r.h1.clone(),
        "xn2" => r.xn2.clone(),
        "gate" => r.gate.clone(),
        "act" => r.act.clone(),
        "down" => r.down.clone(),
        "y" => r.y.clone(),
        _ => return None,
    })
}

/// One deviation for a run: the class (see [`mpc::Party::fire`] sites), the custodian that deviates, and which
/// checks every custodian runs (`None`: all; `Some("mac" | "sacrifice")`: that check disabled, client check
/// disabled with `mac`).
#[derive(Clone, Default)]
struct RunCfg {
    tamper_onehot: bool,
    /// Multiplies the client's input embedding when nonzero (an honest but out-of-calibration input).
    input_scale: f64,
    /// Spline correlations from `dark_nonlin::dpf_dkg3` instead of the dealer.
    dealer_free: bool,
    tamper: Option<(String, usize)>,
    weaken: Option<String>,
    /// Old truncation construction (two dealers and a carry check; `--trunc-dual`).
    trunc_dual: bool,
    /// Old spline construction (two dealers and a tolerance check; `--spline-dual`).
    spline_dual: bool,
    /// `--mode s`: the owner's dealing of the secret matrices (`layer::secret_deals`), sent to every custodian at setup.
    secret: Option<std::sync::Arc<Vec<mpc::rss::RssDeal>>>,
    /// `--tree`: the public token forest (`-1` for a root), passed to every custodian as `--tree-parents`.
    tree_parents: Option<String>,
    /// Every custodian adds one (token, non-ancestor) pair to the decay mask: the mask construction bug the per-path
    /// reference comparison must catch (`--tree-leak-check`).
    tree_leak: bool,
    /// `--mode s --fold-norm`: the owner folded the norm weights into the dealt projections.
    fold_norm: bool,
    /// `--norm-defer-in FI:VBX` for every custodian (mode a).
    norm_defer_in: Option<String>,
    /// `--trunc-bits`: today's bit-dealt truncation path ([`Block::Bits`]).
    trunc_bits: bool,
    /// `--fp61-generic` (with `--trunc-bits`): the ring-generic block at `Fp61` ([`Block::Fp61Generic`]).
    fp61_generic: bool,
    /// The custodians run the two-plane block ([`Block::TwoPlane`]): the client's input, openings and MAC check are over
    /// `Zm`.
    two_plane: bool,
}

/// Client-side output check: `Delta_i` must agree between its two holders, and `sum_p m_p = Delta sum_p y_p`.
/// `Delta` from the three `MACS` messages if every `Delta_i` agrees between its two holders.
fn client_delta(macs: &[Vec<u8>]) -> Option<u64> {
    let parts: Vec<(u64, u64)> = macs.iter().map(|m| (u64::from_le_bytes(m[4..12].try_into().unwrap()), u64::from_le_bytes(m[12..20].try_into().unwrap()))).collect();
    let mut delta = 0u64;
    for j in 0..3 {
        // Holder j + 1 reports (Delta_{j+2}, Delta_j); holder j + 2 reports (Delta_j, Delta_{j+1}).
        let (from1, from2) = (parts[(j + 1) % 3].1, parts[(j + 2) % 3].0);
        if from1 != from2 {
            return None;
        }
        delta = fp61_add(delta, from1);
    }
    Some(delta)
}

/// Client-side check of the input mask: `sum_p m_p = Delta rho` for the `rho` the client used.
fn client_rho_check(macs: &[Vec<u8>], rho: &[u64], rho_macs: &[Vec<u64>]) -> bool {
    let Some(delta) = client_delta(macs) else { return false };
    rho_macs.iter().all(|m| m.len() == rho.len()) && (0..rho.len()).all(|i| fp61_add(fp61_add(rho_macs[0][i], rho_macs[1][i]), rho_macs[2][i]) == dark_nonlin::field61::fp61_mul(delta, rho[i]))
}

fn client_mac_check(y: &[u64], macs: &[Vec<u8>]) -> bool {
    let parsed: Vec<(u64, u64, Vec<u64>)> = macs.iter().map(|m| (u64::from_le_bytes(m[4..12].try_into().unwrap()), u64::from_le_bytes(m[12..20].try_into().unwrap()), dec_u64(&m[20..]))).collect();
    let Some(delta) = client_delta(macs) else { return false };
    if parsed.iter().any(|p| p.2.len() != y.len()) {
        return false;
    }
    (0..y.len()).all(|i| fp61_add(fp61_add(parsed[0].2[i], parsed[1].2[i]), parsed[2].2[i]) == dark_nonlin::field61::fp61_mul(delta, y[i]))
}

/// The client's side of a two-plane run: the input mask it used and the custodians' MAC shares of it, and the opened
/// output, all over `Zm = F_p61 x F_m61`.
struct ZClient {
    rho: Vec<(u64, u64)>,
    rho_macs: Vec<Vec<(u64, u64)>>,
    y: Vec<(u64, u64)>,
    /// The first opening whose planes did not name one integer (the run is rejected once the custodians exit).
    plane_reject: Option<String>,
}

/// An opened two-plane value names one integer if its centered CRT lift is below `2^60` (inside `Fp61`'s signed range):
/// a value whose planes name different small integers lifts to at least `2^115`.
const TWO_PLANE_LIFT_BOUND: u128 = 1 << 60;

/// Masked input over `Zm`: each custodian's `RHOS` (value and MAC shares of `rho`, 16 bytes per element each), then the
/// public `x0 - rho` in both planes to all three.
fn client_two_plane_input(links: &mut [Link], x: &[i128]) -> Result<ZClient, String> {
    use mpc::ring::{Arith, Ring, Zm};
    let n = x.len();
    let mut rho = vec![Zm::zero(); n];
    let mut rho_macs = Vec::with_capacity(3);
    for l in links.iter_mut() {
        let m = l.recv().map_err(|e| format!("CUSTODIAN_ABORT before the input mask: {e}"))?;
        if !m.starts_with(b"RHOS") || m.len() != 4 + 32 * n {
            return Err("CUSTODIAN_ABORT: malformed two-plane input-mask message".into());
        }
        let v = Zm::dec(&m[4..4 + 16 * n]);
        for i in 0..n {
            rho[i] = Zm::add(rho[i], v[i]);
        }
        rho_macs.push(Zm::dec(&m[4 + 16 * n..]));
    }
    let pub_in = Zm::enc(&(0..n).map(|i| Zm::sub(Zm::from_i128(x[i]), rho[i])).collect::<Vec<_>>());
    for l in links.iter_mut() {
        l.send(&pub_in).map_err(|e| e.to_string())?;
    }
    Ok(ZClient { rho, rho_macs, y: Vec::new(), plane_reject: None })
}

impl ZClient {
    /// A traced or output opening: the planes' sums, lifted to integers; an opening whose planes disagree is an error.
    fn open(&mut self, msgs: &[Vec<u8>]) -> (String, u32, Vec<f32>) {
        use mpc::ring::{Arith, Ring, Zm};
        let parse = |m: &[u8]| -> (String, u32, Vec<(u64, u64)>) {
            let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
            (String::from_utf8_lossy(&m[4..4 + tl]).to_string(), u32::from_le_bytes(m[4 + tl..8 + tl].try_into().unwrap()), Zm::dec(&m[8 + tl..]))
        };
        let parts: Vec<_> = msgs.iter().map(|m| parse(m)).collect();
        let (tag, frac) = (parts[0].0.clone(), parts[0].1);
        // The tag and scale are not MAC'd: all three custodians must send the same ones (a custodian that sends another
        // scale would rescale the decoded output while the MAC check, which binds only the integers, passes).
        if parts.iter().any(|q| q.0 != tag || q.1 != frac || q.2.len() != parts[0].2.len()) {
            self.plane_reject.get_or_insert(format!("CLIENT_PLANE_REJECT: the custodians disagree on the tag, scale or length of opening {tag}"));
        }
        let sum: Vec<(u64, u64)> = (0..parts.iter().map(|q| q.2.len()).min().unwrap_or(0)).map(|i| Zm::add(Zm::add(parts[0].2[i], parts[1].2[i]), parts[2].2[i])).collect();
        let pinv = dark_nonlin::rns_trunc::p61_inv_mod_m61();
        let mut val = Vec::with_capacity(sum.len());
        for (i, &(a, b)) in sum.iter().enumerate() {
            let v = dark_nonlin::rns_trunc::crt_centered(a, b, pinv);
            if v.unsigned_abs() >= TWO_PLANE_LIFT_BOUND {
                self.plane_reject.get_or_insert(format!("CLIENT_PLANE_REJECT: opening {tag} element {i}: the two planes do not name one integer (lift {v})"));
            }
            val.push((v as f64 / (2f64).powi(frac as i32)) as f32);
        }
        if tag == "y" {
            self.y = sum;
        }
        (tag, frac, val)
    }

    /// The output's and the input mask's MAC checks in both planes: each key part must agree between its two holders,
    /// and `sum_p m_p = Delta y` per plane, with the output's planes naming one integer ([`ZClient::open`]).
    fn check_macs(&self, macs: &[Vec<u8>]) -> bool {
        use mpc::ring::{Arith, Ring, Zm};
        if macs.iter().any(|m| m.len() < 36 || (m.len() - 36) != 16 * self.y.len()) || self.y.is_empty() {
            return false;
        }
        let parts: Vec<((u64, u64), (u64, u64), Vec<(u64, u64)>)> = macs.iter().map(|m| (Zm::dec(&m[4..20])[0], Zm::dec(&m[20..36])[0], Zm::dec(&m[36..]))).collect();
        let mut delta = Zm::zero();
        for j in 0..3 {
            // Holder j + 1 reports (Delta_{j+2}, Delta_j); holder j + 2 reports (Delta_j, Delta_{j+1}).
            let (from1, from2) = (parts[(j + 1) % 3].1, parts[(j + 2) % 3].0);
            if from1 != from2 {
                return false;
            }
            delta = Zm::add(delta, from1);
        }
        let sum3 = |v: &[Vec<(u64, u64)>], i: usize| Zm::add(Zm::add(v[0][i], v[1][i]), v[2][i]);
        let ym: Vec<Vec<(u64, u64)>> = parts.iter().map(|p| p.2.clone()).collect();
        let y_ok = (0..self.y.len()).all(|i| sum3(&ym, i) == Zm::mul(delta, self.y[i]));
        let rho_ok = self.rho_macs.iter().all(|m| m.len() == self.rho.len()) && (0..self.rho.len()).all(|i| sum3(&self.rho_macs, i) == Zm::mul(delta, self.rho[i]));
        y_ok && rho_ok
    }
}

/// Set by `--suite --dealer-free`: every suite run uses the dealer-free spline correlations.
static SUITE_DEALER_FREE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn run_mode(mode: &str, threads: usize, trace: bool, x0: &[f32], t: usize, r: &RefOut, fb: u32, cfg: &RunCfg) -> Result<ModeResult, String> {
    let cfg = &RunCfg { dealer_free: cfg.dealer_free || SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed), ..cfg.clone() };
    let dir = std::env::temp_dir().join(format!("b3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut children: Vec<Child> = Vec::new();
    let t_wall = Instant::now();
    if mode == "b" {
        let mut mc = Command::new(&exe);
        mc.args(["--miner", "--dir"]).arg(&dir).args(["--threads", &threads.to_string()]);
        // `who == 4` is the miner.
        if let Some((class, 4)) = &cfg.tamper {
            mc.args(["--tamper", class]);
        }
        children.push(mc.spawn().map_err(|e| e.to_string())?);
    }
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--mode", mode, "--threads", &threads.to_string(), "--fb", &fb.to_string(), "--tokens", &t.to_string()]);
        if trace {
            c.arg("--trace");
        }
        if cfg.tamper_onehot {
            c.arg("--tamper-onehot");
        }
        if cfg.dealer_free {
            c.arg("--dealer-free");
        }
        if cfg.trunc_dual {
            c.arg("--trunc-dual");
        }
        if cfg.spline_dual {
            c.arg("--spline-dual");
        }
        if let Some((class, who)) = &cfg.tamper {
            // `who == 3`: every custodian carries the class; for a once-per-run step only that call's dealer acts on it.
            if *who == i || *who == 3 {
                c.args(["--tamper", class]);
            }
        }
        if let Some(w) = &cfg.weaken {
            c.args(["--weaken", w]);
        }
        if let Some(tp) = &cfg.tree_parents {
            c.args(["--tree-parents", tp]);
        }
        if cfg.tree_leak {
            c.arg("--tree-leak-sibling");
        }
        if cfg.fold_norm && mode == "s" {
            c.arg("--fold-norm");
        }
        if let (Some(nd), "a") = (&cfg.norm_defer_in, mode) {
            c.args(["--norm-defer-in", nd]);
        }
        if cfg.trunc_bits {
            c.arg("--trunc-bits");
        }
        if cfg.fp61_generic {
            c.arg("--fp61-generic");
        }
        if cfg.two_plane && std::env::args().any(|a| a == "--gdn-decode-check") {
            c.arg("--gdn-decode-check");
        }
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    if mode == "s" {
        let deals = cfg.secret.as_ref().ok_or("mode s without the owner's dealing")?;
        for (i, l) in links.iter_mut().enumerate() {
            for d in deals.iter() {
                l.send(&d.message(i)).map_err(|e| format!("CUSTODIAN_ABORT secret weight send: {e}"))?;
            }
        }
    }
    // Every custodian finishes its preprocessing before the input exists.
    for l in links.iter_mut() {
        let r = l.recv().map_err(|e| format!("CUSTODIAN_ABORT before READY: {e}"))?;
        if r != b"READY" {
            return Err("custodian sent something other than READY".into());
        }
    }
    let t_online = Instant::now();
    // Share x0 at 2^24.
    let mut s0 = Stream::new(&urandom32(), "client/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/share1", 0);
    let mut sh: [Vec<u64>; 3] = [Vec::with_capacity(t * D), Vec::with_capacity(t * D), Vec::with_capacity(t * D)];
    for &v in x0.iter().take(t * D) {
        let sc = if cfg.input_scale != 0.0 { cfg.input_scale } else { 1.0 };
        let xv = fp_from_i128((v as f64 * sc * (1u64 << layer::FX) as f64).round() as i128);
        let (a, b) = (s0.fp(), s1.fp());
        sh[0].push(a);
        sh[1].push(b);
        sh[2].push(fp61_sub(fp61_sub(xv, a), b));
    }
    // Masked input: header, then each custodian's rho shares, then the public x0 - rho to all three.
    for l in links.iter_mut() {
        l.send(&(t as u64).to_le_bytes()).map_err(|e| e.to_string())?;
    }
    let xv_all: Vec<u64> = (0..t * D).map(|i| fp61_add(fp61_add(sh[0][i], sh[1][i]), sh[2][i])).collect();
    // Two-plane block: the same integers in both planes, the input mask, the opened values and the output MACs per plane.
    let mut zc = if cfg.two_plane {
        let x_int: Vec<i128> = xv_all.iter().map(|&v| fp_signed(v)).collect();
        Some(client_two_plane_input(&mut links, &x_int)?)
    } else {
        None
    };
    let mut rho = vec![0u64; t * D];
    let mut rho_macs: Vec<Vec<u64>> = Vec::with_capacity(3);
    for l in links.iter_mut().filter(|_| zc.is_none()) {
        let m = l.recv().map_err(|e| format!("CUSTODIAN_ABORT before the input mask: {e}"))?;
        if !m.starts_with(b"RHOS") || m.len() != 4 + 16 * t * D {
            return Err("CUSTODIAN_ABORT: malformed input-mask message".into());
        }
        let v = dec_u64(&m[4..4 + 8 * t * D]);
        for i in 0..t * D {
            rho[i] = fp61_add(rho[i], v[i]);
        }
        rho_macs.push(dec_u64(&m[4 + 8 * t * D..]));
    }
    if zc.is_none() {
        let pub_in = enc_u64(&(0..t * D).map(|i| fp61_sub(xv_all[i], rho[i])).collect::<Vec<_>>());
        for l in links.iter_mut() {
            l.send(&pub_in).map_err(|e| e.to_string())?;
        }
    }
    // Receive traced openings, the output, and stats.
    let online_wall_ms: f64;
    let mut stage_cos = Vec::new();
    let mut stats = vec![String::new(); 3];
    let (mut cos_y, mut max_err) = (0f64, 0f64);
    let mut y_field: Vec<u64> = Vec::new();
    let mut y_f32: Vec<f32> = Vec::new();
    let mut client_mac_ok = None;
    loop {
        let msgs: Result<Vec<Vec<u8>>, _> = links.iter_mut().map(|l| l.recv()).collect();
        let Ok(msgs) = msgs else {
            // A custodian aborted: stop the processes this client started (by their own handles), report it.
            let mut codes = Vec::new();
            for c in children.iter_mut() {
                if c.try_wait().ok().flatten().is_none() {
                    let _ = c.kill();
                }
                codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
            }
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("CUSTODIAN_ABORT exit codes {codes:?}"));
        };
        if msgs[0].starts_with(b"MACS") {
            let ok = match &zc {
                None => client_mac_check(&y_field, &msgs) && client_rho_check(&msgs, &rho, &rho_macs),
                Some(z) => z.check_macs(&msgs),
            };
            client_mac_ok = Some(ok);
            continue;
        }
        if msgs[0].starts_with(b"STATS") {
            for (i, m) in msgs.iter().enumerate() {
                stats[i] = String::from_utf8_lossy(&m[5..]).to_string();
            }
            online_wall_ms = t_online.elapsed().as_secs_f64() * 1e3;
            break;
        }
        let parse = |m: &[u8]| -> (String, u32, Vec<u64>) {
            let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
            let tag = String::from_utf8_lossy(&m[4..4 + tl]).to_string();
            let frac = u32::from_le_bytes(m[4 + tl..8 + tl].try_into().unwrap());
            (tag, frac, dec_u64(&m[8 + tl..]))
        };
        let (tag, frac, val) = match zc.as_mut() {
            None => {
                let parts: Vec<_> = msgs.iter().map(|m| parse(m)).collect();
                let (tag, frac) = (parts[0].0.clone(), parts[0].1);
                let field: Vec<u64> = (0..parts[0].2.len()).map(|i| fp61_add(fp61_add(parts[0].2[i], parts[1].2[i]), parts[2].2[i])).collect();
                let val: Vec<f32> = field.iter().map(|&v| decode(v, frac) as f32).collect();
                if tag == "y" {
                    y_field = field;
                }
                (tag, frac, val)
            }
            Some(z) => z.open(&msgs),
        };
        let _ = frac;
        if tag == "y" {
            y_f32 = val.clone();
        }
        if let Some(rv) = ref_stage(r, &tag) {
            let c = cosine(&val, &rv);
            let me = val.iter().zip(&rv).fold(0f64, |m, (&a, &b)| m.max((a as f64 - b as f64).abs()));
            println!("  [{mode}] stage {tag:>9}: cos {c:.6}  max|err| {me:.3e}");
            if tag == "y" {
                cos_y = c;
                max_err = me;
            }
            stage_cos.push((tag, c));
        }
    }
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            return Err(format!("child exited with {st}"));
        }
    }
    let wall_ms = t_wall.elapsed().as_secs_f64() * 1e3;
    let miner = if mode == "b" { std::fs::read_to_string(dir.join("miner_stats.json")).ok() } else { None };
    for f in ["client.sock", "peer0.sock", "peer1.sock", "peer2.sock", "miner.sock", "miner_stats.json"] {
        let _ = std::fs::remove_file(dir.join(f));
    }
    let _ = std::fs::remove_dir(&dir);
    let checked = !cfg.weaken.as_deref().unwrap_or("").split(',').any(|w| w == "mac");
    if checked && client_mac_ok != Some(true) {
        return Err(format!("CLIENT_MAC_REJECT ({client_mac_ok:?})"));
    }
    if let Some(e) = zc.as_ref().and_then(|z| z.plane_reject.clone()).filter(|_| checked) {
        return Err(e);
    }
    Ok(ModeResult { mode: mode.into(), wall_ms, online_wall_ms, cos_y, max_abs_err_y: max_err, y: y_f32, client_mac_ok, stage_cos, custodians: stats, miner })
}

fn max_abs_diff(a: &[f32], b: &[f32]) -> f64 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(0f64, |m, (&x, &y)| m.max((x as f64 - y as f64).abs()))
}

/// Malicious-custodian suite: every deviation class as a real 3-process run, once against the real checks and
/// once with the check that targets it disabled. A class passes ("tooth") when the real run aborts and the
/// weakened run, in which the same deviation demonstrably fired, completes. The output effect of the deviation
/// (`max |dy|` against an honest run, next to honest run-to-run noise) is reported, not required: an error at a
/// `2^48`-scaled intermediate can land below the output's rounding noise, and `mac_corr` corrupts a MAC only. The `gap_*` classes deviate inside a nonlinear
/// gate, which the MAC layer does not cover; they are expected to be accepted and are reported as open.
fn suite_main(args: &[String], threads: usize, x0: &[f32], r: &RefOut, t: usize) -> Result<(), String> {
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_3proc_malicious_suite.json"));
    let honest = |label: &str| -> Result<ModeResult, String> {
        let h = run_mode("a", threads, false, x0, t, r, 10, &RunCfg::default())?;
        println!("suite: honest {label}: wall {:.0} ms, cos {:.6}", h.wall_ms, h.cos_y);
        Ok(h)
    };
    let (h1, h2) = (honest("1")?, honest("2")?);
    let noise = max_abs_diff(&h1.y, &h2.y);
    println!("suite: honest run-to-run max|dy| = {noise:.3e}");
    // (class, deviating custodian, check disabled in the weakened run, what the deviation is)
    let caught: [(&str, usize, &str, &str); 29] = [
        ("input_auth", 1, "mac", "wrong masked share in the authentication of the input mask rho"),
        ("input_rho", 1, "mac", "custodian reports a wrong share of the input mask rho to the client (shifts the input)"),
        ("linear", 1, "mac", "error added to the custodian's own share of qkv after the local projection"),
        ("square_out", 1, "mac", "error added to the custodian's output share of a Beaver square"),
        ("mul_open", 1, "mac", "wrong share of e = x - alpha in a Beaver product opening"),
        ("echo_mul_open", 1, "digest", "rushing custodian: wrong share of e in a Beaver opening, then echoes its peers' MAC-check digests"),
        ("mul_out", 1, "mac", "error added to the custodian's output share of a Beaver product"),
        ("mul_triple", 1, "sacrifice", "dealer deals gamma = alpha beta + delta with a MAC consistent with the bad gamma"),
        ("mac_corr", 1, "mac", "dealer deals a wrong MAC correction for alpha"),
        ("to_pair", 0, "mac", "dealer hands a wrong share to the pair before the Gram/QK matmuls"),
        ("matmul_open", 1, "mac", "wrong share of E = X - A in the matrix Beaver opening"),
        ("gdn_open", 1, "mac", "wrong share of F_t = delta_t - B_t in the forward substitution"),
        ("trunc_open", 1, "mac", "wrong share of z = x + u in a field-linear truncation"),
        ("bit_dealer", 1, "bits", "bit-dealt truncation: dealer deals the non-bit b_0 + 2^(s+8) (consistent MAC), which moves the output by 2^8"),
        ("bit_tuple", 1, "bits", "bit-check tuple dealer deals alpha^2 + delta (consistent MAC)"),
        ("trunc_dealer", 1, "dual", "old construction (--trunc-dual): truncation dealer deals wrong floor parts with consistent MACs"),
        ("bias_and_hide", 0, "mac", "old construction (--trunc-dual): first truncation dealer biases its floors by 2, then as lead evaluator of the carry check shifts its share of e by 2 so the cube residual vanishes"),
        ("cube_tuple", 1, "dual", "old construction (--trunc-dual): carry-check tuple dealer deals alpha^2 + delta (consistent MAC)"),
        ("spline_open", 1, "mac", "wrong share of z = t + u in a spline opening"),
        ("spline_dealer", 1, "dual", "old spline (--spline-dual): spline dealer adds 2^20 to the payload's constant term (consistent MAC half)"),
        ("spline_point", 1, "bind", "bit-dealt spline: dealer's key point one bucket off, payload and MAC half consistent with it"),
        ("spline_payload", 1, "bind", "bit-dealt spline: dealer's payload beta_1 = r_low + 1 (consistent MAC half)"),
        ("spline_mac", 1, "bind,mac", "bit-dealt spline: dealer adds 1 to the MAC half of the payload's constant term (value half honest)"),
        ("spline_blend", 1, "bind,mac", "bit-dealt spline: dealer blends two adjacent slots of the key's unit component (unit sum kept)"),
        ("sketch_tuple", 1, "bind", "bit-dealt spline: the square dealer (not the key dealer) deals alpha^2 + delta (consistent MAC)"),
        ("spline_xopen", 1, "mac", "bit-dealt spline: wrong share of X + rho in the MAC-half check's opening"),
        ("spline_nonbit", 1, "bits", "bit-dealt spline: dealer deals the non-bits b_F - 2, b_0 + 2^(F+1) and a key for that r_top, r_low (u unchanged)"),
        ("spline_eval", 1, "mac", "evaluator adds an error to its spline output share"),
        ("output", 1, "mac", "wrong output share sent to the client"),
    ];
    // Not a custodian deviation: an honest but out-of-calibration client input (x0 scaled by 16), which the
    // truncation range checks reject and unchecked arithmetic would silently wrap.
    let (input_row, input_ok) = {
        let strong = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, ..Default::default() });
        // Both the truncation range checks and the spline window (discrepancy) checks reject it on their own.
        let only = |w: &str| run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, weaken: Some(w.into()), ..Default::default() }).is_err();
        // `only("range")` leaves the spline checks: under --spline-dual the tolerance comparison also rejects an
        // out-of-window input (by the input); the bit-dealt spline has no window check (its window is a calibration
        // precondition), so there only the truncation range checks reject it, and that is what is required.
        let (range_alone, window_alone) = (only("dual"), only("range"));
        let weak = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { input_scale: 16.0, weaken: Some("range,dual".into()), ..Default::default() });
        let rejected = strong.is_err();
        let weak_ok = weak.is_ok();
        let weak_cos = weak.as_ref().map(|w| w.cos_y).unwrap_or(f64::NAN);
        println!("suite:  input_scale: real checker {}, range checks alone reject {range_alone}, spline checks alone reject {window_alone}, weakened (-range,dual) {} (cos {weak_cos:.4})", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" });
        let row = format!(
            "{{\"class\":\"input_scale_16\",\"deviation\":\"client input scaled by 16, outside the calibrated ranges\",\"real_checker\":\"{}\",\"real_outcome\":{:?},\"rejected_with_only_range_checks\":{range_alone},\"rejected_with_only_spline_checks\":{window_alone},\"spline_window_check\":\"none in the bit-dealt spline (calibration precondition); the --spline-dual tolerance check rejects out-of-window inputs\",\"weakened_check_disabled\":\"range,dual\",\"weakened_accepts\":{weak_ok},\"weakened_cos_y\":{weak_cos:.4},\"tooth\":{}}}",
            if rejected { "rejects" } else { "accepts" },
            strong.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into()),
            rejected && weak_ok
        );
        (row, rejected && weak_ok && range_alone)
    };
    let fired = |m: &ModeResult| m.custodians.iter().any(|c| c.contains("\"tamper_fired\":true"));
    // Classes that target the old two-dealer truncation run under it; every other class runs under the default.
    let dual_only = |class: &str| matches!(class, "trunc_dealer" | "bias_and_hide" | "cube_tuple");
    let spline_dual_only = |class: &str| class == "spline_dealer";
    let mut rows = Vec::new();
    let mut all_ok = true;
    let mode_b: [(&str, usize, &str, &str); 3] = [
        ("modeb_body", 1, "fingerprint,freivalds,range", "Mode B: custodian adds 2^20 to one entry of its LWE body share"),
        ("modeb_dec", 1, "fingerprint,freivalds", "Mode B: custodian adds 16 Delta to one entry of its partial decryption"),
        ("carry_tuple", 3, "freivalds,range,dual", "Mode B: dealer of the decryption-carry polynomial (whoever it is; once per run) deals alpha^2 + delta (consistent MAC)"),
    ];
    let classes: Vec<(&str, &str, usize, &str, &str)> = caught.iter().map(|&(c, w, k, d)| ("a", c, w, k, d)).chain(mode_b.iter().map(|&(c, w, k, d)| ("b", c, w, k, d))).collect();
    let mut not_applicable = Vec::new();
    for (mode, class, pref, weaken, what) in classes {
        // Under --dealer-free no custodian deals spline keys (the helper classes dkg_* are its counterparts).
        if class == "spline_dealer" && SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed) {
            println!("suite: {class:>12}: not applicable under --dealer-free (no spline dealer; see the dkg_* helper classes)");
            not_applicable.push(format!("{{\"class\":\"{class}\",\"reason\":\"no custodian deals spline keys under --dealer-free; the dkg_product, dkg_ole and dkg_pad helper classes cover that role\"}}"));
            continue;
        }
        // The dealer role of a call is `call mod 3`, so a given step class may never put a given custodian in the
        // deviating role; take the first custodian (preferred one first) whose weakened run shows the deviation fired.
        let mut who = pref;
        let mut weak = Err(String::new());
        let cands: Vec<usize> = if pref == 3 { vec![3] } else { vec![pref, (pref + 1) % 3, (pref + 2) % 3] };
        for cand in cands {
            who = cand;
            weak = run_mode(mode, threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), cand)), weaken: Some(weaken.into()), trunc_dual: dual_only(class), spline_dual: spline_dual_only(class), ..Default::default() });
            if matches!(&weak, Ok(w) if fired(w)) {
                break;
            }
        }
        let strong = run_mode(mode, threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), trunc_dual: dual_only(class), spline_dual: spline_dual_only(class), ..Default::default() });
        let rejected = strong.is_err();
        let (weak_ok, weak_fired, diff) = match &weak {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
            Err(_) => (false, false, f64::NAN),
        };
        let tooth = rejected && weak_ok && weak_fired;
        all_ok &= tooth;
        let why = match &strong {
            Err(e) => e.clone(),
            Ok(_) => "ACCEPTED".into(),
        };
        println!("suite: {class:>12} (custodian {who}): real checker {}, weakened (-{weaken}) {}, max|dy| {diff:.3e} -> {}", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
        rows.push(format!(
            "{{\"mode\":\"{mode}\",\"class\":\"{class}\",\"truncation\":\"{}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker\":\"{}\",\"real_outcome\":{:?},\"weakened_check_disabled\":\"{weaken}\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"weakened_max_abs_dy\":{},\"weakened_dy_above_honest_noise\":{},\"tooth\":{tooth}}}",
            match (dual_only(class), spline_dual_only(class)) { (true, _) => "dual", (_, true) => "bits; spline dual", _ => "bits; spline bits" },
            if rejected { "rejects" } else { "accepts" },
            why,
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
            diff > noise,
        ));
    }
    // Dealer deviations the bit-dealt truncation does not need to catch: a valid other mask. The real checker must
    // accept, and the output stays within the honest envelope (an honest run with a different mask).
    let mut harmless_rows = Vec::new();
    for (class, what) in [("bit_flip", "bit-dealt truncation: dealer flips bit b_s of its mask (consistent MAC), i.e. deals a different valid mask")] {
        let mut res = Err(String::new());
        let mut who = 1;
        for cand in [1, 2, 0] {
            who = cand;
            res = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), cand)), ..Default::default() });
            if matches!(&res, Ok(w) if fired(w)) {
                break;
            }
        }
        let (acc, f, diff, cos) = match &res {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y), w.cos_y),
            Err(_) => (false, false, f64::NAN, f64::NAN),
        };
        // Inside the honest envelope: no further from an honest run than three times the honest run-to-run difference.
        let ok = acc && f && diff <= 3.0 * noise;
        all_ok &= ok;
        println!("suite: harmless {class:>9} (custodian {who}): real checker {} (fired {f}), cos {cos:.6}, max|dy| {diff:.3e} vs honest noise {noise:.3e} -> {}", if acc { "ACCEPTS" } else { "REJECTS" }, if ok { "ok" } else { "FAIL" });
        harmless_rows.push(format!(
            "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_accepts\":{acc},\"tamper_fired\":{f},\"cos_y\":{},\"max_abs_dy\":{},\"honest_run_to_run_max_abs_dy\":{noise:.4e},\"ok\":{ok}}}",
            if cos.is_finite() { format!("{cos:.7}") } else { "null".into() },
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
        ));
    }
    // Dealer-free mode: the helper of the distributed spline-key generation cheats.
    if SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed) {
        let helper: [(&str, &str, &str); 3] = [
            ("dkg_product", "sacrifice,dual", "helper sends one wrong mask-bit product share"),
            ("dkg_ole", "sacrifice,dual", "helper sends one wrong payload-OLE share"),
            ("dkg_pad", "dual", "helper sends one wrong OT pad (keys no longer one-hot)"),
        ];
        for (class, weaken, what) in helper {
            let mut who = 0;
            let mut weak = Err(String::new());
            for cand in 0..3 {
                who = cand;
                weak = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), cand)), weaken: Some(weaken.into()), ..Default::default() });
                if matches!(&weak, Ok(w) if fired(w)) {
                    break;
                }
            }
            let strong = run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
            let single: Vec<(String, bool)> = weaken.split(',').map(|w| (w.to_string(), run_mode("a", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), weaken: Some(w.into()), ..Default::default() }).is_err())).collect();
            let rejected = strong.is_err();
            let (weak_ok, weak_fired, diff) = match &weak {
                Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
                Err(_) => (false, false, f64::NAN),
            };
            let tooth = rejected && weak_ok && weak_fired;
            all_ok &= tooth;
            println!("suite: helper {class:>11} (custodian {who}): real checker {}, weakened (-{weaken}) {}, single-check rejections {single:?}, max|dy| {diff:.3e} -> {}", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
            rows.push(format!(
                "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker\":\"{}\",\"weakened_check_disabled\":\"{weaken}\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"rejected_with_single_check_disabled\":{{{}}},\"weakened_max_abs_dy\":{},\"tooth\":{tooth}}}",
                if rejected { "rejects" } else { "accepts" },
                single.iter().map(|(w, rj)| format!("\"{w}\":{rj}")).collect::<Vec<_>>().join(","),
                if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
            ));
        }
    }
    let mut gap_rows = Vec::new();
    let gaps: [(&str, usize, &str); 0] = [];
    for (class, who, what) in gaps {
        let strong = run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
        let (acc, f, diff) = match &strong {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
            Err(_) => (false, false, f64::NAN),
        };
        println!("suite: gap {class:>12}: real checker {} (fired {f}), max|dy| {diff:.3e} -> open", if acc { "ACCEPTS" } else { "rejects" });
        gap_rows.push(format!(
            "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_accepts\":{acc},\"tamper_fired\":{f},\"max_abs_dy\":{}}}",
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() }
        ));
    }
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_3proc_malicious_suite\",\n\"dealer_free\":{},\n\"tokens\":{t},\n\"threads_per_process\":{threads},\n\"tamper_delta\":{},\n\"honest\":{{\"wall_ms\":[{:.1},{:.1}],\"cos_y\":[{:.7},{:.7}],\"run_to_run_max_abs_dy\":{noise:.4e}}},\n\"truncation\":\"bits (trunc_x); classes marked dual run under --trunc-dual\",\n\"caught\":[\n{}\n],\n\"harmless\":[\n{}\n],\n\"not_applicable\":[{}],\n\"range_input\":{input_row},\n\"open_gaps\":[\n{}\n],\n\"all_teeth\":{all_ok}\n}}\n",
        SUITE_DEALER_FREE.load(std::sync::atomic::Ordering::Relaxed),
        mpc::TAMPER_DELTA,
        h1.wall_ms,
        h2.wall_ms,
        h1.cos_y,
        h2.cos_y,
        rows.join(",\n"),
        harmless_rows.join(",\n"),
        not_applicable.join(","),
        gap_rows.join(",\n"),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    if all_ok && input_ok { Ok(()) } else { Err("malicious-custodian suite: a class lacks its tooth".into()) }
}

fn client_main(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "--full-model") {
        return full_run::full_client(args);
    }
    let modes: Vec<&str> = match arg(args, "--mode").as_deref() {
        Some("a") => vec!["a"],
        Some("b") => vec!["b"],
        Some("s") => vec!["s"],
        Some("as") => vec!["a", "s"],
        _ => vec!["a", "b"],
    };
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
    let trace = args.iter().any(|a| a == "--trace");
    let dealer_free = args.iter().any(|a| a == "--dealer-free");
    let trunc_dual = args.iter().any(|a| a == "--trunc-dual");
    let spline_dual = args.iter().any(|a| a == "--spline-dual");
    let fold_norm = args.iter().any(|a| a == "--fold-norm");
    let block = block_kind(args, &modes)?;
    let (trunc_bits, fp61_generic, two_plane) = (args.iter().any(|a| a == "--trunc-bits"), block == Block::Fp61Generic, block == Block::TwoPlane);
    if fold_norm && !modes.contains(&"s") {
        return Err("--fold-norm folds secret weights: it needs --mode s (or as)".into());
    }
    if arg(args, "--norm-defer-in").is_some() && !modes.contains(&"a") {
        return Err("--norm-defer-in is built for mode a: it needs --mode a (or as)".into());
    }
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_full_layer0_3proc.json"));
    let dir = model_dir();
    dark_pouw::par::set_num_threads(threads.max(4));
    let tl = Instant::now();
    let m = Layer0::load(&dir)?;
    let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ids = tok.encode_with_specials(&chat_render(None, PROMPT))?;
    let tree = arg(args, "--tree");
    // with --tree, --t may exceed the prompt: the draft nodes' ids then cycle through it
    let ids: Vec<u32> = match (&tree, arg(args, "--t")) {
        (Some(_), Some(tv)) => (0..tv.parse::<usize>().map_err(|_| "bad --t")?).map(|i| ids[i % ids.len()]).collect(),
        _ => ids,
    };
    let t: usize = arg(args, "--t").map(|s| s.parse().unwrap()).unwrap_or(ids.len()).min(ids.len());
    // `--tree SHAPE --draft B`: the first `t - B` tokens are the prompt chain, the last `B` a draft tree after it (their
    // ids are the prompt's next tokens; the layer's arithmetic does not depend on which), verified in one pass.
    let parents = match &tree {
        Some(shape) => {
            let b: usize = arg(args, "--draft").ok_or("--tree needs --draft B")?.parse().map_err(|_| "bad --draft")?;
            if b == 0 || b >= t {
                return Err(format!("--draft {b}: between 1 and t - 1 = {}", t - 1));
            }
            Some(draft_forest(t - b, b, shape)?)
        }
        None => None,
    };
    let ids = &ids[..t];
    let x0 = embed_rows(&dir, ids)?;
    let tr = Instant::now();
    let r = match &parents {
        Some(par) => reference_forward_tree(&m, &x0, par),
        None => reference_forward(&m, &x0, t),
    };
    let tree_parents = parents.as_ref().map(|par| par.iter().map(|&x| if x == layer::TREE_ROOT { "-1".to_string() } else { x.to_string() }).collect::<Vec<_>>().join(","));
    if let Some(par) = &parents {
        // the tree reference on a chain is the chain reference, row for row (same recurrences on the same prefixes)
        let chain_ref = reference_forward(&m, &x0, t);
        let tree_ref_of_chain = reference_forward_tree(&m, &x0, &layer::chain(t));
        if chain_ref.y != tree_ref_of_chain.y || chain_ref.core != tree_ref_of_chain.core {
            return Err("reference_forward_tree on a chain differs from reference_forward".into());
        }
        let depth = (0..t).map(|i| root_path(par, i).len()).max().unwrap_or(0);
        let b: usize = arg(args, "--draft").unwrap().parse().unwrap();
        println!("client: tree {} over {t} tokens ({} prompt, {b} draft nodes), deepest root path {depth} tokens", tree.as_deref().unwrap(), t - b);
    }
    let ref_ms = tr.elapsed().as_secs_f64() * 1e3;
    println!("client: {t} tokens, model load {:.0} ms, f64 reference {ref_ms:.0} ms", tl.elapsed().as_secs_f64() * 1e3 - ref_ms);
    if args.iter().any(|a| a == "--suite-modeb") {
        return suite_modeb_main(args, threads, &x0, &r, t);
    }
    if args.iter().any(|a| a == "--suite") {
        if args.iter().any(|a| a == "--dealer-free") {
            SUITE_DEALER_FREE.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        drop(m);
        return suite_main(args, threads, &x0, &r, t);
    }
    // Public calibration on a different text: rsqrt site bounds and the Mode B integer scale.
    let cids = tok.encode_with_specials(&chat_render(None, CALIB))?;
    let rc = reference_forward(&m, &embed_rows(&dir, &cids)?, cids.len());
    let ms_rows = |v: &[f32], w: usize| -> (f64, f64) {
        let s: Vec<f64> = v.chunks_exact(w).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>()).collect();
        (s.iter().cloned().fold(f64::MAX, f64::min), s.iter().cloned().fold(0.0, f64::max))
    };
    let checks = [("rs_in (ss x0)", ms_rows(&rc.x0, D), 4.0 - 4.0 / 64.0), ("rs_post (ss h1)", ms_rows(&rc.h1, D), 2048.0 - 32.0), ("rs_g (ss core)", ms_rows(&rc.core, HD), 128.0 - 2.0)];
    for (name, (lo, hi), lim) in checks {
        println!("calibration {name}: [{lo:.3e}, {hi:.3e}] (table top {lim})");
        if hi >= lim {
            return Err(format!("calibration bound exceeded for {name}"));
        }
    }
    // --norm-defer-in FI: the custodians' public bound on |x g sqrt(D)| (at 2^32) from the calibration text and the
    // prompt, with a factor 2 margin, and the headroom the deferral leaves
    let norm_defer_in = match arg(args, "--norm-defer-in") {
        None => None,
        Some(fi) => {
            let fi: u32 = fi.parse().map_err(|_| "bad --norm-defer-in")?;
            let sd = (D as f64).sqrt();
            let xt_max = rc.x0.chunks_exact(D).chain(x0.chunks_exact(D)).flat_map(|row| row.iter().zip(&m.ln_in).map(|(&x, &g)| (x as f64 * g as f64 * sd).abs())).fold(0f64, f64::max);
            let rms: Vec<f64> = rc.x0.chunks_exact(D).chain(x0.chunks_exact(D)).map(|r| (r.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / D as f64).sqrt()).collect();
            let rmin = rms.iter().cloned().fold(f64::MAX, f64::min);
            let vbx = 32 + (2.0 * xt_max).log2().ceil().max(0.0) as u32 + 1;
            // the normalized projections' public bound (qkv, z, a, b) from the same texts, factor 2 margin
            let pmax = [&rc.qkv, &r.qkv].iter().flat_map(|v| v.iter()).map(|&x| (x as f64).abs()).fold(0f64, f64::max);
            let zab = |rr: &RefOut| {
                let z = m.z.apply_rotated(&rr.xn1, rr.t);
                let a = m.a.apply(&rr.xn1, rr.t);
                let b = m.b.apply(&rr.xn1, rr.t);
                z.iter().chain(&a).chain(&b).map(|&x| (x as f64).abs()).fold(0f64, f64::max)
            };
            let pmax = pmax.max(zab(&rc)).max(zab(&r));
            let qbits = (2.0 * pmax).log2().ceil().max(1.0) as u32;
            let nd = layer::NormDefer::new(fi, vbx, qbits)?;
            println!("norm-defer-in: x g sqrt(D) at 2^{fi} (bound {xt_max:.3e}, vb {vbx}); projections below {pmax:.2} (2^{qbits} with margin): deferred product truncated from 2^{} of 2^58, so at most {} fraction bits here; smallest token rms {rmin:.3e}: the normalized input's resolution is 2^-{fi} / (sqrt(D) rms) = {:.2e} there, against 2^-{} = {:.2e} on the plain path", nd.vbp, 58 - 42 - qbits, (2f64).powi(-(fi as i32)) / (sd * rmin), layer::FN, (2f64).powi(-(layer::FN as i32)));
            Some(format!("{fi}:{vbx}:{qbits}"))
        }
    };
    let wout = IntWeight::from_ternary("out_proj", &m.out.codes, &m.out.scales, m.out.rows, m.out.cols, modeb::LQ);
    let plan_b = mpc::coheld5::active_plan(&wout, 2 * t * D);
    let mut gr = rc.gated.clone();
    for row in gr.chunks_exact_mut(VAL_DIM) {
        signed_fwht_f32(row, &m.out.signs, HADAMARD_BLOCK);
    }
    let l2max = gr.chunks_exact(VAL_DIM).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum::<f64>().sqrt()).fold(0.0, f64::max);
    let fb = ((plan_b.x_l2_max / (2.0 * l2max)).log2().floor() as i64).clamp(4, 24) as u32;
    println!("mode B: Delta = 2^{}, x_l2_max {:.1}, calibration max row L2 {l2max:.3} -> high limb 2^{fb}, low limb +{} bits, failure bound 2^{:.1}", plan_b.jr.delta_bits, plan_b.x_l2_max, modeb::LIMB_BITS, plan_b.fail_log2);
    // Mode s: the client deals the secret matrices once, as the model owner.
    let deals = if modes.contains(&"s") {
        let td = Instant::now();
        let d = layer::secret_deals_with(&m, &mut || urandom32(), fold_norm);
        println!("mode s: dealt {} secret matrices ({} elements) in {:.0} ms", d.len(), d.iter().map(|x| x.n * x.k).sum::<usize>(), td.elapsed().as_secs_f64() * 1e3);
        Some(std::sync::Arc::new(d))
    } else {
        None
    };
    drop(m);

    let mut results = Vec::new();
    for mode in modes {
        println!("== mode {mode}: spawning {} processes", if mode == "b" { 4 } else { 3 });
        // `--deviate CLASS:CUSTODIAN[:WEAKEN]` runs one malicious-custodian configuration instead of the honest one.
        let cfg = match arg(args, "--deviate") {
            None => RunCfg { dealer_free, trunc_dual, spline_dual, input_scale: arg(args, "--input-scale").map(|v| v.parse().unwrap()).unwrap_or(0.0), weaken: arg(args, "--weaken"), secret: deals.clone(), tree_parents: tree_parents.clone(), fold_norm, norm_defer_in: norm_defer_in.clone(), trunc_bits, fp61_generic, two_plane, ..Default::default() },
            Some(sp) => {
                let f: Vec<&str> = sp.split(':').collect();
                RunCfg { tamper: Some((f[0].into(), f[1].parse().map_err(|_| "bad --deviate")?)), weaken: f.get(2).map(|w| w.to_string()), dealer_free, trunc_dual, spline_dual, secret: deals.clone(), tree_parents: tree_parents.clone(), fold_norm, norm_defer_in: norm_defer_in.clone(), trunc_bits, fp61_generic, two_plane, ..Default::default() }
            }
        };
        let res = run_mode(mode, threads, trace, &x0, t, &r, fb, &cfg)?;
        println!("== mode {mode}: wall {:.0} ms, cos(y, ref) = {:.6}, max|err| = {:.3e}", res.wall_ms, res.cos_y, res.max_abs_err_y);
        if args.iter().any(|a| a == "--tree-leak-check") && tree_parents.is_some() {
            // rejects_tree_mask_leaking_sibling_branch: the same run with one (token, non-ancestor) decay pair let
            // through must miss the per-path reference by far more than the honest run does
            // The leaked pair is (last token, its latest non-ancestor); compare that token's row with its per-path
            // reference. A leaked pair's decay is a difference of two path sums, which the decay window's range check
            // may refuse: that abort is a rejection by a check, reported as such.
            let row_err = |y: &[f32]| y[(t - 1) * D..t * D].iter().zip(&r.y[(t - 1) * D..t * D]).fold(0f64, |m, (&a, &b)| m.max((a as f64 - b as f64).abs()));
            let honest_row = row_err(&res.y);
            match run_mode(mode, threads, false, &x0, t, &r, fb, &RunCfg { tree_leak: true, ..cfg.clone() }) {
                Ok(leak) => {
                    let lr = row_err(&leak.y);
                    let detected = lr > 16.0 * honest_row.max(1e-3);
                    println!("== mode {mode}: rejects_tree_mask_leaking_sibling_branch: leaked token's row max|err| honest {honest_row:.3e}, leaking mask {lr:.3e}: {}", if detected { "detected by the per-path comparison" } else { "FAIL" });
                    if !detected {
                        return Err("a mask leaking a sibling branch matched the per-path reference".into());
                    }
                }
                Err(e) if e.starts_with("CUSTODIAN_ABORT") => {
                    println!("== mode {mode}: rejects_tree_mask_leaking_sibling_branch: the leaking run aborted on a check ({e})");
                }
                Err(e) => return Err(e),
            }
        }
        results.push(res);
    }
    // Malicious dealer: custodian 0 blends one key of its first dealt spline call (unit sum kept). The evaluators
    // must abort on the one-hot check.
    // Two-plane block: the same malicious dealer blends one key of its first dealt spline_v2 call (rs_blend).
    let onehot = if two_plane { RunCfg { tamper: Some(("rs_blend".into(), 0)), two_plane, ..Default::default() } } else { RunCfg { tamper_onehot: true, trunc_bits, fp61_generic, ..Default::default() } };
    let tamper = run_mode("a", threads, false, &x0, t.min(4), &r, fb, &onehot); // causal: the first 4 reference rows are the 4-token reference
    let tamper_rejected = matches!(&tamper, Err(e) if e.starts_with("CUSTODIAN_ABORT"));
    println!("== malicious-dealer one-hot test: {}", match &tamper { Err(e) => format!("rejected ({e})"), Ok(_) => "ACCEPTED (check failed to fire)".into() });
    let modes_json: Vec<String> = results
        .iter()
        .map(|res| {
            format!(
                "{{\"mode\":\"{}\",\"client_output_mac_ok\":{},\"description\":\"{}\",\"wall_ms\":{:.1},\"online_wall_ms\":{:.1},\"cos_y_vs_f64_reference\":{:.7},\"max_abs_err_y\":{:.4e},\"stage_cosine\":{{{}}},\"custodians\":[{}]{}}}",
                res.mode,
                res.client_mac_ok.map(|b| b.to_string()).unwrap_or("null".into()),
                if res.mode == "a" { "every projection local on each share (8 u8 x s8 byte-limb planes, 0 B); products and nonlinearities in dealer-assisted 3PC with one-round vector-payload AES-DPF splines and the one-hot check" } else if res.mode == "s" { "as mode a, with the six ternary projections (rotations folded in) and in_proj_a/b secret: 2-of-3 replicated shares dealt once by the client, products by rss_matmul and one batched Freivalds check per projection stage; RMSNorm, gated-norm and conv weights secret too (mul_map); A_log/dt_bias still public" } else { "as mode a, with out_proj outsourced to a miner OS process as a Q5 Matrix-LWE Dark-PoUW job (encrypt per custodian, mine + settle, joint decryption over sockets)" },
                res.wall_ms,
                res.online_wall_ms,
                res.cos_y,
                res.max_abs_err_y,
                res.stage_cos.iter().map(|(k, c)| format!("\"{k}\":{c:.7}")).collect::<Vec<_>>().join(","),
                res.custodians.join(","),
                res.miner.as_ref().map(|m| format!(",\"miner\":{m}")).unwrap_or_default(),
            )
        })
        .collect();
    let mut tag_counts = BTreeMap::new();
    for &i in ids {
        *tag_counts.entry(i).or_insert(0usize) += 1;
    }
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_full_layer0_3proc\",\n\"model\":\"Ternary-Bonsai-2.5-27B layer 0 (Gated-DeltaNet + SwiGLU), real weights\",\n\"prompt\":{:?},\n\"tokens\":{t},\n\"distinct_tokens\":{},\n\"processes\":\"client + 3 custodian OS processes (self-exec) over UnixStream; mode b adds a miner process\",\n\"threads_per_process\":{threads},\n\"trace_openings_to_client\":{trace},\n\"reference\":\"f64 forward of the same weights (transformers Qwen3_5GatedDeltaNet semantics, recurrent gated delta rule)\",\n\"reference_ms\":{ref_ms:.1},\n\"spline_correlations\":\"{}\",\n\"malicious_dealer_onehot_test\":{{\"tokens\":{},\"blended_key\":\"(1-delta) e_alpha + delta e_alpha+1, unit sum preserved\",\"rejected_by_custodians\":{tamper_rejected}}},\n\"modes\":[\n{}\n]\n}}\n",
        PROMPT,
        tag_counts.len(),
        if dealer_free { "dealer-free (dark_nonlin::dpf_dkg3; the call's dealer is the helper and deals only the one-hot check tuples)" } else { "rotating dealer" },
        t.min(4),
        modes_json.join(",\n"),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    Ok(())
}

// ------------------------------------------------------------------------------------------------------
// Private LoRA delta `Y = X A B` in authenticated 3PC (`--lora-bench`)
// ------------------------------------------------------------------------------------------------------

/// Dealer of both matrix products, as for the pair-held matrix work in `layer::run_block`.
const LORA_DEALER: usize = 0;

fn parse_lora(spec: &str) -> Result<[usize; 4], String> {
    let v: Vec<usize> = spec.split(',').map(|s| s.trim().parse::<usize>()).collect::<Result<_, _>>().map_err(|_| format!("bad --lora {spec:?}"))?;
    let d: [usize; 4] = v.try_into().map_err(|_| format!("--lora wants T,K,R,N, got {spec:?}"))?;
    if d.contains(&0) {
        return Err(format!("--lora dimensions must be positive, got {spec:?}"));
    }
    Ok(d)
}

/// Custodian side of one private-LoRA call: receive 3-way additive shares of `X (T x K)`, `A (K x r)`,
/// `B (r x N)`, authenticate them in one `auth3`, hand the dealer's shares to the pair, `XA = matmul_pair(X, A)`,
/// `Y = matmul_pair(XA, B)` (dealer [`LORA_DEALER`] for both, so `XA` is already pair-held), one batched MAC
/// check, then open `Y` and its MAC shares to the client. Nothing of the model checkpoint is loaded.
fn lora_custodian(mut p: Party, threads: usize, spec: &str, t_off: Instant) -> Result<(), String> {
    let [t, k, r, n] = parse_lora(spec)?;
    let id = p.id;
    let setup_ms = t_off.elapsed().as_secs_f64() * 1e3;
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let msg = p.net.client.recv().map_err(|e| e.to_string())?;
    if msg.len() < 32 {
        return Err("lora: short client input".into());
    }
    let hdr = dec_u64(&msg[..32]);
    if hdr != [t as u64, k as u64, r as u64, n as u64] {
        return Err(format!("lora: client input dims {hdr:?} do not match --lora {spec}"));
    }
    let (tk, kr, rn) = (t * k, k * r, r * n);
    let body = dec_u64(&msg[32..]);
    drop(msg);
    if body.len() != tk + kr + rn {
        return Err(format!("lora: client sent {} elements, expected {}", body.len(), tk + kr + rn));
    }
    let t_on = Instant::now();
    p.net.set_stage("lora_auth3");
    let all = p.auth3(&body);
    drop(body);
    p.net.set_stage("lora_to_pair");
    let all = p.to_pair(&all, LORA_DEALER);
    let (x, a, b) = (all.range(0..tk), all.range(tk..tk + kr), all.range(tk + kr..tk + kr + rn));
    drop(all);
    p.net.set_stage("lora_xa");
    let xa = p.matmul_pair(LORA_DEALER, &[x], &[a], t, k, r, false).pop().unwrap();
    p.net.set_stage("lora_xab");
    let y = p.matmul_pair(LORA_DEALER, &[xa], &[b], t, r, n, false).pop().unwrap();
    p.net.set_stage("lora_mac_check");
    p.flush();
    p.net.set_stage("lora_output");
    let mut yv = y.v.clone();
    if p.fire("output") {
        yv[0] = fp61_add(yv[0], TAMPER_DELTA);
    }
    p.open_to_client("y", 0, &yv);
    p.send_output_macs(&y);
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("done");
    let lora_stages: Vec<(&String, &StageStat)> = p.net.stats.iter().filter(|(k, _)| k.starts_with("lora_")).collect();
    let on: u64 = lora_stages.iter().map(|(_, s)| s.online_sent).sum();
    let off: u64 = lora_stages.iter().map(|(_, s)| s.offline_sent).sum();
    let rounds: u64 = lora_stages.iter().map(|(_, s)| s.rounds).sum();
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"exchanges\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds, s.exchanges))
        .collect();
    let peer = p.net.peer_bytes();
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"setup_ms\":{setup_ms:.1},\"online_ms\":{online_ms:.1},\"online_sent_total\":{on},\"offline_sent_total\":{off},\"rounds_total\":{rounds},\
\"mac_checked_openings\":{},\"sacrifice_residuals\":{},\"reauthenticated_elements\":{},\"checks\":{{\"mac\":{},\"sacrifice\":{}}},\"tamper\":{:?},\"tamper_fired\":{},\
\"peer_bytes\":[{}],\"client_bytes\":{{\"sent\":{},\"recv\":{}}},\"stages\":{{{}}}}}",
        p.mac_checked,
        p.sacrificed,
        p.reauthed,
        p.checks.mac,
        p.checks.sacrifice,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        peer.iter().map(|(s, r)| format!("{{\"sent\":{s},\"recv\":{r}}}")).collect::<Vec<_>>().join(","),
        p.net.client.sent,
        p.net.client.recv,
        stages.join(","),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

struct LoraRun {
    /// From the first input byte sent to the client's MAC verdict on `Y`.
    online_ms: f64,
    /// Spawn to child exit.
    wall_ms: f64,
    mismatches: usize,
    client_mac_ok: bool,
    custodians: Vec<String>,
}

/// Numeric field `key` of a flat custodian stats object (first occurrence).
fn json_num(s: &str, key: &str) -> f64 {
    let pat = format!("\"{key}\":");
    let i = s.find(&pat).unwrap_or_else(|| panic!("stats lack {key}")) + pat.len();
    let e = s[i..].find(|c: char| !(c.is_ascii_digit() || c == '.' || c == '-' || c == 'e')).map(|e| i + e).unwrap_or(s.len());
    s[i..e].parse().unwrap_or_else(|_| panic!("stats {key} not numeric"))
}

/// INT8 matrix (`|v| <= 127`) from the client's private stream.
fn int8_matrix(s: &mut Stream, len: usize) -> Vec<i64> {
    (0..len).map(|_| s.below(255) as i64 - 127).collect()
}

/// Exact `X A B` over the integers (`|XAB| <= K r 127^3`, far inside `i64`).
fn lora_reference(x: &[i64], a: &[i64], b: &[i64], [t, k, r, n]: [usize; 4]) -> Vec<i64> {
    let mut xa = vec![0i64; t * r];
    for i in 0..t {
        let o = &mut xa[i * r..(i + 1) * r];
        for p in 0..k {
            let xv = x[i * k + p];
            for (acc, &av) in o.iter_mut().zip(&a[p * r..(p + 1) * r]) {
                *acc += xv * av;
            }
        }
    }
    let mut y = vec![0i64; t * n];
    for i in 0..t {
        let o = &mut y[i * n..(i + 1) * n];
        for p in 0..r {
            let v = xa[i * r + p];
            for (acc, &bv) in o.iter_mut().zip(&b[p * n..(p + 1) * n]) {
                *acc += v * bv;
            }
        }
    }
    y
}

/// One client + 3 custodian-process run of the private-LoRA call. `Err("CUSTODIAN_ABORT ...")` when a custodian
/// aborts, `Err("CLIENT_MAC_REJECT")` when the client's output check fails and MAC checks are not weakened.
fn lora_run(dims: [usize; 4], threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<LoraRun, String> {
    let [t, k, r, n] = dims;
    assert!((k * r) as f64 * 127f64.powi(3) < (P61 / 2) as f64, "|XAB| bound exceeds the signed Fp61 range");
    // Client inputs and their exact product (not timed).
    let mut rng = Stream::new(&urandom32(), "client/lora/values", 0);
    let (xv, av, bv) = (int8_matrix(&mut rng, t * k), int8_matrix(&mut rng, k * r), int8_matrix(&mut rng, r * n));
    let yref = lora_reference(&xv, &av, &bv, dims);
    let mut s0 = Stream::new(&urandom32(), "client/lora/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/lora/share1", 0);
    let total = t * k + k * r + r * n;
    let mut sh: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(total));
    for &v in xv.iter().chain(&av).chain(&bv) {
        let (a, b) = (s0.fp(), s1.fp());
        sh[0].push(a);
        sh[1].push(b);
        sh[2].push(fp61_sub(fp61_sub(fp_from_i128(v as i128), a), b));
    }
    drop((xv, av, bv));
    let spec = format!("{t},{k},{r},{n}");
    let dir = std::env::temp_dir().join(format!("b3p-lora-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let t_wall = Instant::now();
    let mut children: Vec<Child> = Vec::new();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--lora", &spec, "--threads", &threads.to_string()]);
        if let Some((class, who)) = tamper {
            if who == i {
                c.args(["--tamper", class]);
            }
        }
        if let Some(w) = weaken {
            c.args(["--weaken", w]);
        }
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let cleanup = |dir: &Path| {
        for f in ["client.sock", "peer0.sock", "peer1.sock", "peer2.sock"] {
            let _ = std::fs::remove_file(dir.join(f));
        }
        let _ = std::fs::remove_dir(dir);
    };
    // A custodian aborted: stop the processes this client started (by their own handles) and report it.
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        let mut codes = Vec::new();
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
        }
        cleanup(&dir);
        format!("CUSTODIAN_ABORT ({what}) exit codes {codes:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m == b"READY" => {}
            Ok(_) => return Err(abort(&mut children, "custodian sent something other than READY".into())),
            Err(e) => return Err(abort(&mut children, format!("before READY: {e}"))),
        }
    }
    let t_online = Instant::now();
    for (i, l) in links.iter_mut().enumerate() {
        let mut msg = enc_u64(&[t as u64, k as u64, r as u64, n as u64]);
        msg.extend_from_slice(&enc_u64(&sh[i]));
        if let Err(e) = l.send(&msg) {
            return Err(abort(&mut children, format!("input send: {e}")));
        }
    }
    drop(sh);
    let recv_all = |links: &mut Vec<Link>| -> Result<Vec<Vec<u8>>, String> { links.iter_mut().map(|l| l.recv().map_err(|e| e.to_string())).collect() };
    let ys = match recv_all(&mut links) {
        Ok(m) => m,
        Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
    };
    let mut y_field = vec![0u64; t * n];
    for m in &ys {
        let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
        if &m[4..4 + tl] != b"y" {
            return Err(abort(&mut children, "unexpected opening tag".into()));
        }
        let sv = dec_u64(&m[8 + tl..]);
        if sv.len() != t * n {
            return Err(abort(&mut children, format!("output share has {} elements, expected {}", sv.len(), t * n)));
        }
        for (acc, v) in y_field.iter_mut().zip(sv) {
            *acc = fp61_add(*acc, v);
        }
    }
    let macs = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"MACS")) => m,
        Ok(_) => return Err(abort(&mut children, "expected MACS".into())),
        Err(e) => return Err(abort(&mut children, format!("MACS: {e}"))),
    };
    let client_mac_ok = client_mac_check(&y_field, &macs);
    let online_ms = t_online.elapsed().as_secs_f64() * 1e3;
    let stats = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"STATS")) => m.iter().map(|x| String::from_utf8_lossy(&x[5..]).to_string()).collect::<Vec<_>>(),
        Ok(_) => return Err(abort(&mut children, "expected STATS".into())),
        Err(e) => return Err(abort(&mut children, format!("STATS: {e}"))),
    };
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            cleanup(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    let wall_ms = t_wall.elapsed().as_secs_f64() * 1e3;
    cleanup(&dir);
    let mismatches = y_field.iter().zip(&yref).filter(|(&f, &e)| fp_signed(f) != e as i128).count();
    let checked = !weaken.unwrap_or("").split(',').any(|w| w == "mac");
    if checked && !client_mac_ok {
        return Err("CLIENT_MAC_REJECT".into());
    }
    Ok(LoraRun { online_ms, wall_ms, mismatches, client_mac_ok, custodians: stats })
}

/// `--lora-bench`: the private LoRA delta `Y = X A B` (all three secret) in the malicious-secure 3PC, per shape,
/// with exact-integer correctness, the client's MAC check, per-custodian bytes and rounds, and the two teeth.
fn lora_bench_main(args: &[String]) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/lora_3pc_bench.json"));
    let configs: Vec<[usize; 4]> = match arg(args, "--lora-configs") {
        Some(s) => s.split(';').map(parse_lora).collect::<Result<_, _>>()?,
        None => vec![[1, 3584, 32, 1024], [16, 3584, 32, 1024], [128, 3584, 32, 1024], [512, 3584, 32, 1024], [1, 17408, 32, 5120], [512, 17408, 32, 5120]],
    };
    let tooth_dims = match arg(args, "--lora-tooth") {
        Some(s) => parse_lora(&s)?,
        None => [16, 3584, 32, 1024],
    };
    let per_cust = |run: &LoraRun, key: &str| -> Vec<f64> { run.custodians.iter().map(|c| json_num(c, key)).collect() };
    let mut rows = Vec::new();
    println!("{:>4} {:>6} {:>3} {:>5} {:>10} {:>38} {:>38} {:>12} {:>5}", "T", "K", "r", "N", "online ms", "online sent per custodian (B)", "offline sent per custodian (B)", "rounds", "mism");
    for dims in &configs {
        let [t, k, r, n] = *dims;
        let run = lora_run(*dims, threads, None, None)?;
        assert_eq!(run.mismatches, 0, "honest LoRA run {dims:?}: reconstructed Y differs from the exact i128 product");
        assert!(run.client_mac_ok, "honest LoRA run {dims:?}: client MAC check failed");
        let (on, off, rd) = (per_cust(&run, "online_sent_total"), per_cust(&run, "offline_sent_total"), per_cust(&run, "rounds_total"));
        let f = |v: &[f64]| v.iter().map(|x| format!("{x:.0}")).collect::<Vec<_>>().join("/");
        println!("{t:>4} {k:>6} {r:>3} {n:>5} {:>10.1} {:>38} {:>38} {:>12} {:>5}", run.online_ms, f(&on), f(&off), f(&rd), run.mismatches);
        // Computed, not measured: payload bytes per call that fixed weights would no longer move if `A` and `B`
        // were authenticated, pair-held and Beaver-masked once (mask reused, `F_A = A - mask_A` and
        // `F_B = B - mask_B` opened once). Frame headers are excluded.
        let w = 8 * (k * r + r * n) as u64;
        let save_on = [w + 2 * w, w + w, w + w]; // auth3 (each) + to_pair (dealer 0) / F openings (pair 1, 2)
        let save_off = [w, 0, 0]; // dealer's MAC corrections for the weight masks
        rows.push(format!(
            "{{\"T\":{t},\"K\":{k},\"r\":{r},\"N\":{n},\"online_ms\":{:.1},\"wall_ms\":{:.1},\"mismatches\":{},\"client_mac_ok\":{},\
\"online_sent_per_custodian\":[{}],\"offline_sent_per_custodian\":[{}],\"rounds_per_custodian\":[{}],\
\"computed_weight_reuse_savings_not_measured\":{{\"online_payload_bytes_per_custodian\":[{}],\"offline_payload_bytes_per_custodian\":[{}]}},\"custodians\":[{}]}}",
            run.online_ms,
            run.wall_ms,
            run.mismatches,
            run.client_mac_ok,
            f(&on).replace('/', ","),
            f(&off).replace('/', ","),
            f(&rd).replace('/', ","),
            save_on.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
            save_off.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
            run.custodians.join(","),
        ));
    }
    // Teeth: custodian 1 is the leading pair holder of dealer 0, so it opens a wrong share of `E = X - mask` in
    // the first product. Real checks must abort; with `--weaken mac` (custodian and client MAC checks off) the
    // run must complete with a wrong Y.
    let fired = |r: &LoraRun| r.custodians.iter().any(|c| c.contains("\"tamper_fired\":true"));
    let strong = lora_run(tooth_dims, threads, Some(("matmul_open", 1)), None);
    let weak = lora_run(tooth_dims, threads, Some(("matmul_open", 1)), Some("mac"));
    let strong_aborts = matches!(&strong, Err(e) if e.starts_with("CUSTODIAN_ABORT"));
    let (weak_ok, weak_fired, weak_mism, weak_client_mac) = match &weak {
        Ok(w) => (true, fired(w), w.mismatches, Some(w.client_mac_ok)),
        Err(_) => (false, false, 0, None),
    };
    let tooth = strong_aborts && weak_ok && weak_fired && weak_mism > 0;
    println!("tooth matmul_open (custodian 1) at {tooth_dims:?}: real checker {}, weakened (-mac) {} with {weak_mism} wrong Y entries (fired {weak_fired}; client MAC check, not enforced, says {weak_client_mac:?}) -> {}", match &strong { Err(e) => format!("REJECTS ({e})"), Ok(_) => "ACCEPTS".into() }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
    let [tt, tk, tr, tn] = tooth_dims;
    let json = format!(
        "{{\n\"benchmark\":\"lora_3pc_bench\",\n\"computation\":\"Y = X A B over Fp61, X (T x K), A (K x r), B (r x N) all secret, random INT8 entries (|v| <= 127), exact integer check\",\n\
\"protocol\":\"3 custodian OS processes over UnixStream, at most one actively malicious, abort; one auth3 of all inputs, to_pair to custodians 1,2 (dealer 0), matmul_pair(X,A) then matmul_pair(XA,B) with dealer 0 (dealt MACs, triple sacrifice), one batched MAC check, open Y and MAC shares to the client\",\n\
\"threads_per_custodian\":{threads},\n\
\"notes\":[\"online_ms runs from the first input byte sent to the client MAC verdict and includes the dealer generating and sending its matrix-Beaver correlations inline (matmul_pair does not preprocess them); offline_sent counts those correlation bytes\",\"bytes are bytes written by each custodian to its peers, including 8-byte frame headers; client link bytes are in custodians[].client_bytes\",\"rounds are Mesh::round() counts per custodian (one per online exchange it takes part in); on one machine over Unix sockets there is no network latency, so add rounds x RTT for a network\",\"matmul_pair masks and opens F = A - mask_A and F = B - mask_B on every call and auth3/to_pair move A and B every call; computed_weight_reuse_savings_not_measured is the payload those would no longer cost with weights authenticated and masked once (computed from the shapes, not measured)\",\"matmul_pair evaluates each single-head product on one thread (par_map over heads only), so --threads does not speed these shapes up\"],\n\
\"runs\":[\n{}\n],\n\
\"tooth_matmul_open\":{{\"T\":{tt},\"K\":{tk},\"r\":{tr},\"N\":{tn},\"deviating_custodian\":1,\"deviation\":\"wrong share of E = X - mask in the first matrix Beaver opening\",\"real_checker_outcome\":{:?},\"real_checker_aborts\":{strong_aborts},\"weakened_check_disabled\":\"mac\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"weakened_wrong_y_entries\":{weak_mism},\"weakened_client_mac_check_unenforced\":{},\"weakened_outcome\":{:?},\"tooth\":{tooth}}}\n}}\n",
        rows.join(",\n"),
        strong.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into()),
        weak_client_mac.map(|b| b.to_string()).unwrap_or("null".into()),
        weak.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into()),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    if tooth { Ok(()) } else { Err("lora bench: matmul_open lacks its tooth".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") {
        custodian_main(&args)
    } else if args.iter().any(|a| a == "--miner") {
        let dir = PathBuf::from(arg(&args, "--dir").unwrap());
        let threads = arg(&args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(3);
        modeb::miner_main(&dir, &model_dir(), threads, arg(&args, "--tamper").as_deref() == Some("modeb_miner"))
    } else if args.iter().any(|a| a == "--lora-bench") {
        lora_bench_main(&args)
    } else {
        client_main(&args)
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
    let _ = (P61, Path::new("."));
}

/// Mode B part of the malicious-custodian suite for the checked `Q5` path (`mpc::coheld5`). Every class runs once
/// against the real checks and once with the named checks disabled. The selective-failure probe shifts one entry
/// of a partial decryption by `k Delta / 8`: the fingerprint check rejects every shift before decryption, while the
/// checks after decryption (Freivalds, message window) see only noise plus shift, so how their acceptance moves
/// with `k` is how it moves with the noise of that entry.
fn suite_modeb_main(args: &[String], threads: usize, x0: &[f32], r: &RefOut, t: usize) -> Result<(), String> {
    let json_path = arg(args, "--json").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_3proc_modeb_active_suite.json"));
    let probes: usize = arg(args, "--probes").map(|s| s.parse().unwrap()).unwrap_or(16);
    let h1 = run_mode("b", threads, false, x0, t, r, 10, &RunCfg::default())?;
    let h2 = run_mode("b", threads, false, x0, t, r, 10, &RunCfg::default())?;
    let noise = max_abs_diff(&h1.y, &h2.y);
    println!("suite-modeb: honest wall {:.0} / {:.0} ms, cos {:.6} / {:.6}, run-to-run max|dy| {noise:.3e}", h1.wall_ms, h2.wall_ms, h1.cos_y, h2.cos_y);
    let fired = |m: &ModeResult| m.custodians.iter().any(|c| c.contains("\"tamper_fired\":true")) || m.miner.as_deref().is_some_and(|s| s.contains("\"tamper_fired\":true"));
    // (class, deviating party (4 = miner), checks disabled in the weakened run, deviation)
    let classes: [(&str, usize, &str, &str); 5] = [
        ("modeb_key", 1, "fingerprint", "custodian uses a key share off by one in one coordinate, in its body share and its hint"),
        ("modeb_msg", 1, "msg,freivalds,range", "custodian sends next a message component off by one and encrypts it"),
        ("modeb_body", 1, "fingerprint,freivalds,range", "custodian adds 2^20 to one entry of its body share"),
        ("modeb_miner", 4, "settle", "miner returns a product off by one in one entry, with the honest lift"),
        ("modeb_dec", 1, "fingerprint,freivalds", "custodian adds 16 Delta to one entry of its partial decryption"),
    ];
    let mut rows = Vec::new();
    let mut all_ok = true;
    for (class, who, weaken, what) in classes {
        let strong = run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), ..Default::default() });
        let weak = run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.into(), who)), weaken: Some(weaken.into()), ..Default::default() });
        let rejected = strong.is_err();
        let (weak_ok, weak_fired, diff) = match &weak {
            Ok(w) => (true, fired(w), max_abs_diff(&w.y, &h1.y)),
            Err(_) => (false, false, f64::NAN),
        };
        let tooth = rejected && weak_ok && weak_fired;
        all_ok &= tooth;
        let why = strong.as_ref().err().cloned().unwrap_or_else(|| "ACCEPTED".into());
        println!("suite-modeb: {class:>12} ({who}): real checker {} ({why}), weakened (-{weaken}) {}, max|dy| {diff:.3e} -> {}", if rejected { "REJECTS" } else { "ACCEPTS" }, if weak_ok { "accepts" } else { "rejects" }, if tooth { "tooth" } else { "FAIL" });
        rows.push(format!(
            "{{\"class\":\"{class}\",\"party\":{who},\"deviation\":\"{what}\",\"real_checker\":\"{}\",\"real_outcome\":{why:?},\"weakened_check_disabled\":\"{weaken}\",\"weakened_accepts\":{weak_ok},\"weakened_tamper_fired\":{weak_fired},\"weakened_max_abs_dy\":{},\"weakened_dy_above_honest_noise\":{},\"tooth\":{tooth}}}",
            if rejected { "rejects" } else { "accepts" },
            if diff.is_finite() { format!("{diff:.4e}") } else { "null".into() },
            diff > noise,
        ));
    }
    // Selective-failure probe: shifts of 2, 3 and 4 eighths of Delta in one entry of a partial decryption.
    let shifts = [2u64, 3, 4];
    let mut probe_rows = Vec::new();
    let mut rates = Vec::new();
    let mut strict_all = true;
    for k in shifts {
        let class = format!("modeb_dec_eighths:{k}");
        let strict = run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.clone(), 1)), ..Default::default() }).is_err();
        let accepted = (0..probes).filter(|_| run_mode("b", threads, false, x0, t, r, 10, &RunCfg { tamper: Some((class.clone(), 1)), weaken: Some("fingerprint".into()), ..Default::default() }).is_ok()).count();
        strict_all &= strict;
        rates.push(accepted);
        println!("suite-modeb: shift {k} Delta / 8: real checker {}; without the fingerprint check (Freivalds and window on) accepted {accepted}/{probes}", if strict { "REJECTS" } else { "ACCEPTS" });
        probe_rows.push(format!("{{\"shift_eighths_of_delta\":{k},\"real_checker_rejects\":{strict},\"weakened_accepted\":{accepted},\"weakened_runs\":{probes}}}"));
    }
    let spread = rates.iter().max().unwrap() - rates.iter().min().unwrap();
    let probe_ok = strict_all && 2 * spread >= probes;
    all_ok &= probe_ok;
    println!("suite-modeb: selective-failure probe: acceptance after decryption moves by {spread}/{probes} across shifts -> {}", if probe_ok { "noise-dependent, tooth" } else { "FAIL" });
    let json = format!(
        "{{\n\"benchmark\":\"bonsai27b_3proc_modeb_active_suite\",\n\"tokens\":{t},\n\"threads_per_process\":{threads},\n\"honest\":{{\"wall_ms\":[{:.1},{:.1}],\"cos_y\":[{:.7},{:.7}],\"run_to_run_max_abs_dy\":{noise:.4e}}},\n\"caught\":[\n{}\n],\n\"selective_failure_probe\":{{\"deviation\":\"custodian adds k Delta / 8 to one entry of its partial decryption\",\"weakened_check_disabled\":\"fingerprint\",\"by_shift\":[{}],\"tooth\":{probe_ok}}},\n\"all_teeth\":{all_ok}\n}}\n",
        h1.wall_ms,
        h2.wall_ms,
        h1.cos_y,
        h2.cos_y,
        rows.join(",\n"),
        probe_rows.join(","),
    );
    std::fs::write(&json_path, json).map_err(|e| e.to_string())?;
    println!("wrote {}", json_path.display());
    if all_ok { Ok(()) } else { Err("Mode B suite: a class lacks its tooth".into()) }
}
