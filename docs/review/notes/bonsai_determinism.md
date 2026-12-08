# Bonsai 2.5: what makes one token bit-reproducible (read-only audit, 2026-12-08)

Paths: N = dreggference/crates/dreggference-node/src, B = hfhss/crates/bonsai-model/src.

## Headline
1. The node engine is nearly all sequential f64 with IEEE-exact ops (+,*,/,sqrt) and f32 casts. Its platform
   dependence is concentrated in (a) libm transcendentals (exp, ln, powf, sin_cos), (b) the local FP32 lm_head
   SIMD/FMA kernels, (c) one ColSharedExp log2 mode. Everything else is deterministic on any IEEE machine.
2. The 3PC engine is NOT deterministic: every truncation is pair-seeded probabilistic trunc_rns with fresh OS-random
   pair seeds per session. There is no cleartext integer evaluator that reproduces it.
3. ChunkBufClear is the only exact integer core in the repo (GDN recurrence). It is round-half-up, not trunc_rns.
4. No test compares the node engine to model_full.rs, to the 3PC engine, or to the C++ worker on the same weights.
   The only cross-engine reference is stock llama.cpp top-10 logits (ignored test, tolerance 0.12/0.15).

(See the final chat message for the tables; this file is the same content with line refs.)

## Part 1 inventory (N/bonsai_engine.rs unless noted)
- embed 1069-1105: trit(i8)*f16 scale -> f32 mult, deterministic. f16_to_f32_fast fast_lm_head.rs:29 (exhaustive test 11384).
- rotate_forward/inverse 1023/1042 -> B/hadamard.rs:106 signed_fwht_f32: f32 add/sub in fixed radix-4 stage order,
  scale 1.0f32/(block as f32).sqrt(). Deterministic (no FMA, no threads).
- rmsnorm_rows 1156-1178: f64 sequential sum of squares, 1/sqrt (IEEE exact), (x*inv*w) in f64 then as f32. Deterministic.
- silu_f64 1136, sigmoid_f64 1141, softplus_f64 1146: f64 exp / ln: libm-dependent.
- apply_partial_rope 1181-1231: theta.powf (1203) and sin_cos (1217) in f64: libm-dependent.
- causal_conv1d_silu 1587-1633: f64 accumulation over 4 taps in tap order, silu_f64 (exp) -> f32.
- f32_linear_rows 7941 (ssm_alpha/ssm_beta, client-local): f64 sequential dot -> f32. Deterministic.
- GDN L2 norm 8135-8150: f64 sequential sums, sqrt. Deterministic.
- GDN gates 8154-8159: sigmoid_f64, softplus_f64, g.exp(): libm-dependent.
- GDN ChunkBuf (default) B/layer_rns.rs:1477 step_layer_f32 -> 1315 step_layer_f64: inputs cast f32->f64, quantised with
  (x*2^F).round() as i64 (f64 round half away from zero), integer i128 core, trunc() 1286 = (x + 2^(s-1)) >> s
  (round half up), output (o_j as f64)*2^-22 -> f32. Deterministic; the only integer nonlinearity-free recurrence.
- GDN ExactFp32 (opt-in) 1256-1313: f32 state, rayon over heads (independent), sequential over i per column. Deterministic
  as written (Rust does not contract to FMA); autovectorisation is across j only (SUSPECTED benign).
- gated RMSNorm 8176-8185: rmsnorm_rows with eps*hd (ChunkBuf) then f64 normed*silu(z) -> f32.
- full attention 7971-8056: q/k rmsnorm, RoPE, f64 sequential dot, f64 exp softmax (8035), f64 sequential denominators,
  sigmoid_f64 gate. KV cache f32. libm-dependent via exp, sin_cos, powf.
- ffn tail 8059-8087: f32 residual adds (8071, 8084), rmsnorm, silu_f64(g)*u in f64 -> f32 (8079).
- run_projection 7880: rotate then backend.project_rotated.
- quantize_activations_absmax gguf_import.rs:1746: f32 amax, scale=amax/qmax (f32 div), inv=qmax/amax, (v*inv).round()
  (f32, half away from zero) clamp -> i16. Deterministic IEEE. THIS is what is encrypted/sent: committed surface.
- balanced-radix split 2086 (i16) / gguf_import ~1790 (i8): pure integer. Recombine recombine_balanced_radix_i128: exact.
- dequant (e.g. 3818-3829, 6091 path): (y_int as f64 * f64(act_scale f32) * f64(col_scale f32)) as f32. Deterministic.
- quantize_ptq1_columns gguf_import.rs:1325: ColMaxNorm7 step = s_max/q_max (f32 div) deterministic; ColSharedExp uses
  s_max.log2().floor() (gguf_import.rs:1159): libm-dependent (only that mode). quantize_group 1171 uses f64 ratio .round().
- lm_head_rows 938: rmsnorm (f64), then stream path = run_projection (as above) OR local:
  * apply_col_quant_* : integer SIMD dot + float scale, test asserts bit-exact vs scalar (11463). Deterministic.
  * apply_fp32_*  (fast_lm_head.rs): aarch64 vfmaq_f32 (1043), x86 _mm256_fmadd_ps (1778), runtime feature detection
    (2389), rayon tiles. Platform/lane-order dependent; tested only to 1e-4 vs scalar (bonsai_engine.rs ~11470).
- argmax_f32 8545 -> fast_lm_head.rs:2632: NaN skipped, total_cmp, tie -> HIGHER index (better_logit 2619).
  B/fast_lm_head.rs:811 and model_full::argmax_margin use LOWEST index on ties: the two engines disagree on ties.
  generate_greedy 8575+ is greedy only; no sampling in that path.
- MTP forward_mtp 8468-8542: same op set (rmsnorm x3, eh_proj, attention mixer, silu, lm_head w/ shared_head_norm).
- Committed/signed: only the integer activations and the worker's integer outputs are checked (receipts). I did NOT
  read the receipt/signing code, so "feeds something signed" = SUSPECTED for everything except quantised activations.

## Part 2
- model_rns.rs (217 lines) is only `step_with_hidden_and_backend`; no clear twin. layer_rns.rs / attn_rns.rs have no
  cleartext integer evaluator of the shared computation. layer.rs has IntProj::gemm/entry_ref (integer GEMM only).
- attn_reference (attn_rns.rs:411) = f64 reference (attn_core_f64_cfg), compared to 3PC with cos>0.9999, max err <1e-2
  (attn_rns.rs:3022 test, 3077-3079), ignored real-weight variant 2444 (cos>0.9999).
- ChunkBufClear (layer_rns.rs:1202) claims to "match the 3PC GdnChunkBufState algebra exactly" (1196) but no test runs
  ChunkBufClear and ChunkBufRns on the same inputs; both are compared to an exact f64 GDN instead (lib.rs:822, 880, 934, 1020).
- trunc_rns is probabilistic: layer_rns.rs:11 "errs in (-2,2) output units"; dark-nonlin/src/rns_trunc.rs:1,14-18:
  y = floor((x + R + 2^(s-1))/2^s), R = sum of three pair masks' rho. Seeds: dark-3pc-core/src/net.rs:322-327 os_random_32.
  => output differs run to run. CONFIRMED. trunc_v gives {-1,0,1} (layer_rns.rs:11).
- ClearTruncMode::Exact is deterministic round-half-up (layer_rns.rs:1298-1299). It does not avoid the 3PC
  non-determinism: it is a different rule from trunc_rns. ClearTruncMode::TruncRns (1193) is a {-1,0,1} jitter model
  (not (-2,2)) with a fixed seed, used only to torture-test error growth.
- Tables: VecSplineTable::from_fn (dark-nonlin/src/vec_spline3pc.rs:106) and RoPE rows (attn_rns.rs:1105) are built with
  f64 exp/cos/powf then .round() at setup: integer tables depend on libm unless frozen as data.
- Nonlinearities in 3PC are spline tables (SiLU quad256 layer.rs:317, exp tables), Newton rsqrt (layer.rs:289), tournament
  max/softmax: different functions from the node engine's libm exp. They approximate the same real model; they are not
  the same integer function.

## Part 3 tests that compare two things
Node (bonsai_engine.rs): same engine, different projection backend (ClearFp32Backend vs streamed): 8942 cos>0.9995;
9004 MTP cos>0.9995 + argmax eq; 9130 TCP worker projection cos>0.9999; 9249-9269 3PC ColMaxNorm7 cos>0.9999/0.9995;
10541 cos>0.9995; 10941 token eq + cos>0.999999 (failover); cli_total.rs:1310 runtime verify-fp32 token eq + cos>0.9999.
Bit-equal: 9475 fused vs parts on every backend; 11463 col-quant SIMD vs scalar; 1421/1667/1716 state_bit_eq.
Tolerance: ~11470 fp32 SIMD vs scalar max_err<1e-4.
External: 9736-9830 (ignored) vs stock llama.cpp top-10: tokens eq, |logit diff| <0.12 (fp32) / <0.15 (stream), overlap>=9/10,
cos>0.9999. No node-vs-model_full, node-vs-3PC, node-vs-C++-worker whole-token test (node does not import model_full/model_rns;
rg shows only layer::FQ and ChunkBufClear uses).
bonsai-model: attn_rns.rs:2110 (f64 vs f64 mlx transcription <1e-9); lib.rs:677 (3PC chunkbuf vs 3PC GdnPast <5e-3);
lib.rs:934/1020 3PC vs f64 (cos>0.999); lib.rs:880 ChunkBufClear vs f64 (cos>0.998, s_rel<5e-4);
lib.rs:1360, 1463 ChunkBufClear rollback bit-exact vs sequential (self-consistency).
model_full.rs:904 bit-equal reference_forward vs full_forward (f64 vs itself).
Runtime: dark-pouw bin full_run.rs:369-420 prints 3PC greedy tokens against model_full greedy tokens with top-2 margins
(and debug cos / max err per layer); a report, not an asserting test.

## Part 4 proposal: see final message.

## Not read
Receipt/signing code; stream_dispute.rs; C++ worker sources; dpw_packed_gpu cpp_header; layer_rns.rs lines outside
1130-1530 and 1-60; attn_rns.rs outside samples; dark-3pc-core trunc_rns gate body; model.rs/model_full.rs bodies beyond
grep; mtp.rs; Lean specs; gguf tokenizer; quantize_group body in full; all remaining node backends' dequant (assumed same
as the 3818 one: fused-projection bit-exact test 9475 supports it).
