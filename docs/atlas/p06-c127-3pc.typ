#import "style.typ": *

#let stg(pos, nm, title, body, c, w: 170pt, dash: none, tag: none) = box-node(P(..pos),
  align(left, stack(spacing: 5pt, text(size: 13.5pt, weight: "bold", fill: c.darken(15%), title), text(size: 11.8pt, body), ..if tag != none { (tag,) } else { () })),
  c, name: nm, w: w, shape: fletcher.shapes.rect, inset: 8pt, th: 1.7pt, dash: dash, fill: white)
#let band(x, y, w, ht, label, c) = place(top + left, dx: x, dy: y, box(width: w, height: ht, fill: tint(c, a: 93%), radius: 5pt, inset: 7pt,
  align(top + left, text(size: 11.5pt, weight: "bold", fill: c.darken(10%), tracking: 0.5pt, upper(label)))))

#let p06 = [
  #header(6, "The C₁₂₇ pipeline, the committee, and reproducible tokens", [A one-limb upload becomes a deep ciphertext on one server, runs a block with no round trip, and is checked before the key touches it.], part: "II · Confidential compute")
  #block(width: 100%, height: 336pt, {
    band(0pt, 0pt, 200pt, 336pt, "client", c-dreg)
    band(208pt, 0pt, 1104pt, 336pt, [one untrusted server · `GpuUplift`: Vulkan 30-bit kernels `pw32` · `auto32` · `ks_r32`, nothing returns to the host mid-pipeline], c-hf)
    band(1320pt, 0pt, 192pt, 336pt, "client", c-dreg)
    place(top + left, dx: 0pt, dy: 30pt, diagram(spacing: 0pt, edge-stroke: 1.5pt, mark-scale: 70%, label-size: 11.5pt, edge-corner-radius: 6pt,
      node(P(0, 0), [], stroke: none),
      stg((100, 92), <in>, "Ingress", [`OneShotEphemeral` key; one 30-bit limb, sparse secret. Floor (n, h) = (2,048, 264), 128.2 q; `ProductionOnly` refuses less before any key exists.], c-dreg, w: 184pt),
      stg((330, 92), <raise>, "ModRaise · KS · Trace_X", [the server expands `a` from the XOF, raises to the full chain, switches sparse → dense key.], c-hf, w: 196pt),
      stg((560, 92), <cts>, [`CoeffToSlot_W`], [double-hoisted 6 × 3 BSGS over the 18 conjugates of C₁₂₇⁽⁷⁾; rotated diagonals are public.], c-hf, w: 196pt),
      stg((790, 92), <strip>, "Wrap strip", [removes `q₀·I`: P₁₂ + 6 squarings at the floor (K = 40, 11 limbs), max error 1.2e-4, clip bound 2⁻⁵³ per coefficient.], c-hf, w: 196pt),
      stg((1030, 92), <blk>, [`[GDN, RMSNorm, GDN]`], [plaintext-weight GEMMs, bilinear gates, and a blinded one-scalar inverse-RMS refresh on the 18 + 3 chain.], c-hf, w: 214pt),
      stg((372, 246), <gpu>, "Device parity", [every op is canonical modular arithmetic or a deterministic centred lift, so device and CPU residues are equal; one test asserts zero mismatches after each stage.], c-hf, w: 290pt, dash: "dashed", tag: landed),
      stg((694, 246), <em>, [Server-side `EvalMod` refresh], [raise → key switch → trace → `CoeffToSlot_W` → `EvalMod`, to lift the leveled-depth ceiling; GDN layers on `gemm_pt32`.], c-warn, w: 320pt, dash: "dashed", tag: flight),
      stg((1040, 246), <eg>, "Egress and flooding", [mod-switch to one limb; constant-time order-4 B-spline flooding over the *joint* vector of all channels (`IND-CPA^D`), hard bound |z| ≤ 2W.], c-hf, w: 340pt),
      stg((1416, 92), <vf>, "Verify, then decrypt", [exact shape, canonical residues, 4-probe ring-Freivalds over the transcript. Only a `VerifiedCiphertext` reaches the key.], c-ok, w: 178pt),
      edge(<in>, <raise>, "-|>"), edge(<raise>, <cts>, "-|>"), edge(<cts>, <strip>, "-|>"), edge(<strip>, <blk>, "-|>"),
      edge(<blk>, <eg>, "-|>"), edge(<eg>, P(1416, 246), <vf>, "-|>"),
      edge(<blk>, <em>, "<|-|>", stroke: (paint: c-warn, dash: "dashed")),
    ))
  })
  #v(10pt)
  #grid(columns: (1fr, 1fr, 1fr), column-gutter: 12pt,
    panel("Security floors and their reasons", c-hf, tag: landed, ht: 478pt,
      stack(spacing: 11pt,
        kv(kw: 150pt, size: 14pt, gap: 7pt,
          key([`Standard128Compact`]), [n = 1,024, ≤ 11 primes: *130.8 q*],
          key([`Standard128Deep`]), [n = 2,048, ≤ 21 primes: *139.8 q*],
          key("sparse ingress"), [(n, h) = (2,048, 264): *128.2 q*, dual hybrid]),
        note(size: 13.5pt)[*The subring ingress is dead.* The sparse key is `s₀(Y)·1` in O_W, so an ingress ciphertext is 18 independent RLWE samples of dimension n sharing `s₀`, not one instance of dimension 18n. At h = 32 the estimator gives 29.1 q; no n below 2,048 reaches the floor. The 144× subring upload has no production setting; the secure ingress is the full-ring one-limb upload (18×).],
        note(size: 13.5pt)[*Flooding width.* W ≥ 2^λ · e_max · √(0.8 N) over the joint coefficient vector, from an exact Hellinger enumeration; the modulus check needs no tail factor.],
        text(size: 13pt, fill: muted)[Built on the same ring: `c127_ctct_lora` (ciphertext × ciphertext adapters), `private_finetune`, `kv_prefix_vault` (`HFKVLT02`, AES-256-GCM-SIV). Not yet measured: the h = 264 suite, B-spline precision, any GPU run. Verified end to end today: GEMM-plus-tensor circuits only.])),
    panel([Malicious 3PC · `dark-3pc-core` + `dark-nonlin`], c-kg, tag: landed, ht: 478pt,
      stack(spacing: 11pt,
        text(size: 14pt)[Replicated sharing over P61 = 2⁶¹ − 2⁵⁴ + 1 with Ext2 MACs; exact nonlinearities (RMSNorm, guard-bucket SiLU, 8k softmax, Gated-DeltaNet) by DPF / DCF splines. One of three may be malicious; the protocol aborts before opening a corrupted wire.],
        kv(kw: 104pt, size: 13.6pt, gap: 7pt,
          key([`TcpMesh`]), [seats 0–2 custodians, 3 client, 4 miner. Four messages: fresh X25519 + ML-KEM-768 (1,184 B key, 1,088 B ciphertext), both secrets and the transcript hash into TurboSHAKE256; each side signs with Ed25519 *and* ML-DSA-44; key confirmation under AEAD.],
          key("roster"), [refused if two seats share an operator id or a key: custodian diversity is structural.],
          key("GEMM"), [M61 matrix kernels with a Vulkan path (`mpc/gemm_m61.rs`); tiled and SIMD on CPU.],
          key("rounds"), [109–179 per layer today. Batching openings into vector rounds is #flight.]),
        text(size: 13pt, fill: muted)[Statistical terms: truncation 70-bit, nonlinear masks 40-bit. No UC proof.])),
    panel([`VerifiableTokenMode`], c-dreg, tag: landed, ht: 478pt,
      stack(spacing: 11pt,
        text(size: 14pt)[A token is a deterministic function of the weights and the prompt, on any machine. That is what lets a disputed token be recomputed rather than argued about.],
        kv(kw: 104pt, size: 13.6pt, gap: 7pt,
          key("arithmetic"), [`verifiable_math`: sequential `f64`, no fused multiply-add, no libm. SiLU, sigmoid, softplus, exp and the RoPE `powf` / `sin_cos` are one versioned computation with golden vectors.],
          key("state"), [`ChunkBuf`: the integer `ChunkBufClear` Gated-DeltaNet state. `ExactFp32` state is refused.],
          key("LM head"), [streamed or integer-quantized only; the parallel `f32` FMA head is not reproducible and is refused.],
          key("argmax"), [canonical lowest index, shared with `bonsai-model`.],
          key("commitments"), [BLAKE3 over activations and logits per token (`VerifiableTokenProof`).]),
        text(size: 13pt, fill: muted)[Open before the vectors freeze: `exp` returns ∞ on the interval 709.436 ≤ x < 709.783; `ln 2` is not split Cody–Waite; `softplus` loses precision between −20 and −1. Determinism is unaffected by the last two.])))
  #footer("hfhss/crates/dark-pouw/src/{partial_uplift,c127_gpu,c127_gpu_uplift,c127_bootstrap,c127_coeff_gemm,single_server_fhe}.rs, shaders/fhe/{pw32,auto32,ks_r32}.comp, spikes/c127_subring_ingress_estimate.py; dark-3pc-core net/tcp.rs, mpc/gemm_m61.rs; dreggference-node bonsai_engine.rs, verifiable_math.rs. Compile-checked; no GPU run and no timing yet.")
]
