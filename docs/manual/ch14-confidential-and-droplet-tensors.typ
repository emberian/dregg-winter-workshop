#import "_style.typ": *
#import "_diagrams.typ": *

= Confidential inference and distributed tensor computing <ch-confidential-tensors>

Chapter 13 (@ch-dreggference) asked whether a worker computed the right thing. This chapter asks what the worker *learned* while doing it. The answer depends on what is secret. Sometimes only the prompt is private and the weights are public. Sometimes a user holds a private adapter on top of a public model. Sometimes the weights, the prompt and every intermediate activation must stay hidden from every single machine. Each case has a different cheapest protocol, and the protocols differ in how many parties must stay honest:

#manual-table(
  (96pt, 92pt, 1fr, 98pt),
  [*Setting*], [*What is secret*], [*Who must be honest*], [*Construction*],
  [Crowd of edge devices], [Input rows $X$], [Nobody for correctness; privacy holds against any $T$ colluding devices, and above $T$ rests on LPN], [`Dragon's Breath` (`DRGBRTH1`)],
  [One untrusted server], [A private adapter and its inputs], [Nobody for privacy (one key holder); no integrity], [$C_(127)^((7))$ `ct × ct` LoRA],
  [Three custodians], [Weights, prompt, activations], [At least two of three; one may be actively malicious (security with abort)], [`HFHSS` two-plane RNS gates, `MaliciousTreeRam`],
  [A proving committee], [The witness of a proof], [Soundness: nobody; zero knowledge: at least one seat], [`coAkita71`, `coZoda`],
)

== Dragon's Breath: exact products from an unreliable crowd

=== What breaks first

Suppose a client wants $Y = X W$ where $X$ (the activations of a prompt) is private, $W$ (a projection of an open model) is public, and the available compute is a crowd of phones, browser tabs and home GPUs. Three simple designs fail in three different ways.

Sending $X$ in the clear to a volunteer leaks the prompt to whoever runs the device. Hiding $X$ with a one-time mask $X + R$ works for one device, but the client must then compute $R W$ itself, which costs as much as the original product.

Splitting the *inner* dimension $K$ instead, so that each device holds a slice of $W$'s rows and returns a partial sum, keeps device memory small but makes every device return a full-width answer. Measured at the `Ternary-Bonsai-2.5-27B` MLP shape ($K = 5120$, $N = 17408$), this inner-dimension mode needs 31 devices' worth of full results, a return wire of $31.0 times$ the clear result. Cutting along output columns instead needs $1.5 times$ (test `profile_reports_strip_and_inner_k`).

Waiting for every device makes the whole product as slow as the slowest phone, and a single device that returns garbage poisons the result undetectably.

`Dragon's Breath` addresses each failure on its own axis. All arithmetic is over the Mersenne field $FF_p$ with $p = 2^(31) - 1$ (`M31`), so results are exact integers. The wire protocol `DRGBRTH1` has three steps: *spray* turns private rows into masked droplets, *catalyze* is a device multiplying a droplet by a public weight strip, and *ignite* is the client filtering, decoding and unmasking.

=== The row axis: a ramp, a fountain and a noise floor

$X$ is cut into $k$ row blocks $X_1, ..., X_k$, and the client draws $T$ uniform mask blocks $R_1, ..., R_T$. Droplet $m$ is
$ q_m = sum_j a_(m j) X_j + sum_(t) c_(m t) R_t + G e_m. $
The data coefficients $a_m$ are systematic for $m < k$ and afterwards a robust-soliton LT draw, so the code is rateless: any identifier below $2^(31) - T - 1$ names a valid droplet, and the client can keep spraying until enough answers return. The mask coefficients form a Cauchy row, $c_(m t) = 1 / (beta_m - t)$ with $beta_m = T + 1 + m$. Any $T$ rows of a Cauchy matrix are linearly independent, so any $T$ droplets are jointly uniform whatever $X$ is. That is Shannon secrecy, with no computational assumption. The last term is a Dual-LPN mask: $G$ comes from a public Repeat-Accumulate-Accumulate code and $e_m$ is sparse noise. It protects $X$ once a coalition holds *more* than $T$ droplets, at which point the ramp alone would be solvable.

The device computes $q_m W$, one plain matrix product. The client never computes $R_t W$. Those products are simply further unknowns of the decoding system, which is why ignition needs $k + T$ independent droplets rather than $k$. Ignition subtracts the noise contribution $e_m^top H W$ using a precomputed hint $H W = G^top W$, peels the sparse LT rows with inactivation, and solves the dense remainder by Gaussian elimination.

#example-box([A one-mask ramp over $FF_7$])[
  Work over $FF_7$ with one scalar secret $x = 3$, one mask $r = 6$ ($T = 1$), no noise, and a public weight $w = 5$. Droplet 0 is systematic: $beta_0 = 2$, so $c_0 = 2^(-1) = 4$ and $q_0 = x + 4 r = 27 equiv 6$. Droplet 1 is an LT draw with $a_1 = 2$: $beta_1 = 3$, $c_1 = 3^(-1) = 5$, and $q_1 = 2 dot 3 + 5 dot 6 = 36 equiv 1$.

  *Privacy against one device.* A device that sees only $q_0 = 6$ learns nothing: for every candidate $x'$ the mask $r' = (6 - x') dot 4^(-1) = 2(6 - x')$ explains the droplet. A device that sees *both* droplets solves for $x$ and $r$. This is why the engine assigns devices to disjoint clusters so that no device sees more than $T$ droplets of one ramp.

  *Ignition.* The devices return $y_0 = 6 dot 5 equiv 2$ and $y_1 = 1 dot 5 equiv 5$. The client treats $u = x w$ and $v = r w$ as unknowns: $u + 4 v = 2$ and $2 u + 5 v = 5$. Substituting $u = 2 - 4 v$ gives $4 - 3 v equiv 5$, so $v = 2$ and $u = 2 - 8 equiv 1$. Indeed $x w = 15 equiv 1$, and the client never multiplied the mask by $w$.
]

#invariant-box(
  "Disjoint Cauchy ramp privacy",
  [For the exact encoder in `spray.rs`, with mask row $(beta - alpha_t)^(-1)$, any $m <= T$ droplets at distinct $beta$ disjoint from the poles $alpha$ admit an explicit bijection on mask space $FF^T$ carrying every view of secret $x_1$ to a view of secret $x_2$. Separately, `t_collusion_privacy` proves the same for a polynomial ramp with scalar secret, and `nested_security` shows that adding a uniform ramp to any masked value keeps it uniform, with total-variation distance bounded by the mask's.],
  src: "dragons-breath/lean/DragonsBreath/CauchyRampAndFloors.lean (cauchy_ramp_disjoint_t_privacy) · DropletSwarm.lean · PositiveCryptanalysis.lean",
)

The LPN floor is sized by an information-set-decoding cost model. At inner dimension 576 and code length 2304, the default `Everyday80` preset uses noise weight 73, which the README's Prange table credits with 80.9 bits post-quantum and 141.6 classical. `Standard128` uses weight 116, for 128.2 and 236.0 bits. Tests check that one weight lower misses the target at inner dimensions 576, 1536 and 4096. The repository is explicit about what this rests on. LPN hardness is an assumption, the model covers Prange only, and the RAA minimum distance (lightest word found: 2297, against a Gilbert–Varshamov floor of 1664) is a measured upper bound, not a proof.

=== The column axis: a Reed–Solomon strip fountain

$W$ is cut along its output columns into $B$ strips $W_0, ..., W_(B-1)$. The device assigned task point $a$ holds one coded strip
$ C_a = sum_(s=0)^(B-1) a^s W_s $
and answers $q C_a$. For each output column, the answers across tasks are evaluations at the points $a$ of a polynomial of degree below $B$ whose coefficients are the wanted $q W_s$. Collecting $n >= B + 2 e$ answers lets Berlekamp–Massey decoding with erasure interpolation recover every $q W_s$ while correcting $e$ wrong answers. Missing answers from stragglers are erasures, which cost one point each instead of two. No column mask is needed, because $W$ is public and $q$ is already masked. On `SmolLM2-135M` the largest coded strip a device holds is 147,456 bytes.

#example-box("Decoding past a liar")[
  Take $B = 2$ strips over $FF_7$, with true answers $q W_0 = 3$ and $q W_1 = 5$, so device $a$ should return $f(a) = 3 + 5 a$. Four devices at $a = 1, 2, 3, 4$ should send $1, 6, 4, 2$; device 3 lies and sends $0$. With $n = 4 = B + 2 e$ and $e = 1$, the decoder finds the unique line agreeing with at least three points: through $(1, 1)$ and $(2, 6)$ the slope is 5, giving $f(a) = 5 a + 3$, which also matches $(4, 2)$ since $23 equiv 2$. It reads $q W_0 = f(0) = 3$ and $q W_1 = 5$, and flags device 3 because $f(3) = 18 equiv 4 != 0$. Anyone holding $q$ and the public strip $C_3 = W_0 + 3 W_1$ can recompute $q C_3$ and confirm the accusation without trusting the client.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // client spray column
    rect((0.0, 0.3), (2.4, 4.6), radius: 0.12, fill: rgb("#eef4fa"), stroke: 0.7pt + rgb("#1f4e78"))
    content((1.2, 4.3), text(size: 7.8pt, weight: "bold")[Spray (client)])
    content((1.2, 2.45), box(width: 2.2cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.9pt)
      [$X_1..X_k$ plus $T$ masks $R_t$\ Cauchy row $c_(m t)$\ LT coefficients $a_m$\ LPN noise $G e_m$\ #v(2pt) droplets $q_1, q_2, ...$]
    }))
    // grid of tasks: rows droplets 0..3, cols strips tasks a=1..5
    let gx = 3.3
    let gy = 0.55
    let cw = 1.05
    let ch = 0.82
    for j in range(5) {
      content((gx + j * cw + cw / 2, gy + 4 * ch + 0.32), text(size: 6.8pt)[$C_#(j + 1)$])
    }
    content((gx + 2.5 * cw, gy + 4 * ch + 0.75), text(size: 7.6pt, weight: "bold")[Catalyze: device $a$ holds strip $C_a = sum_s a^s W_s$])
    for i in range(4) {
      content((gx - 0.32, gy + (3 - i) * ch + ch / 2), text(size: 6.8pt)[$q_#(i + 1)$])
      for j in range(5) {
        let bad = (i == 1 and j == 2) or (i == 3 and j == 0)
        let lost = (i == 0 and j == 4) or (i == 2 and j == 1)
        let x0 = gx + j * cw
        let y0 = gy + (3 - i) * ch
        let fc = if bad { rgb("#f6d5d5") } else if lost { luma(235) } else { rgb("#f3f7ee") }
        rect((x0 + 0.04, y0 + 0.04), (x0 + cw - 0.04, y0 + ch - 0.04), radius: 0.06, fill: fc, stroke: 0.45pt + luma(130))
        let lbl = if bad [lie] else if lost [—] else [$q C_a$]
        content((x0 + cw / 2, y0 + ch / 2), text(size: 6.6pt, fill: if bad { rgb("#8a2424") } else { luma(40) })[#lbl])
      }
    }
    // arrow from spray to grid
    line((2.45, 2.4), (3.0, 2.4), stroke: 0.9pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    // ignite box
    let ix = gx + 5 * cw + 0.45
    rect((ix, 0.3), (ix + 3.55, 4.6), radius: 0.12, fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#7a4b1e"))
    content((ix + 1.77, 4.3), text(size: 7.8pt, weight: "bold")[Ignite (client)])
    content((ix + 1.77, 2.4), box(width: 3.3cm, {
      set par(justify: false, leading: 0.42em)
      set text(size: 6.9pt)
      [*1.* Per droplet row: RS decode with $n >= B + 2 e$; stragglers are erasures, liars are errors.\
       *2.* SlashCert names the column and task: evidence for the court.\
       *3.* Spark check $y r_p = q (W r_p)$ with secret probes.\
       *4.* Subtract $e^top H W$, peel LT rows, solve $X_j W$ and $R_t W$.]
    }))
    line((gx + 5 * cw + 0.05, 2.4), (ix - 0.05, 2.4), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    content((gx + 2.5 * cw, 0.15), text(size: 6.8pt, fill: luma(70))[red: poisoned answers (errors) · grey: stragglers (erasures)])
  }),
  kind: image,
  supplement: [Figure],
  caption: [The two axes of `Dragon's Breath`. Rows carry privacy (Cauchy ramp, LT droplets, LPN noise); columns carry memory, bandwidth and fault tolerance (Reed–Solomon strip fountain). Each droplet goes to every strip task, and the client decodes each droplet's row of answers before checking and igniting.],
) <fig-dragons-grid>

=== Filtering, blame and the court

Before a decoded response reaches the peeler, the `Sieve` runs a spark check. It holds secret Freivalds probes $r_p$ and, for each issued droplet, the probe images $q_m r_p$. A response $y$ passes if $y r_p = q_m (W r_p)$ for every probe, and a wrong response passes with probability about $p^(-"probes")$ against a device that does not know the probes. The `Sieve` never touches the ramp, the masks or the noise, so a failing response is discarded before any decoder state is read. (The README describes this check as "secret-free", meaning it is free of the *mask* secrets; the probes themselves are private. It also quotes about 3 µs per check on a $576 times 1536$ weight; no benchmark in the tree backs that figure.) For deployments that want no long-lived secret at all, `SprayEngine` offers a second mode: fresh per-query Freivalds probes derived by Fiat–Shamir *after* the devices commit, with a four-challenge cross-strip Lagrange check. `postcommit_freivalds_k_probe_exact_cheat_rate` proves that a wrong committed output survives $k$ post-commit probes with probability exactly $abs(FF)^(-k)$.

When decoding flags an entry that also fails `verify_against_strip` against the public strip, the client emits a `SlashCert` with fields `strips`, `max_errors`, `context`, `column`, `accused_task` and `responses`. It is the input to a single-column claim in the on-chain `PTJ1` court, and responses are `Ed448`-signed so a device cannot disown its answer. `slash_cert_sound` is the standard unique-decoding statement behind it: when $k + T + 2 e <= n$, the decoded codeword equals the true one, so a flagged position really disagrees.

#counterexample-box(
  "Where the guarantees stop",
  [Three mechanized or tested failures bound the design. If one observer receives *all* droplets of a call, $k + T$ evaluations determine $X$ and every mask, which is why the engine refuses any assignment where an observer would read more than `ramp_t` droplets of one ramp. If the Freivalds challenge is known before devices commit, a single device forges with any $delta$ satisfying $chevron.l gamma, delta chevron.r = 0$ for the known challenge $gamma$. And with more colluding liars than the decoding radius, the decoder can miscorrect and blame *honest* devices (test `over_radius_miscorrection_blames_honest_workers`), so the blame guarantee holds only within $e$.],
  src: "dragons-breath/lean/DragonsBreath/CauchyRampAndFloors.lean (broadcast and pre-commit refuters)",
)

=== What it runs, and what it costs

The condenser crate turns whole programs into sprayed contractions interleaved with barriers that rescale fixed-point accumulators (`RmsNorm`, `SiLU`, `GelU`, `Softmax`, `RoPE`, `Clip`, `SgdUpdate`), and a static bound check rejects any program whose accumulators could wrap modulo `M31`. The benchmark (`dragon_bench`, results in `dragons-breath/validation/results/dragons_breath_benchmarks.json`) simulates 48 devices with 25% stragglers and 10% Byzantine poisoners at `Everyday80`, `ramp_t = 2`:

#manual-table(
  (148pt, 1fr, 72pt),
  [*Program*], [*Result*], [*Return / clear*],
  [`SmolLM2-135M-Instruct`, 30 layers, int6 weights, int8 activations], [Token for token equal to the clear quantized run on two prompts; 21,000 sprayed projections (210 per token); 393,923 poisoned answers caught; 0 honest devices blamed], [$2.81 times$],
  [Private LoRA: forward, VJP and 6 SGD steps], [Every node equal to the clear run; loss 191.3 to 7.09], [$9.84 times$],
  [2D PDE stencil, 4 steps], [Every node equal to the clear run], [$8.25 times$],
  [Biometric batch search + dead-drop pickup], [8 of 8 identities matched; all pickups correct], [$2.13 times$],
)

The return-wire figure of $1.5 times$ is the modeled strip-mode profile at the 27B shape. Measured programs range from $2.1 times$ to $15.75 times$ (a small MLP), because small matrices amortize the code's redundancy poorly. Time is the real cost: on one thread with a simulated fleet, the sprayed `SmolLM2` run took about 170 s per prompt against about 0.35 s in the clear. The language model is also exactly as good as its quantization. Asked how many r's are in "strawberry", the quantized model answers "2", and the sprayed run reproduces that wrong answer exactly.

Generation is where batching pays. A one-row query costs $T + 1$ droplets, while a batch of $K$ positions costs $K + T + 2$, so `speculative_sprayed_generate` drafts up to $K - 1$ tokens with a local n-gram drafter, sprays them as one causal batch, and keeps the longest agreeing prefix. The output is exactly greedy decoding. With 32 real worker processes (3 silent, 2 corrupting), one prompt took 6 sprayed rounds instead of 49 and caught 39,060 bad answers with no honest worker blamed; most of that gain came from batching the prompt. The same crate carries a `sparse_moe` combinator, which pads every expert to the same row count so workers see identical shapes. It also carries a `dead_drop` epoch board from which results are picked up by two-server DPF-XOR PIR or single-server `StreamReinsPIRe-PIR`, and a TEE triad that verifies AMD SEV-SNP, Intel TDX and AWS Nitro attestations and requires three distinct vendors before releasing a seed.

== One key holder: a private adapter over a public model

=== Why not a council, and why not the whole model

Threshold protocols assume several independent operators who stay online through a session. For most users there is no such council: three untrusted machines run by strangers over a wide-area network are hard to find and slower still to coordinate. Fully homomorphic evaluation of a whole model on one server needs no council, but it is far too slow at current parameters. The cheaper observation is that, in a fine-tuned model, almost all the FLOPs belong to the public base weights and only a small low-rank adapter is private. The `hfhss` README puts the public share at 99.2% of FLOPs for rank-32 adapters on `PTQ1_0` bases. Encrypting only the adapter path shrinks the homomorphic work to $X A B$ with $A in ZZ^(K times r)$, $B in ZZ^(r times N)$ and $r = 32$.

=== The $C_(127)^((7))$ tensor ring

`c127_ctct_lora.rs` implements a Gentry–Lee style ciphertext-by-ciphertext matrix product in BGV over
$ R = ZZ[X, W] \/ (X^n + 1, O_W), quad O_W = C_(127)^((7)), $
where $O_W$ is the index-7 Gaussian-period subring of degree 18 inside the 127th cyclotomic field. With $n = 512$ the ring has dimension $N = 18 n = 9216$ (#link(<appC-cyclotomics>)[Appendix C] covers cyclotomic subrings). In the evaluation domain each element is 18 $W$-slots times a negacyclic NTT over $X$. A matrix operand is a vector of ciphertexts indexed by the contraction index, with the secret in the row variable for the left operand and in the column variable for the right. The tensor
$ (b_u + a_u s_X) ⊛ (b_v + a_v s_Z) = c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z, quad f ⊛ g = sum_k f_k (X) g_k (Z), $
is, per RNS prime and slot, one $(2 n times K) dot (K times 2 n)$ modular GEMM. The heavy lifting is therefore ordinary matrix multiplication, which is what accelerators are built for.

The LoRA layout splits $K$ into 18 slot blocks, one per $W$-slot. Stage 1 forms per-slot partials $X_l A_l$. Relinearization keeps only the first $r$ columns (`relinearize_extract`, bit-identical to relinearizing everything and then extracting), and a Galois trace over $W$, factored as $(1 + sigma^9)(1 + sigma^3 + sigma^6)(1 + sigma + sigma^2)$ for $sigma : zeta |-> zeta^3$, sums the slots and replicates $X A$ into every slot. Stage 2 multiplies by $"ct"(B)$ with a rank-$r$ contraction. A final switch moves the result to a 38-bit modulus $q_"out"$ (274,876,735,489), so the client downloads two components at 38 bits per coefficient.

#figure(
  diagram(
    spacing: (34pt, 22pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 96pt)[
      #set par(justify: false, leading: 0.42em)
      *Client*\
      #text(size: 7pt)[encrypts $X$ ($T <= 512$ rows), uploads 37 MB per prime; holds the only key]
    ],
    node((1, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 100pt)[
      #set par(justify: false, leading: 0.42em)
      *Stage 1 tensor*\
      #text(size: 7pt)[$"ct"(X) ⊛ "ct"(A)$ per slot; one modular GEMM per (prime, slot)]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 100pt)[
      #set par(justify: false, leading: 0.42em)
      *Relinearize, extract, trace*\
      #text(size: 7pt)[keep $r = 32$ columns; trace over $W$ replicates $X A$ in all 18 slots]
    ],
    node((2, 1), fill: rgb("#fdf8f2"), inset: 5pt, corner-radius: 4pt, width: 100pt)[
      #set par(justify: false, leading: 0.42em)
      *Stage 2 and switch*\
      #text(size: 7pt)[$⊛ "ct"(B)$, relinearize, divide by $P q_1$, switch to 38-bit $q_"out"$]
    ],
    node((1, 1), fill: rgb("#eef4fa"), inset: 5pt, corner-radius: 4pt, width: 100pt)[
      #set par(justify: false, leading: 0.42em)
      *Client decrypts*\
      #text(size: 7pt)[two CRT primes give exact $X A B$ while $abs(X A B) < 2^(40.98)$; 44.8 MB down per prime]
    ],
    node((0, 1), fill: rgb("#f3f7ee"), inset: 5pt, corner-radius: 4pt, width: 96pt)[
      #set par(justify: false, leading: 0.42em)
      *Base projection*\
      #text(size: 7pt)[$X W_"pub"$ in the clear; in the measured binary, at the client]
    ],
    edge((0, 0), (1, 0), "->", label: text(size: 6.8pt)[ct(X)]),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (2, 1), "->"),
    edge((2, 1), (1, 1), "->", label: text(size: 6.8pt)[2 × 38 bit], label-side: left),
    edge((0, 1), (1, 1), "->", label: text(size: 6.8pt)[add]),
  ),
  kind: image,
  supplement: [Figure],
  caption: [Private rank-32 LoRA under $C_(127)^((7))$ `ct × ct`. The server sees only ciphertexts of the input and of the adapter. Only the low-rank path is encrypted; the public base projection is computed separately.],
) <fig-c127-lora>

#example-box("Why two plaintext primes")[
  An INT8 product at $K = 5120$ and $r = 32$ can reach $2^(38.3)$ in magnitude, so the plaintext modulus must exceed about $2^(39.3)$. A single $t approx 2^(41)$ would push stage-2 noise near $2^(157)$, which needs $Q P approx 2^(216)$; at $N = 9216$ that modulus gives only 112.7 bits of security. Instead, two primes $t_0$ = 2,096,009 and $t_1$ = 2,091,437 are used, both congruent to 1 modulo 127 so that all 18 slots split. Each run keeps noise well inside $Q P = 2^(162)$, and CRT recombination is exact while $abs(X A B) < t_0 t_1 \/ 2 = 2^(40.98)$. The cost is running the pipeline twice.
]

The parameters are $n = 512$, $log_2 Q = 108$, $log_2 Q P = 162$, a uniform ternary secret and $"CBD"(1)$ noise, with a core-SVP estimate of 167.6 bits classical and 152.1 quantum. `C127OutputSwitch.lean` checks the output switch: the algebra over any commutative ring (`switch_decrypts`, `delta_divisible`), and the whole worst-case noise chain in exact naturals at $q_"out"$ (`c127_out_fits_q_out`). A control shows that the largest such prime below the threshold, 256,951,699,457, does not fit.

=== What it costs and what it promises

On a 32-vCPU server at the shape $T = 512$, $K = N_"out" = 5120$, $r = 32$, all 2,621,440 outputs decrypt exactly. Server time is 3,045 and 3,082 ms per plaintext prime in the latest run. Over both primes the encrypted adapter took 7.1 s in the run analysed by the project note, against 185 ms for the *clear base projection* and 18 ms for the clear LoRA: about 38 times the base projection. The note's own verdict is that, as benchmarked, the scheme "is still not cheaper than running the base projection in the clear." Key-switching keys are 398 MB (or 218 MB in the Galois baby-step giant-step mode).

On a real model, an adapter on `layers.12.mlp.down_proj` of `Qwen3.5-0.8B` reproduced the reference greedy tokens 9 of 9 on each of two prompts, with zero exact-value mismatches, at about 2.4 s of server time per call on a 12-thread laptop. Two caveats belong next to that result. In the measured binary the base model runs at the *client*. The project's protocol note calls that variant pointless as a product, because a client that can run the base model can run the adapter too, and the server-side base projection under `ct × pt` encryption lives in separate code paths. And the threat model is one key holder with confidentiality only. The server can return anything at all, and the client must not let a decryption failure become a reaction oracle (#link(<ch-dreggference>)[Chapter 13] explains why).

#rationale("Where councils and enclaves fit")[
  Two neighbouring constructions are easy to misfile under "single server". `TM-HSS`, the traced-axis matrix homomorphic secret sharing over the same $C_(127)^((7))$ ring, is a *three-custodian* scheme. Its contraction is plain integer matrix multiplication with no NTTs, and it works only when the secret sits on the second, traced axis (`traced_axis_hss_commutes`, with an explicit counterexample on the first axis in `TracedMatrixHss.lean`); its three-process timings are reported in notes without archived result files. Hardware enclaves enter through `tee-verify-core`, an offline verifier for SEV-SNP, TDX and Nitro attestations with no inference runtime of its own. Its consumer in `Dragon's Breath` requires quotes from three distinct vendors before releasing a seed, so that compromising any two vendors is not enough.
]

== Fully dark inference with three custodians

When the weights themselves are proprietary, no party may see weights, prompt or activations. `HFHSS` runs such inference across three custodian processes holding additive authenticated shares, with at most one custodian actively malicious and security with abort. Linear layers are cheap on shares. Fixed-point arithmetic is what makes this hard: every product doubles the scale, so values must be *truncated* (divided by $2^s$ and rounded) while still secret.

=== Truncation in one field, and why it costs ten kilobytes

The textbook trick masks the secret $x$ with a random $r$, opens $hat(x) = x + r$, divides the public value, and subtracts $r / 2^s$ from the shares. For the opened $hat(x)$ to reveal nothing, $r$ must be much wider than $x$: about 70 bits wider for a $2^(-70)$ statistical distance. With 48-bit activations that means a 119-bit mask, which does not fit in the 61-bit field $p_(61) = 2^(61) - 2^(54) + 1$ without wrapping, and a wrapped sum no longer divides correctly. The deployed fallback therefore had a dealer hand out the mask bit by bit (`trunc_x`) and added a range check (`trunc_v`). That costs 9,976.4 bytes per element in six rounds, and in `trunc_x` a corrupt dealer can choose the rounding error through its mask.

=== Two planes, pair-seeded masks

`trunc_rns` (`dark-nonlin/src/rns_trunc.rs`) keeps every value in *two* planes, modulo $p_(61)$ and modulo $m_(61) = 2^(61) - 1$, each with its own MAC key. Together they represent integers modulo $M = p_(61) m_(61) approx 2^(121.99)$, which is wide enough for 119-bit masks. Each *pair* of custodians shares a seed. For every element and call, pair $\{a, b\}$ expands a word $w in [0, 2^(119))$ and sets
$ r_(a b) = w - 2^(s-1), quad q_(a b) = floor(w \/ 2^s), quad r_(a b) = 2^s q_(a b) + rho_(a b), quad rho_(a b) in [-2^(s-1), 2^(s-1)). $
Both members compute the same values with no message, and no mask comes from a single dealer. Each custodian misses exactly one of the three pair masks, so it always faces at least one mask it does not know.

#pseudocode("Two-plane truncation trunc_rns (per element, both planes)")[
  \/\/ shares [x] in Z\_p61 and Z\_m61, |x| < 2^vb, vb <= 58\
  for each pair (a,b) in {01, 12, 20}: derive w\_ab, r\_ab, q\_ab from seed\_ab   \/\/ no messages\
  [xhat] = [x] + [r\_01] + [r\_12] + [r\_20]                                   \/\/ local\
  dealer d hands its padded shares to the two evaluators\
  evaluators open xhat in both planes (one round), MAC-check each plane\
  xhat\_int = centered CRT lift in (-M/2, M/2\]         \/\/ exact: 2^vb + 3 \* 2^119 <= M/2\
  [y] = floor((xhat\_int + 2^(s-1)) / 2^s) - [q\_01] - [q\_12] - [q\_20]          \/\/ both planes
]

#example-box("Truncating by 16 with toy masks")[
  Take $s = 4$ (so $2^(s-1) = 8$) and $x = 1000$, with toy pair words $w = (123456, 98765, 55555)$ in place of 119-bit ones. Then $r = (123448, 98757, 55547)$, $q = (7716, 6172, 3472)$ and $rho = (-8, 5, -5)$. The opened value is $hat(x) = 1000 + 123448 + 98757 + 55547 = 278752$. The public quotient is $floor((278752 + 8) \/ 16) = 17422$, and the output is $17422 - (7716 + 6172 + 3472) = 62$. The true value is $1000 \/ 16 = 62.5$, and $16 dot 62 - 1000 = -8$ lies within the proved error band $(-32, 32)$.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // three custodians
    let cx = (1.3, 4.6, 7.9)
    let names = ("Custodian 0", "Custodian 1", "Custodian 2")
    let knows = ([$w_(01)$, $w_(20)$], [$w_(01)$, $w_(12)$], [$w_(12)$, $w_(20)$])
    for (i, x) in cx.enumerate() {
      rect((x - 1.2, 3.3), (x + 1.2, 4.3), radius: 0.1, fill: rgb("#eef4fa"), stroke: 0.7pt + rgb("#1f4e78"))
      content((x, 4.0), text(size: 7.6pt, weight: "bold")[#names.at(i)])
      content((x, 3.6), text(size: 6.8pt, fill: luma(60))[knows #knows.at(i)])
    }
    // two plane bars
    rect((0.1, 1.85), (9.1, 2.55), radius: 0.08, fill: rgb("#d6e4f2"), stroke: 0.6pt + luma(80))
    content((4.6, 2.2), text(size: 7.4pt)[plane 1: $x mod p_(61)$, MAC key $Delta$])
    rect((0.1, 1.0), (9.1, 1.7), radius: 0.08, fill: rgb("#f8e6cf"), stroke: 0.6pt + luma(80))
    content((4.6, 1.35), text(size: 7.4pt)[plane 2: $x mod m_(61)$, MAC key $Delta'$])
    for x in cx {
      line((x, 3.3), (x, 2.58), stroke: 0.6pt + luma(110), mark: (end: ">", fill: luma(110), scale: 0.6))
    }
    content((4.6, 0.55), text(size: 7pt, fill: luma(60))[open $hat(x)$ in both planes; CRT lift to the unique integer in $(-M/2, M/2]$, $M approx 2^(121.99)$])
    // right panel: DORAM barrier
    let px = 9.45
    rect((px, 0.55), (15.75, 4.65), radius: 0.12, fill: rgb("#fcf6f6"), stroke: 0.6pt + rgb("#8a2424"))
    content((px + 3.15, 4.35), text(size: 7.8pt, weight: "bold")[MaliciousTreeRam stage-1 barrier])
    content((px + 3.15, 2.5), box(width: 6.0cm, {
      set par(justify: false, leading: 0.45em)
      set text(size: 6.9pt)
      [*1.* Dealer deals DPF equality keys and eviction DCF keys as $(2, 3)$ replicated shares over $FF_(M_(61))$.\
       *2.* VeriFSS three-moment checks plus degree-2 multiplication checks, batched in $"Ext"_3 M_(61)$, run *before* any opening.\
       *3.* The abort decision is the same for every database and index; a nonzero error passes for at most one MAC key out of $M_(61)^2$.\
       *4.* A conviction needs both evaluators' votes and the culprit's own WOTS+-signed edge commitment; otherwise the abort is unattributed.]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [Left: two-plane truncation. Each custodian holds two of the three pair seeds, so every opened $hat(x)$ carries at least one mask it cannot remove. Right: the pre-open barrier of the actively secure distributed ORAM, which checks dealt keys before anything secret-dependent is revealed.],
) <fig-two-plane>

#invariant-box(
  "Wrap-free, sound and private truncation",
  [With $K = 119$ and $abs(x) < 2^(v b)$, the opened $hat(x)$ satisfies $-M < 2 hat(x) < M$ for every $v b <= 58$ (`wrap_free_deployed`); at $K = 120$ this fails (`wrap_free_fails_at_120`). Equal residues in both planes inside $(-M/2, M/2)$ force integer equality (`opening_determines`). The output satisfies $-2 dot 2^s < 2^s y - x < 2 dot 2^s$ (`trunc_sound`). One custodian's view of $hat(x)$ for inputs $x$, $x'$ has statistical distance below $2^(-70)$ at $v b <= 48$ (`opening_stat_dist_deployed`), and the bound is attained (`opening_stat_dist_attained`).],
  src: "hfhss/lean/Hfhss/RnsTruncation.lean",
)

Truncation now costs 80.1 bytes per element in two rounds, against the ideal of ten 8-byte words (80 B). A product followed by truncation costs 320.2 bytes against 10,096.5, a $31.5 times$ cut. Nonlinear functions use the same pair-seeded opening. In the batched `spline_v2` gate, a DPF key is dealt for $alpha = -r' mod K$ with carry bits bound in both planes, and all checks collapse into one coin-combined zero test per call. That cuts a 256-entry quadratic spline from 5,408 to 2,560 bytes. The softmax subtracts a *public* constant in place of the row maximum, so its exponential table must cover every score. `MaxFreeSoftmax.lean` proves the scores stay in the table from Cauchy–Schwarz and RoPE norm bounds, assuming the RMSNorm output bound, which is itself not yet proved.

On `Ternary-Bonsai-2.5-27B` layer 0 (Mode A, 48 tokens, eight reserved cores), moving from bit-dealt truncation to two planes with batched splines cut traffic $16.77 times$, from 96,313 MB to 5,742 MB. Rounds fell from 1,349 to 464 and wall-clock time from 497 s to 68 s ($7.27 times$), with output cosine 0.9999992 against an `f64` reference. That is one layer of 64. A plaintext CPU prefill of the same 48 tokens through the whole model takes 8.24 s.

=== Larger committees and secret addresses

`share-fountain` is a separate engine for $(t, N)$ committees. It uses packed Shamir sharing over $FF_(M_(61))$ with $l = 128$ secrets per share. Every opening runs a SCRAPE consistency test with Berlekamp–Welch fallback and blame, so bounded faults are corrected and need not cause aborts. Barriers implement one-hop SwiGLU and RMSNorm. A conveyor runs multi-token-prediction drafting at $T = 8$ while hiding how many drafts were accepted, and rolls Gated DeltaNet state back on rejection (#link(<appC-threshold-lwe>)[Appendix C] reviews threshold sharing).

Some programs must read memory at a secret address: an embedding row selected by a secret token, or a private key-value table. `MaliciousTreeRam` (`dark-ram/src/malicious_tree.rs`) is a three-custodian Circuit-ORAM over $FF_(M_(61))$ with $(2, 3)$ replicated state authenticated under MAC keys in $"Ext"_2 M_(61)$. Direct-to-replicated DPF and DCF evaluation removes a reshare and cuts each tree traversal from four rounds to three. Identifiers are split into limbs of at most 16 bits, and buckets are zero-initialized lazily. The interesting part is *when* a corrupted key is caught. If an evaluator learns that a key was bad only by watching an opening fail, the failure can depend on the secret index, which is a selective-failure leak. The stage-1 barrier checks every dealt key with `VeriFSS` before any opening. `stage1_preopen_selective_failure_immunity_and_forgery_bound` proves that the abort decision is identical for every database and index and that a nonzero error passes for at most one MAC key out of $M_(61)^2$. Blame is non-hearsay: a `Stage1ConvictionEvidence` must carry the culprit's own WOTS+ signature (`w = 16`, 67 chains) on its edge commitments, and both evaluators must vote to convict. Anything less is recorded as `UnattributedAbort`. The ORAM path does not yet have a two-plane truncation; it refuses to run without the older bit-dealt mode.

== Proving statements about secret-shared witnesses

A committee that computed on shares often has to prove something about the result: that every activation lies in range, or that a committed table satisfies a public linear constraint. The naive answer is to reconstruct the witness at one prover, which hands that prover everything the sharing protected. Running a hash-based prover generically inside MPC avoids reconstruction but pays for every hash as a circuit.

=== coAkita71: linear commitments add up

`coAkita71` (`dsig-lattice-pcs/src/co_akita71.rs`) works with the lattice PCS over $"Ring"_(71) = ZZ_(p_(61))[X] \/ Phi_(71)(X)$. Because $p_(61)$ has order 70 modulo 71, $Phi_(71)$ is irreducible and the ring is the field $FF_(p_(61)^(70))$ (#link(<appC-mlwe-msis>)[Appendix C] covers Ajtai commitments). An Ajtai commitment is linear, so $N$ principals ($2 <= N <= 256$, any threshold $1 <= t < N$, including dishonest majority) can each commit their share and add the commitments: $t_x = sum_i t_(x, i)$, with no hashing inside MPC. The output is one receipt under 64 KiB at `Standard128` that an ordinary single verifier checks; the tests assert that bound for live receipts up to 256 activations.

The guardrails are where the design lives. The 40-bit smudged integer shares fit four base-$2^(11)$ limbs, so their sum over $ZZ$ never wraps modulo $p_(61)$ for $N <= 256$. Each principal commits to its commitment share before any are summed, because the gadget inverse $G^(-1)$ is nonlinear and a rushing principal could otherwise choose its share after seeing the others'. A pre-opening gate checks a batched random linear relation over $"Ext"_5$ with pairwise IT-MACs, so a corrupt seat is identified before anything opens.

=== The shifted-box leak

Lattice proofs reveal $z = y + c x$, where $y$ is a mask uniform on $[-M, M)$ and the shift $delta = c x$ depends on the witness, with $abs(delta) <= B$. The naive acceptance rule keeps any $z$ inside $[-M, M)$ and retries otherwise. That rule leaks.

#example-box("Two leaks and one fix at M = 4, B = 1")[
  The mask $y$ is uniform on the eight integers $[-4, 4)$. With $delta = 0$, $z = y$ always lands in $[-4, 4)$: 8 of 8 coins accept, and $z = -4$ appears with mass $1 \/ 8$. With $delta = 1$, $z = y + 1$ ranges over $[-3, 5)$: only 7 of 8 coins accept, and $z = -4$ never appears. An observer therefore learns about $delta$ both from how often the prover retries and from which boundary values show up.

  The tightened rule accepts only $z in [-(M - B), M - B) = [-3, 3)$. With $delta = 0$, the accepting $y$ are $[-3, 3)$: 6 of 8. With $delta = 1$, they are $[-4, 2)$: again 6 of 8. In both cases the accepted $z$ is uniform on the same six values. `shifted_box_trial_prhl_zero_loss` proves that the whole experiment, accept-or-retry included, has exactly zero pRHL loss for any $abs(delta_1), abs(delta_2) <= B$, and `shifted_box_conditioned_prhl_zero_loss` proves that accepted values are exactly uniform on the tightened box.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let u = 0.7
    let x0 = 1.5
    let draw-row(yb, title, accepted, box-lo, box-hi, col) = {
      content((0.75, yb + 0.3), text(size: 7.2pt, weight: "bold")[#title])
      for v in range(-4, 5) {
        let xx = x0 + (v + 4) * u
        let has = accepted.contains(v)
        rect((xx + 0.05, yb), (xx + u - 0.05, yb + (if has { 0.6 } else { 0.06 })), fill: if has { col } else { luma(220) }, stroke: 0.4pt + luma(120))
        content((xx + u / 2, yb - 0.22), text(size: 6.4pt)[#v])
      }
      rect((x0 + (box-lo + 4) * u, yb - 0.04), (x0 + (box-hi + 4) * u, yb + 0.78), stroke: (paint: rgb("#8a2424"), thickness: 0.9pt, dash: "dashed"))
    }
    draw-row(3.0, [$delta = 0$], (-4, -3, -2, -1, 0, 1, 2, 3), -4, 4, rgb("#d6e4f2"))
    draw-row(1.55, [$delta = 1$], (-3, -2, -1, 0, 1, 2, 3), -4, 4, rgb("#f8e6cf"))
    content((x0 + 4.5 * u, 4.1), text(size: 7.4pt, weight: "bold")[Untightened window $[-4, 4)$: 8 vs 7 accept; $z = -4$ only when $delta = 0$])
    // right side: tightened
    let x1 = 10.1
    let draw-row2(yb, title, col) = {
      content((x1 - 0.55, yb + 0.3), text(size: 7.2pt, weight: "bold")[#title])
      for v in range(-4, 5) {
        let xx = x1 + (v + 4) * u * 0.7
        let has = v >= -3 and v < 3
        rect((xx + 0.04, yb), (xx + u * 0.7 - 0.04, yb + (if has { 0.6 } else { 0.06 })), fill: if has { col } else { luma(220) }, stroke: 0.4pt + luma(120))
        content((xx + u * 0.35, yb - 0.22), text(size: 6.2pt)[#v])
      }
      rect((x1 + 1 * u * 0.7, yb - 0.04), (x1 + 7 * u * 0.7, yb + 0.78), stroke: (paint: rgb("#2f6b3c"), thickness: 0.9pt, dash: "dashed"))
    }
    draw-row2(3.0, [$delta = 0$], rgb("#d6e4f2"))
    draw-row2(1.55, [$delta = 1$], rgb("#f8e6cf"))
    content((x1 + 2.4, 4.1), text(size: 7.4pt, weight: "bold")[Tightened $[-3, 3)$: 6 vs 6, same law])
    content((7.6, 0.75), text(size: 6.9pt, fill: luma(60))[bars: accepted output values $z$ with unit mass each; dashed: acceptance window])
  }),
  kind: image,
  supplement: [Figure],
  caption: [The shifted-box leak at $M = 4$, $B = 1$. With the window equal to the mask range, the acceptance count and the boundary value both depend on the witness-dependent shift; shrinking the window by $B$ makes the accepted distribution identical for every admissible shift.],
) <fig-shifted-box>

In a committee the leak has more routes. Summing per-seat boxes produces an Irwin–Hall distribution that is not flat, and retrying after a clear opening leaks share signs. `coAkita71` therefore evaluates the tightened box check on shares and reveals only a one-bit accept before any coordinate of $z$ opens. The acceptance probability is $(2 A \/ 2 M_"box")^D$, independent of the witness.

=== Range proofs by signed subset sums

To show $abs(w) <= "max_abs"$ for a shared $w$, `coAkita71` commits to 32 Boolean bits $b_i$ and public weights $W_i$ with $sum_i W_i = 2 dot "max_abs"$, then checks booleanity and $w = sum_i b_i W_i - "max_abs"$ (`signed_subset_range_gate_sound`, for $"max_abs" <= 2^(30)$). The weights are $1, 2, 4, ...$ up to the largest power that fits, then a remainder, then zeros, so every subset sum from 0 to the span is reachable and nothing beyond it is. For $"max_abs" = 5$ the span is 10 and the weights are $(1, 2, 4, 3, 0, ...)$. Their subset sums are exactly ${0, ..., 10}$, so $w$ ranges over $[-5, 5]$.

=== coZoda: the same idea over a binary field

`coZoda` (`dsig-binfield/src/cosnark_zoda.rs`) applies the pattern to the tensor ZODA commitment of Chapter 13. Seats hold XOR shares in $"GF"(2^(64))$. Reed–Solomon encoding and Merkle leaf preparation are linear over that field, and addition in characteristic 2 has no carries, so encoding commutes with sharing. The committee produces an ordinary `Qrom128` `TensorZodaPlan` or prefix `BinPcs` proof that a public verifier checks without knowing a committee existed. A `CoZodaStatement` fixes the plan, the evaluation point, the expected value and any linear constraints, and in hiding mode refuses constraints outside the data region. Before any commitment, a pre-opening gate checks a random combination of the witness relation and aborts with `InvalidWitnessRelation`, with pairwise 320-bit IT-MACs giving identifiable abort. Soundness does not depend on the committee behaving: the test `co_zoda_0ofn_colluding_committee_bypassing_precheck_rejected_by_verifier` has all seats skip the pre-check, and the public verifier still rejects. Zero knowledge holds against up to $N - 1$ colluding seats.

#spec-card(
  "Dragon's Breath row-and-column protocol",
  tag: "DRGBRTH1 / Sprayer / ColumnFountain / Grid2D",
  purpose: [Compute $Y = X W$ over `M31` with private $X$ and public $W$ on an unreliable crowd, exactly, with blame for wrong answers.],
  inputs: [Row blocks $X_j$, ramp size $T$ (`ramp_t`), preset `Everyday80` or `Standard128`, strip count $B$, error budget $e$, device clusters with `Ed448` keys.],
  outputs: [Exact $Y$; `SlashCert` per convicted column; `DRGDRPL1` droplet evidence; return wire 2.1–15.75 times the clear result in measured programs.],
  law: [Any $T$ droplets are jointly uniform; $n >= B + 2 e$ answers decode exactly; a flagged entry also fails the public-strip check; an observer never sees more than `ramp_t` droplets of one ramp.],
  refusals: [Programs whose fixed-point accumulators could wrap; assignments that exceed `ramp_t` per observer; responses failing the spark check; accusations beyond the decoding radius are not guaranteed sound.],
  proof: [dragons-breath/lean/DragonsBreath/{DropletSwarm, CauchyRampAndFloors, PositiveCryptanalysis, TwistedPauli}.lean (ramp privacy, unique decoding, post-commit Freivalds cheat rate, nested masking)],
)

#spec-card(
  "Private LoRA under C127 ct × ct",
  tag: "c127_ctct_lora / RelinMode::{HybridR2, GaloisBsgs}",
  purpose: [Evaluate $X A B$ for a private rank-$r$ adapter and private input on one untrusted server.],
  inputs: [$"ct"(X)$ with $T <= 512$ rows; $"ct"(A)$, $"ct"(B)$; key-switching keys (398 MB or 218 MB); two plaintext primes.],
  outputs: [Two ciphertext components modulo the 38-bit $q_"out"$ per prime; exact $X A B$ after CRT while $abs(X A B) < 2^(40.98)$.],
  law: [`check_noise` asserts stage-2 noise below $Q / 2$ and output noise below $q_0 / 2$ on every call; the output switch fits $q_"out"$ in the worst case.],
  refusals: [Malformed output wire (wrong length, coefficient at least $q_"out"$, nonzero padding). No integrity: a wrong server result is not detected.],
  proof: [hfhss/lean/Hfhss/C127OutputSwitch.lean (switch algebra, worst-case chain, smaller-prime control)],
)

#spec-card(
  "Two-plane truncation and actively secure DORAM",
  tag: "Party::trunc_rns / MaliciousTreeRam",
  purpose: [Truncate authenticated three-party shares without wrap and with masks no single dealer controls; read memory at secret addresses with pre-open key verification.],
  inputs: [Shares in $ZZ_(p_(61))$ and $ZZ_(m_(61))$ with per-plane MACs; pair seeds; shift $s$; value bound $v b <= 58$. For the ORAM: $(2, 3)$ replicated state, dealt DPF and DCF keys.],
  outputs: [Truncated shares in both planes at 80.1 B per element; ORAM reads and evictions in three rounds per tree; `IdentifiableAbort` with `Stage1ConvictionEvidence`.],
  law: [Wrap-free at $K = 119$; error below two output units; per-opening statistical distance below $2^(-70)$ at $v b <= 48$; abort decision independent of database and index.],
  refusals: [MAC failure in either plane; a dealer whose two hand-overs differ; any dealt key failing `VeriFSS`; ORAM strategies without a two-plane gate refuse unless bit-dealt truncation is selected.],
  proof: [hfhss/lean/Hfhss/{RnsTruncation, RnsSpline, MaxFreeSoftmax, MaliciousTreeDoram}.lean],
)

#spec-card(
  "Committee proofs over shared witnesses",
  tag: "co_akita71 / cosnark_zoda",
  purpose: [Produce one ordinary succinct proof from a witness that no single party holds.],
  inputs: [$N$ seats with integer shares (`coAkita71`, $2 <= N <= 256$) or XOR shares in $"GF"(2^(64))$ (`coZoda`); public statement; anti-rushing commitments.],
  outputs: [`coAkita71` receipt under 64 KiB at `Standard128`; a standard `Qrom128` ZODA or `BinPcs` proof for `coZoda`.],
  law: [Commitments add homomorphically; the tightened box has zero pRHL loss; signed subset-sum range gate is sound for $"max_abs" <= 2^(30)$; soundness holds even if all seats collude.],
  refusals: [Pre-opening gate failure (`InvalidWitnessRelation`), MAC failure with identified seat, constraints outside the data region in hiding mode.],
  proof: [dsig-v2/lean/Dsig/Crypto/CoAkita71.lean (shifted-box zero loss, no-wrap of bounded shares, range gate, pre-open check at $1 \/ p_(61)^5$)],
)
