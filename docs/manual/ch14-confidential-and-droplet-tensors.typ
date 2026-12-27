#import "_style.typ": *
#import "_diagrams.typ": *

= Confidential inference and distributed tensor computing <ch-confidential-tensors>

The five prompt tokens `760 6511 314 9338 369` spell “The capital of France is”. In the funded encrypted example the buyer computes the prompt locally and chooses token `11751`. The buyer also runs a local control. For the outsourced continuation it feeds that token back into the model, delegates 96 matrix products and uses a local vocabulary head to select `13`. The two tokens decode to “ Paris.” The worker helped compute the period.

The committees of several custodians in this chapter are research code. The evidence here comes from local tests. Where a name says `deployed` it refers to parameters in the code. These tests establish no network deployment.

The test prompt is public so that readers can reproduce the run. In the protocol the operator gets encrypted rows, public weights and parameters, message sizes, timing and signed authorizations bound to a channel. The buyer retains the prompt, embeddings, nonlinear operations, key/value and recurrent state, head and greedy selection. A shared machine in this demonstration provides no isolation from a compromised driver or another process with access to buyer memory.

#manual-table(
  (100pt, 100pt, 1fr),
  [*Computation*], [*Private material*], [*Assumptions and scope*],
  [One packed worker], [Activation rows], [Trusted buyer and private probes. The worker answers a field computation under ring-LWE assumptions.],
  [Crowd of devices], [Input rows], [At most $T$ distinct droplets seen per ramp for unconditional privacy. More observations require a computational assumption.],
  [Encrypted adapter], [LoRA and its inputs], [A single key holder. Ciphertext evaluation alone supplies no integrity guarantee.],
  [Three custodians], [Weights and activations], [Authenticated sharing with at most one malicious custodian. The protocol may abort.],
  [Proving committee], [Proof witness], [A public verifier checks the proof. Hiding relies on at least one honest participant under the protocol assumptions.],
)

== One private continuation on public weights

The `private_purchase` SDK example funds a local depth-12 Pool5 lease. The `private_step` buyer and C++ DPW1 operator use the GGUF of @ch-dreggference. The buyer checks the file pin and takes the weights directly for this run. R1 means one packed row. This matters during decode because each new row depends on the last answer. `ChunkBuf` width 8 describes the local state configuration. It is a separate parameter.

=== From a rotated row to a bounded integer product

Retain the ten-bit activation rule of @ch-dreggference, writing $x$ for its integer row and $alpha$ for the scale. For this chapter use a $K times N$ matrix $W$ with one *column* per output, so the client wants $x W$. In column $j$ the group scales $d_(g j)$ and trits $t_(i j)$ give

$ D_j = max_g d_(g j), quad beta_j = D_j/127, quad
W_(i j) = t_(i j) "round"(127 d_(floor(i/128),j) / D_j). $

A zero column gets zero multipliers and scale. `ColMaxNorm7` evaluates the scale ratio in binary64 with halfway rounding away from zero, stores the column step in binary32 and keeps weights in $[-127,127]$. After decryption the buyer combines the integer output with $alpha$ and $beta_j$ using binary64 products and rounds to binary32. Exact agreement with this local quantized model is a meaningful target. The half-scale example in @ch-dreggference shows why the two contracts can disagree.

=== What runs on the worker

`StreamReinsPIRe` uses $q=2^58 - 9 dot 2^28 + 1$ and the ring $FF_q[X] / (X^n+1)$, with $n=2048$ for `Everyday80`. Write $tau_g f = f(X^g)$ for odd $g$. The buyer samples a secret polynomial $s$ and errors $e_l,E_b$. Public polynomials $a_l^"ks"$ and $a_b$ come from a shared seed with distinct domains. Query masks also depend on the projection identifier. The client uploads eight key-switch polynomials once and masks each input block $b$ with the following equations, where $[f]_c$ is coefficient $c$.

$ K_l = -a_l^"ks" s + e_l + 256^l tau_5(s), quad 0 <= l < 8, $
$ B_(b n + c) = [-a_b s + E_b]_c + Delta x_(b n + c) mod q. $

The flattened key $kappa$ costs $8 dot 2048 dot 58/8 = 118784$ bytes. One key spans the 96 distinct projection identifiers. Reusing a row and projection identifier would reuse the pad and expose differences, so the session rejects repeats.

The operator can scan the encrypted row as $Y=B W$. The scan still contains an unwanted secret product. For output $j$ define
$ F_j = sum_b a_b sum_(c=0)^(n-1) W_(b n+c,j) X^(-c). $
Since $[f X^(-c)]_0 = [f]_c$, adding $[s F_j]_0$ to $Y_j$ leaves $Delta (x W)_j + (E W)_j$ modulo $q$. How can the operator help with that correction while the buyer keeps $s$?

The sum over odd $g$ of $tau_g(f)$ is $n[f]_0$. Every nonconstant monomial cancels. The odd residues modulo $2n$ split into the two sequences $±5^k$ for $0 <= k < n/2$. The operator can therefore pack the constant terms for a whole block using two Horner recurrences. Each step decomposes the next public mask after $tau_5$ into balanced base-256 digits and multiplies them by the switching key. The minus branch uses the transformed key $tau_(-1)(K_l)$. Since the digits depend only on public parameters and weights, the correction is a linear map $H$ of the uploaded key. The returned column is

$ b^* = (B W)^top + H kappa. $

The implementation calls this map `H'`. The operator can start the correction before receiving $B$. The buyer can precompute the corresponding two public masks $A_(+), A_(-)$ and the adjoint of the map on its own test vectors. The two computations use the same public digits.

=== Checking the ciphertext before decryption

For each of two private uniform probe columns $rho$, the buyer stores $v=W rho$ and $c=H^top rho$. It checks the signed receipt and pending query context, canonical residues, geometry and mask digests. The essential arithmetic check is

$ rho^top b^* = B v + c^top kappa. $

Fix a wrong response independently of the probe. For any nonzero discrepancy coordinate, holding the other probe entries fixed leaves exactly one passing field value. Two independent probes give $q^(-2) approx 2^(-116)$ for this experiment. Reusing the same probes across successful checks does not multiply that exponent. The profile name and the per-attempt probability describe different properties.

#example-box([Forging against a known probe over $FF_(17)$])[
  Let the true answer row be $y = (5, 2, 9)$ and the client's probe $rho = (1, 3, 4)$, so the client expects $y dot rho = 5 + 6 + 36 = 47 equiv 13 mod 17$. A worker who has seen $rho$ wants to shift coordinate 0 by $+1$. It solves $Delta dot rho = 0$ with $Delta = (1, delta_1, 0)$. Then $1 + 3 delta_1 equiv 0$, so $delta_1 = -6 equiv 11$. It returns $y' = (6, 13, 9)$, and $y' dot rho = 6 + 39 + 36 = 81 equiv 13 mod 17$. The check passes.

  Against a *secret* $rho$ the same forgery passes only if $rho_0 + 11 rho_1 equiv 0$, and for any value of $rho_0$ exactly one of the 17 values of $rho_1$ satisfies that. `direct_sound` in `StreamReinsPire.lean` states the general fact. If a response differs from the honest one at coordinate $i$ and the difference is cancellable, two probes that agree off coordinate $i$ and both pass must agree at $i$ as well, so at most one value passes. Existence here follows from division in the field.
]

In `StreamReinsPire.lean`, `direct_complete` and `direct_sound` justify the equation and the single-coordinate argument. `reject_reads_zero` describes a gate that never consults the decryption secret on rejection. An implementation that decrypts first and then decides whether to pay or retry based on the plaintext can expose a secret-dependent reaction. The probe is itself secret verification material. It remains separate from the decryption key. A failed relation retires the offending sketch.

The scan root in a signed receipt can support later dispute evidence. The inner-product equation checks $b^*$ and does not authenticate every leaf of that separate root. A signature attributes the answer, including a wrong answer. In the signed fault experiment the operator changed a bit at answer 54. The buyer accepted 53 answers, recorded zero decryption-key reads for the rejected answer and issued only the first two group payments. Encryption had already used the key.

=== Recovering the integer

For local output slot $i$ in a block the accepted phase and decoded value are

$ p_j = "center"_q (b^*_j + [A_(+) s + A_(-) tau_(-1)(s)]_i), quad
y_j = floor((p_j+Delta/2)/Delta). $

The phase equals $Delta(x W)_j + nu_j$ modulo $q$, with scan and key-switch noise in $nu_j$. If $abs(nu_j)<Delta/2$ and $Delta abs((x W)_j)+abs(nu_j)<q/2$, centering and rounding recover the exact integer. The first condition rules out a rounding error and the second rules out modular wrap. The layer must have a usable plaintext window. Where a row needs several balanced limbs, the buyer has to recombine their products before scaling.

#rationale("Two assumptions behind a successful check")[
  `decode_exact` gives a conditional decoding result. To assign a failure probability to all 96 products one must account for repeated use of the same key errors throughout both chains. A candidate bound in `docs/notes/stream-equations.md` collects those coefficients into centered rows of $H$ before estimating the tail. Counting each use as an independent error would need a separate justification.

  Hiding also requires a privacy argument for the actual key-dependent upload and observable scheduling. `StreamReinsPireGame.lean` separates two key roles. Its two-hop game alone cannot establish that argument for this same-secret upload. The reaction-oracle reduction in `StreamReinsPire.lean` assumes passive security and accounts separately for forgery and noise overflow.
]

== The buyer's GPU and the worker's GPU

The expensive setup is $H^top rho$. A dense $H$ for one projection would have $N$ rows of $8n$ field elements. The buyer only needs the action of its transpose on two vectors. If two stages send $kappa$ through matrices $L$ then $J$, testing the result against $rho$ requires $L^top(J^top rho)$. The verifier can run this calculation backwards once and retain a vector of key length.

`private_step prepare-vulkan HELPER` starts `llama-dark-pouw-local-adjoint` on a trusted device controlled by the buyer. The CPU chooses the probes and prepares the integer weights, digests and bounds. The Vulkan kernel contracts the digit spectra with rotated probe coefficients. Rust combines both signs and all blocks modulo $q$, applies the transpose transform and writes 96 authenticated records. The first helper protocol moved roughly 1.54 GB through local pipes. Sending those probes to the outsourced operator would let it manufacture errors in the common kernel of the tests.

The default setup compares one complete matrix with CPU preparation. `--audit` checks every matrix on the *same* probes. A separate audit on the Radeon 890M matched all 96 masks and contractions before the pipelining optimization. An independent registration comparison also reproduced the bytes of all 96 memos. Fresh builds draw new probes. Cache file equality across such builds would be surprising.

#manual-table(
  (111pt, 1fr, 1fr, 1fr),
  [*Buyer hardware*], [*CPU preparation*], [*Local Vulkan preparation*], [*First registration*],
  [Radeon 890M system], [249.31 s], [19.07 s], [1.62 s],
  [RX 6750 XT system], [367.84 s], [13.97 s], [2.03 s],
)

The two hosts ran with two logical CPUs under shared load on December 15, 2026. The preparation times exclude loading the GGUF. The 43,786,990-byte `DRGSKT04` cache and its authentication key are buyer secrets. The helper must exit cleanly before publication. Separate authenticated registration records save repeated weight checks. They bind the corresponding sketch, tensor identity, shape, raw blocks and scale data. Registration still compares the operator's digests. A damaged memo costs a recheck. A retired sketch needs fresh probes.

The table uses the second version of the helper protocol. The buyer
prepares the integer weights and shares a bounded memory region with
the local helper, waiting for its response before reusing the region.
The two private pipes carry 166,339,584 bytes plus the greeting, 89%
less than before. The earlier pipelined setup measured 24.82–30.15 s
on the integrated device and 26.18 s on the discrete one. Reusing
public data across jobs still requires fresh private probes.

=== Timing one continuation

A resident worker can retain public weights and spectra across leases. It still receives fresh session material. The hybrid worker prepares inputs and runs the Horner chains on Vulkan, then scans encrypted rows on the CPU. On the RX 6750 XT test host, scan shaders alone took about 95 ms, yet synchronous uploads spent 1.76–1.78 seconds waiting on the host. CPU scanning cut the upload wall time to 57–72 ms. The stages overlap, so their timers cannot simply be added.

#manual-table(
  (139pt, 1fr, 1fr, 1fr),
  [*RX 6750 XT worker*], [*Registration*], [*Encrypted decode*], [*Through claim*],
  [Fresh hybrid, warm buyer], [2.09 s], [3.71 s], [11.38 s],
  [Warm Vulkan], [174–176 ms], [4.13–4.16 s], [9.84–9.89 s],
  [Warm hybrid], [174–177 ms], [3.30–3.33 s], [9.02–9.23 s],
)

The warm figures cover two leases each, with a 10,240 MiB spectrum-cache budget. They exclude initial sketch construction and the later wallet withdrawal. A separate cold run took *43.40 s* from empty buyer cache through the purchase, private result replay, claim and independent local D12 withdrawal. After two interruptions the receiver recovered the same proof and terminal pin. The decode inside it took 3.63 s. All 96 outputs matched the CPU comparison bit for bit.

A separate 46.01 s cold run on the Radeon 890M host included buyer replay and export for the browser, with settlement in the local host. The second helper protocol reduced that run to 36.40 s and the RX 6750 XT run through withdrawal to 29.46 s. The two stop at different events. The Radeon 890M host measured 5.47 and 5.77 s for two warm hybrid continuations. Its resident local quantized CPU reference took about 0.14 s. For speed on that machine, keep the computation local.

The worker's `[dpw-exec]` records distinguish input preparation, Horner packing and scanning on the returned answer. A device can prepare inputs while the CPU still runs Horner. These logs are observations from trusted local tests. Neither they nor a successful arithmetic comparison attest to a remote device. The reproducible controls are in `docs/notes/compute-adjoint.md`, `compute-hbox.md` and `compute-backends.md`.

Each group of 24 projections pays two quote units. In `private_purchase full` the worker can earn all eight before the local head runs. The managed buyer withholds the last two until it publishes the answer and pin. A later private replay checks the saved answer against the local model and an independent pin. It produces no public proof of the encrypted exchanges. @ch-purchase follows the evidence needed to collect an earned group after communication stops.

== Obtaining a private probe without the weights

The measured buyer already has the GGUF. A client without the matrix could instead obtain coded probe images through `fetch_raa_sketch_via_single_server_pir`. This addresses the storage needed to build a sketch. It leaves the local model operations and the provenance of those images as separate requirements.

A seed defines a public Repeat-Accumulate-Accumulate code with repetition factor `r = 4`, two `TurboSHAKE256`-seeded permutations, and two prefix-sum accumulators over $FF_q$. The database contains the probe images of the public code columns, $M = 4 dot "packed_rows" dot n_"cols"$ in all, under a 32-byte Merkle root `raa_sketch_root`. For each probe the client selects $t$ distinct secret indices and retrieves the records by single-server ring-LWE PIR, with a fresh session per batch. It checks each record's Merkle path against `raa_sketch_root` and combines the records with secret nonzero weights $alpha_s$. Because the sketch is linear, $sum_s alpha_s dot "record"_s$ is itself a valid probe image. The weights $alpha_s$ stay local.

What binds `raa_sketch_root` to the weights the chain committed is a `RaaSketchAttestation` (domain `DRGRAA02`, FIPS 204 context `"dreggference/raa-sketch-pir/mldsa44/v1"`). The model's on-chain registrar signs, with `ML-DSA-44`, the tuple of program, model, registrar address, matrix index, dimensions, the matrix's W root, the packed layer digest, and `raa_sketch_root`. The verifier requires the identity's operator to equal `ModelRecord.registrar` and requires `verified == 1`. It requires that the SHA-256 of the presented public key match `OperatorNodeIdentity.mldsa44_pk_hash` at the client's slot, honoring the rotation window used for bond slashing. It requires the W root to match `ModelRecord.w_mat_root`, directly or by a `ModelManifest` path. The Manual at `5831ffc19b` reports `2.66 ms` for signing. The public key and signature together are `3,732 B`.

#figure(
  sequence-ladder(
    (
      ("Thin client", "0 B weights", rgb("#eef4fa")),
      ("RAA PIR server", "untrusted", rgb("#fdf8f2")),
      ("Chain", "records, identities", rgb("#f3f7ee")),
      ("Worker", "public PTQ1_0", rgb("#fcf6f6")),
    ),
    (
      ("msg", 0, 2, "fetch model record + registrar identity", "W root, ML-DSA-44 key pin, slot"),
      ("msg", 1, 0, "attestation (DRGRAA02)", "ML-DSA-44 over sketch root"),
      ("note", 0, "pin, rotation window, sig: 0.063 ms"),
      ("msg", 0, 1, "PIR batches for t indices", "one RLWE session per batch"),
      ("msg", 1, 0, "probe records + paths", "checked vs sketch root"),
      ("note", 0, "probe = sum of alpha_s * record_s"),
      ("msg", 0, 3, "masked rows B_in + ksk", "StreamReinsPIRe query"),
      ("msg", 3, 0, "b*, y_root, signed receipt", "scan retained for opening"),
      ("note", 0, "check rho . b* before decryption"),
      ("msg", 0, 3, "optional tab tick", "retire on failure and retain evidence"),
    ),
    col-spacing: 3.85,
    row-step: 0.86,
  ),
  kind: image,
  supplement: [Figure],
  caption: [A possible thin-client exchange with a registrar-attested database. The probe is assembled from privately retrieved RAA-coded records whose root the registrar attests under a pinned `ML-DSA-44` key, with the choice of linear functional private under the PIR assumptions.],
) <fig-raa-pir>

The registrar's signature binds the advertised roots and identities. Correct derivation of the database from the named weights still depends on the registrar. PIR hides the selected records under its encryption assumptions. The 0.063 ms reported at `ad3e2ef1bc` is for attestation verification. The timing test averages 200 calls including identity, pin, signature, layer and root checks for a single matrix.

A separate `DRGTAB01` service can release PayWord ticks per checked query. `Dispute58` distinguishes a wrong scan $Y=B W$ from a wrong correction $b^*-Y^top=H kappa$. A challenge needs attributable evidence and the relevant matrix commitments. The signed fault in the grouped Pool5 experiment stopped further payments locally. It did not invoke a court or demonstrate a slash. The deployment and evidence requirements differ across the entry points in `docs/notes/inference-protocol-paths.md`.

#spec-card(
  "Registrar-attested RAA sketch",
  tag: "RaaSketchAttestation / DRGRAA02",
  purpose: [Bind a single-server PIR database of RAA-coded probe images to the weights committed on chain, so a weightless client can assemble a secret verification sketch.],
  inputs: [`ModelRecord` (`registrar`, `w_mat_root`), registrar `OperatorNodeIdentity` (`mldsa44_pk_hash`, rotation window, `verified`), client slot, packed layer digest, `raa_sketch_root`, `ML-DSA-44` public key (`1312 B`) and signature (`2420 B`).],
  outputs: [An accepted root against which every PIR record's Merkle path is checked; a `SketchBank` MACed under the client's key.],
  law: [Operator equals registrar; pin matches at the slot; the W root is proven against `w_mat_root` directly or by manifest path; the signed message binds program, model, registrar, matrix, dimensions and both roots.],
  refusals: [Wrong program, model, layer, RAA root or W root; flipped signature byte; unpinned or swapped key; another registrar's signature or identity; `verified = 0`; a rotated-out key after its window.],
  proof: [dreggference-node/src/sketch_pir.rs (attestation tests) · hfhss/lean/Hfhss/StreamReinsPire.lean (direct relation, decryption-key-independent verdict, conditional reaction-oracle reduction) · StreamReinsPireGame.lean (two-key game)],
)

== Distributing a product with Dragon’s Breath

=== What breaks first

Suppose a client wants $Y = X W$ where $X$ (the activations of a prompt) is private, $W$ (a projection of an open model) is public, and the available compute is a crowd of phones, browser tabs and home GPUs. Three simple designs fail in three different ways.

Sending $X$ in the clear to a volunteer leaks the prompt to whoever runs the device. Hiding $X$ with a one-time mask $X + R$ works for one device, but the client must then compute $R W$ itself, which costs as much as the original product.

Splitting the *inner* dimension $K$ instead, so that each device holds a slice of $W$'s rows and returns a partial sum, keeps device memory small but makes every device return a full-width answer. At the `Ternary-Bonsai-2.5-27B` MLP shape ($K = 5120$, $N = 17408$), `profile_reports_strip_and_inner_k` models a 16-way inner split with no errors at 31 full results. Its 32-strip column profile needs 48 answers allowing for eight errors, or $1.5 times$ the clear result in values.

Waiting for every device makes the whole product as slow as the slowest phone, and a single device that returns garbage poisons the result undetectably.

`Dragon's Breath` addresses each failure on its own axis. The Mersenne field $FF_p$ with $p = 2^(31) - 1$ (`M31`) gives exact residues. Recovering integer outputs requires range bounds. In the `DRGBRTH1` protocol the client first turns private rows into masked droplets (*spray*). Each device multiplies a droplet by a public weight strip (*catalyze*). The client filters, decodes and unmasks the products (*ignite*).

=== Protecting input rows with a ramp and a fountain

$X$ is cut into $k$ row blocks $X_1, ..., X_k$, and the client draws $T$ uniform mask blocks $R_1, ..., R_T$. Droplet $m$ is
$ q_m = sum_j a_(m j) X_j + sum_(t) c_(m t) R_t + G e_m. $
The data coefficients $a_m$ are systematic for $m < k$ and afterwards a robust-soliton LT draw, so the code is rateless: any integer $0 <= m <= p - T - 2$ names a valid droplet, and the client can keep spraying until enough answers return. The mask coefficients form a Cauchy row, $c_(m t) = 1 / (beta_m - t)$ with $beta_m = T + 1 + m$ and $0 <= t < T$. Any $T$ distinct rows of a Cauchy matrix are linearly independent, so any $T$ distinct droplets are jointly uniform whatever $X$ is. That is Shannon secrecy in the uniform-mask model. With noise enabled, the last term uses a public Repeat-Accumulate-Accumulate code $G$ and sparse noise $e_m$ for Dual-LPN masking. For coalitions that see more than $T$ droplets, protection beyond the ramp guarantee depends on the hardness of the resulting noisy problem.

The device computes $q_m W$, one plain matrix product. The client never computes $R_t W$. Those products are simply further unknowns of the decoding system, which is why ignition needs $k + T$ independent droplets rather than $k$. Ignition subtracts the noise contribution $e_m^top H W$ using a precomputed hint $H W = G^top W$, peels the sparse LT rows with inactivation, and solves the dense remainder by Gaussian elimination.

#example-box([A one-mask ramp over $FF_7$])[
  Work over $FF_7$ with one scalar secret $x = 3$, one mask $r = 6$ ($T = 1$), no noise, and a public weight $w = 5$. Droplet 0 is systematic: $beta_0 = 2$, so $c_0 = 2^(-1) = 4$ and $q_0 = x + 4 r = 27 equiv 6$. Droplet 1 is an LT draw with $a_1 = 2$: $beta_1 = 3$, $c_1 = 3^(-1) = 5$, and $q_1 = 2 dot 3 + 5 dot 6 = 36 equiv 1$.

  *Privacy against one device.* A device that sees only $q_0 = 6$ learns nothing: for every candidate $x'$ the mask $r' = (6 - x') dot 4^(-1) = 2(6 - x')$ explains the droplet. A device that sees *both* droplets solves for $x$ and $r$. This is why the engine assigns devices to disjoint clusters so that no device sees more than $T$ droplets of one ramp.

  *Ignition.* The devices return $y_0 = 6 dot 5 equiv 2$ and $y_1 = 1 dot 5 equiv 5$. The client treats $u = x w$ and $v = r w$ as unknowns: $u + 4 v = 2$ and $2 u + 5 v = 5$. Substituting $u = 2 - 4 v$ gives $4 - 3 v equiv 5$, so $v = 2$ and $u = 2 - 8 equiv 1$. Indeed $x w = 15 equiv 1$, and the client never multiplied the mask by $w$.
]

#invariant-box(
  "Disjoint Cauchy ramp privacy",
  [For the Cauchy part of `spray.rs`, with mask row $(beta - alpha_t)^(-1)$, any $m <= T$ droplets at distinct $beta$ disjoint from the poles $alpha$ admit an explicit bijection on mask space $FF^T$ carrying every view of secret $x_1$ to a view of secret $x_2$. Separately, `t_collusion_privacy` proves the same for a polynomial ramp with scalar secret, and `nested_security` shows that adding a uniform ramp to any masked value keeps it uniform, with total-variation distance bounded by the mask's.],
  src: "dragons-breath/lean/DragonsBreath/CauchyRampAndFloors.lean (cauchy_ramp_disjoint_t_privacy) · DropletSwarm.lean · PositiveCryptanalysis.lean",
)

The LPN floor is sized by an information-set-decoding cost model. At inner dimension 576 and code length 2304, the default `Everyday80` preset uses noise weight 73, which the README's Prange table credits with 80.9 bits post-quantum and 141.6 classical. `Standard128` uses weight 116, for 128.2 and 236.0 bits. The preset test covers dimensions 576, 1536 and 4096 for `Everyday80` and 576 and 4096 for `Standard128`, checking that one weight lower misses a target. The repository is explicit about what this rests on. LPN hardness is an assumption, the model covers Prange only, and the RAA minimum distance (lightest word found: 2297, against a Gilbert–Varshamov floor of 1664) is a measured upper bound, not a proof.

=== Coding the output columns

$W$ is cut along its output columns into $B$ strips $W_0, ..., W_(B-1)$. The device assigned task point $a$ holds one coded strip
$ C_a = sum_(s=0)^(B-1) a^s W_s $
and answers $q C_a$. For each output column, the answers across tasks are evaluations at the points $a$ of a polynomial of degree below $B$ whose coefficients are the wanted $q W_s$. Collecting $n >= B + 2 e$ answers lets Berlekamp–Massey decoding with erasure interpolation recover every $q W_s$ while correcting $e$ wrong answers. Missing answers from stragglers are erasures, which cost one point each instead of two. No column mask is needed, because $W$ is public and $q$ is already masked. The recorded `SmolLM2-135M` run reports a maximum coded strip of 147,456 bytes.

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
      [*1.* In the RS decoder, collect $n >= B + 2 e$ answers per row for up to $e$ errors.\
       *2.* Check the accused entry against the strip before issuing a `SlashCert`.\
       *3.* Spark check $y r_p = q (W r_p)$ with secret probes.\
       *4.* Subtract $e^top H W$, peel LT rows, solve $X_j W$ and $R_t W$.]
    }))
    line((gx + 5 * cw + 0.05, 2.4), (ix - 0.05, 2.4), stroke: 0.9pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))
    content((gx + 2.5 * cw, 0.15), text(size: 6.8pt, fill: luma(70))[red: poisoned answers (errors) · grey: stragglers (erasures)])
  }),
  kind: image,
  supplement: [Figure],
  caption: [The two axes of `Dragon's Breath` in the Reed–Solomon decoding mode. Each row shows five task positions within the cluster for that droplet. With a positive ramp the engine assigns disjoint clusters, so the task points change from row to row. The client decodes each row before checking and igniting.],
) <fig-dragons-grid>

=== Checking a returned strip

Before a decoded response reaches the peeler, the `Sieve` runs a spark check. It holds secret Freivalds probes $r_p$ and, for each issued droplet, the probe images $q_m (W r_p)$. A response $y$ passes if $y r_p = q_m (W r_p)$ for every probe. The implementation draws secret combinations from a probe bank. The `Sieve` needs neither masks nor noise. It discards a failing row before the LT decoder sees it. The probes stay private even though the check needs no mask secrets. By default, before this check, `SprayEngine` filters signed strip answers with fresh post-commit Freivalds challenges and interpolates from $B$ verified answers with a four-point Lagrange check. The $abs(FF)^(-k)$ rate in `postcommit_freivalds_k_probe_exact_cheat_rate` concerns a fixed wrong vector and $k$ independent uniform probes.

With public weights attached, the client issues a `SlashCert` only when `verify_against_strip` confirms a signed entry disagrees with the recomputed dot product. The certificate records `strips`, `max_errors`, `context`, `column`, `accused_task` and the signed `responses`. For the strip polynomial, `slash_cert_sound` needs $n >= B + 2 e$ distinct points and at most $e$ disagreements with each of the true and decoded polynomials. The older `PTJ1` court is retired. This certificate by itself gives no penalty on the buyer's Pool5 lease.

#counterexample-box(
  "Where the guarantees stop",
  [Three mechanized or tested failures bound the design. In a noiseless ramp, $k + T$ linearly independent observations determine $X$ and every ramp mask, which is why `weightless_ramp` checks that no declared observer would read more than `ramp_t` droplets of one ramp. If the Freivalds challenge is known before devices commit, a single device forges with any $delta$ satisfying $chevron.l gamma, delta chevron.r = 0$ for the known challenge $gamma$. And with more colluding liars than the decoding radius, the decoder can miscorrect and blame *honest* devices (test `over_radius_miscorrection_blames_honest_workers`), so the blame guarantee holds only within $e$.],
  src: "dragons-breath/lean/DragonsBreath/CauchyRampAndFloors.lean (broadcast and pre-commit refuters)",
)

=== A public proof of the decoded aggregate

In `dragons-breath-condenser/tests/proved_projection.rs`, six local TCP workers compute a synthetic $24 times 16$ integer up projection. The host uses the decoded values as its proof witness. Here write the public claim in column notation as $(y,x)=(A x,x)$. The echoed input lets the verifier check which vector was used. For challenge vectors $c,e$ the equality reduces to

$ c^top y + e^top x = (A^top c + e)^top x. $

The verifier checks the adjoint relation with the public input echo. Before moving from `M31` to the proof field the bridge bounds each output by $sum_j abs(A_(i j)) max_t abs(X_(t j)) < 2^30$. Without that condition a perfectly valid field result could be lifted to the wrong integer. The test rejects a changed input, a different weight and even a fresh proof produced from an incorrect output. This `TestFast` example exposes the input publicly. It checks the aggregate product and leaves worker attribution, rescaling and further model operations outside the proof.

=== What a larger fleet can run

The condenser interleaves sprayed public-weight contractions with local operations including `RmsNorm`, `Silu`, `Gelu`, `Softmax`, `Rope`, `Clip` and `SgdUpdate`. It checks accumulator bounds from the declared ranges before rescaling. The `dragon_bench` record in `dragons-breath/validation/results/dragons_breath_benchmarks.json` used 48 simulated devices with 25% loss and 10% Byzantine faults at `Everyday80`, `ramp_t = 2`.

#manual-table(
  (148pt, 1fr, 72pt),
  [*Program*], [*Result*], [*Return / clear*],
  [`SmolLM2-135M-Instruct`, 30 layers, int6 weights, int8 activations], [Token for token equal to the clear quantized run on two prompts; 21,000 sprayed projections (210 per token); 393,923 poisoned answers caught; 0 honest devices blamed], [$2.81 times$],
  [Private LoRA: forward, VJP and 6 SGD steps], [Every node equal to the clear run; loss 191.3 to 7.09], [$9.84 times$],
  [2D PDE stencil, 4 steps], [Every node equal to the clear run], [$8.25 times$],
  [Biometric batch search + dead-drop pickup], [8 of 8 identities matched; all pickups correct], [$2.13 times$],
)

The measured ratios divide signed reply bytes by the bytes of all clear $q_m W$ answers, summed over droplets. They range from $2.1 times$ to $15.75 times$ (a small MLP). The modeled $1.5 times$ at the 27B shape counts only the required strip values. Time is the real cost: on one thread with a simulated fleet, the sprayed `SmolLM2` run took about 170 s per prompt against about 0.35 s in the clear. The language model is also exactly as good as its quantization. Asked how many r's are in "strawberry", the quantized model answers "2", and the sprayed run reproduces that wrong answer exactly.

Generation is where batching pays. A one-row query needs at least $T + 1$ independent droplets. For a batch the planner tries at most four row blocks and varies the spare droplets with fleet capacity. With the local n-gram drafter, `speculative_sprayed_generate` checks up to $K - 1$ drafts with the pending token in one causal batch and keeps the longest agreeing prefix. The target's greedy choice replaces the first disagreeing draft. The README records 6 sprayed rounds instead of 49 on one prompt with 32 local worker processes (3 silent, 2 corrupting). It reports 39,060 bad answers caught with no honest worker blamed. Most of the gain came from batching the prompt. The same crate carries a `sparse_moe` combinator, which pads every expert to the same row count so workers see identical shapes. It also carries a `dead_drop` epoch board from which results are picked up by two-server DPF-XOR PIR or single-server `StreamReinsPIRe-PIR`, and a TEE triad that checks AMD SEV-SNP, Intel TDX and AWS Nitro attestations before accepting three seed contributions.

== A private adapter under one key

=== Separating the low-rank path

A threshold protocol needs enough independent operators online to make a quorum. Can one server evaluate a fine-tune without seeing it? In the example here almost all the FLOPs belong to the public base weights and only a small low-rank adapter is private. The `hfhss` README puts the public share at 99.2% of FLOPs for rank-32 adapters on `PTQ1_0` bases. Encrypting only the adapter path shrinks the homomorphic work to $X A B$ with $A in ZZ^(K times r)$, $B in ZZ^(r times N)$ and $r = 32$.

=== The $C_(127)^((7))$ tensor ring

`c127_ctct_lora.rs` implements a Gentry–Lee style ciphertext-by-ciphertext matrix product in BGV over
$ R = ZZ[X, W] \/ (X^n + 1, O_W), quad O_W = C_(127)^((7)), $
where $O_W$ is the degree-18 Gaussian-period subring fixed by a subgroup of order seven inside the 127th cyclotomic field. With $n = 512$ the ring has dimension $N = 18 n = 9216$ (#link(<appC-cyclotomics>)[Appendix C] covers cyclotomic subrings). In the evaluation domain each element is 18 $W$-slots times a negacyclic NTT over $X$. A matrix operand is a vector of ciphertexts indexed by the contraction index, with the secret in the row variable for the left operand and in the column variable for the right. The tensor
$ (b_u + a_u s_X) ⊛ (b_v + a_v s_Z) = c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z, quad f ⊛ g = sum_k f_k (X) g_k (Z), $
is, for a full tensor with contraction length $K$, one $(2 n times K) dot (K times 2 n)$ modular GEMM per RNS prime and slot. The heavy lifting is therefore ordinary matrix multiplication, which is what accelerators are built for.

The LoRA layout splits $K$ into 18 slot blocks, one per $W$-slot. Stage 1 forms per-slot partials $X_l A_l$ with contraction length $ceil(K/18)$. `tensor_rank` reduces the GEMM output width to $n + r$. `relinearize_extract_rank` keeps the first $r$ columns, matching full relinearization followed by extraction bit for bit in the test. A Galois trace over $W$, factored as $(1 + sigma^9)(1 + sigma^3 + sigma^6)(1 + sigma + sigma^2)$ for $sigma : zeta |-> zeta^3$, sums the slots and replicates $X A$ into every slot. Stage 2 multiplies by $"ct"(B)$ with a rank-$r$ contraction. A final switch moves the result to a 38-bit modulus $q_"out"$ (274,876,735,489), so the client downloads two components at 38 bits per coefficient.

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
      #text(size: 7pt)[CRT recovers $X A B$ for $abs(X A B) < t_0 t_1 / 2$, 44.8 MB down per prime]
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
  An INT8 product at $K = 5120$ and $r = 32$ can reach about $2^(38.3)$ in magnitude, so the plaintext modulus must exceed about $2^(39.3)$. For a single $t approx 2^(41)$, `c127-ctct-private-lora.md` reports projected stage-2 noise near $2^(157)$, $Q P approx 2^(216)$ and a model estimate of 112.7 bits at $N = 9216$. The implementation uses $t_0$ = 2,096,009 and $t_1$ = 2,091,437, both congruent to 1 modulo 127 so that all 18 slots split. The stage-2 bound must fit below $Q / 2$. CRT recombination is exact while $abs(X A B) < t_0 t_1 / 2$, a limit just below $2^(41)$. The cost is running the pipeline twice.
]

The parameters are $n = 512$, $log_2 Q approx 108$, $log_2 (Q P) approx 162$, a uniform ternary secret and $"CBD"(1)$ noise, with the note's core-SVP estimates of 167.6 bits classical and 152.1 quantum. In `C127OutputSwitch.lean`, `switch_decrypts` gives the algebra over a commutative ring and `delta_divisible` gives the integer identity. For the benchmark shape, `c127_out_fits_q_out` evaluates the stated bounds in exact naturals for both modes and both plaintext primes. The control at 256,951,699,457 fails the bound.

=== What it costs and what it promises

On a 32-vCPU server at the shape $T = 512$, $K = N_"out" = 5120$, $r = 32$, all 2,621,440 outputs decrypt exactly. The `HybridR2` run in `c127_shape_sweep_epyc.json` took 3,045 and 3,082 ms of server time for the two primes. In the earlier `c127_ctct_lora.json` run the encrypted adapter took 7.1 s over both primes, against 185 ms for the *clear base projection* and 18 ms for the clear LoRA: about 38 times the base projection. Per prime, the key-switching keys are 398 MB (or 218 MB in the Galois baby-step giant-step mode).

In `qwen35_private_lora_generate.json`, an adapter on `layers.12.mlp.down_proj` of `Qwen3.5-0.8B-Base` reproduced the reference greedy tokens 9 of 9 on each of two prompts, with zero exact-value mismatches, at about 2.4 s of server time per call on a 12-thread laptop. Two caveats belong next to that result. The recorded driver ran the base model at the *client*. The project's protocol note calls that variant pointless as a product, because a client that can run the base model can run the adapter too, and the server-side base projection under `ct × pt` encryption lives in separate code paths. And the threat model is one key holder with confidentiality only. The server can return anything at all, and the client must not let a decryption failure become a reaction oracle (see the pre-decryption check earlier in this chapter).

#rationale("Where councils and enclaves fit")[
  Two neighbouring constructions are easy to misfile under "single server". `TM-HSS`, traced-axis matrix homomorphic secret sharing over the same $C_(127)^((7))$ ring, uses *three custodians*. Its contraction is plain integer matrix multiplication without NTTs. `traced_axis_hss_commutes` in `TracedMatrixHss.lean` moves a secret on the traced axis through that contraction. A counterexample rules out the corresponding identity on the first axis. The notes report three-process timings without archived result files. Hardware enclaves enter through `tee-verify-core`, an offline verifier for SEV-SNP, TDX and Nitro attestations with no inference runtime of its own. The strict triad in `Dragon's Breath` checks three distinct vendors and consumes a session nonce before accepting the seed contributions. Secrecy of their XOR assumes at least one independent contribution remains secret.
]

== Fully dark inference with three custodians

With proprietary weights the goal is to hide weights, prompt and activations from any one custodian. The `HFHSS` layer experiment uses three processes holding authenticated additive shares and targets security with abort against one actively malicious custodian. Fixed-point multiplication adds the operands' fractional bit counts, so restoring the scale calls for *truncation* (division by $2^s$ and rounding) while the values are still secret.

=== Truncation in one field, and why it costs ten kilobytes

The textbook trick masks the secret $x$ with a random $r$, opens $hat(x) = x + r$, divides the public value, and subtracts $r / 2^s$ from the shares. To keep the distributions of $hat(x)$ for different inputs close, a uniform interval mask must be much wider than $x$. For $abs(x) < 2^(48)$ and distance below $2^(-70)$ this construction uses a 119-bit mask, which does not fit in the 61-bit field $p_(61) = 2^(61) - 2^(54) + 1$ without wrapping, and a wrapped sum no longer divides correctly. In the bit-dealt baseline a dealer handed out the mask bit by bit (`trunc_x`). Adding a range check (`trunc_v`) brought the cost to 9,976.4 bytes per element in six rounds. In `trunc_x` a corrupt dealer can bias rounding through its choice of mask.

=== Two planes, pair-seeded masks

`Party::trunc_rns` in `dark-3pc-core/src/mpc/rnsgates.rs` uses the arithmetic of `dark-nonlin/src/rns_trunc.rs`. It keeps every value in *two* planes, modulo $p_(61)$ and modulo $m_(61) = 2^(61) - 1$, each with its own MAC key. Together they represent integers modulo $M = p_(61) m_(61) approx 2^(121.99)$, which is wide enough for 119-bit masks. Each *pair* of custodians shares a seed. For every element and call, pair $\{a, b\}$ expands a word $w in [0, 2^(119))$ and sets
$ r_(a b) = w - 2^(s-1), quad q_(a b) = floor(w \/ 2^s), quad r_(a b) = 2^s q_(a b) + rho_(a b), quad rho_(a b) in [-2^(s-1), 2^(s-1)). $
Both members compute the same values with no message, and no mask comes from a single dealer. Each custodian misses exactly one of the three pair masks, so it always faces at least one mask it does not know.

#pseudocode("Two-plane truncation trunc_rns (per element, both planes)")[
  \/\/ shares [x] in Z\_p61 and Z\_m61, |x| < 2^vb, vb <= 58\
  for each pair (a,b) in {01, 12, 20}: derive w\_ab, r\_ab, q\_ab from seed\_ab   \/\/ no messages\
  [xhat] = [x] + [r\_01] + [r\_12] + [r\_20]                                   \/\/ local\
  dealer d hands its padded shares to the two evaluators\
  evaluators open xhat in both planes (one round), record both MACs for the flush\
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
    content((px + 3.15, 4.35), text(size: 7.8pt, weight: "bold")[MaliciousTreeCluster stage-1 barrier])
    content((px + 3.15, 2.5), box(width: 6.0cm, {
      set par(justify: false, leading: 0.45em)
      set text(size: 6.9pt)
      [*1.* Dealer deals DPF equality keys and eviction DCF keys as $(2, 3)$ replicated shares over $FF_(M_(61))$.\
       *2.* VeriFSS three-moment checks plus degree-2 multiplication checks, batched in $"Ext"_3 M_(61)$, precede the leaf and stash openings.\
       *3.* For fixed errors the model's abort decision ignores the database and index. A nonzero value error passes for at most one MAC key.\
       *4.* Edge disputes use WOTS+ signatures. The harness requires two independent votes for attribution.]
    }))
  }),
  kind: image,
  supplement: [Figure],
  caption: [In two-plane truncation (left) each custodian knows two of the three pair seeds. Each evaluator sees $hat(x)$ with one mask it cannot remove. The distributed ORAM harness (right) checks pending key relations before opening leaves or stash flags.],
) <fig-two-plane>

#invariant-box(
  "Wrap-free, sound and private truncation",
  [With $K = 119$, $1 <= s < K$ and $abs(x) < 2^(v b)$, the opened $hat(x)$ satisfies $-M < 2 hat(x) < M$ for every $v b <= 58$ (`wrap_free_deployed`); at $K = 120$, $v b = 48$ the sufficient inequality fails (`wrap_free_fails_at_120`). Equal residues in both planes inside $(-M/2, M/2)$ force integer equality (`opening_determines`). The output satisfies $-2 dot 2^s < 2^s y - x < 2 dot 2^s$ (`trunc_sound`). With one unknown uniform mask, the opening distributions for $x$, $x'$ have distance below $2^(-70)$ at $v b <= 48$ (`opening_stat_dist_deployed`). For $0$ and $2^(v b) - 1$, `opening_stat_dist_attained` gives distance $(2^(v b) - 1) / 2^K$.],
  src: "hfhss/lean/Hfhss/RnsTruncation.lean",
)

The 1,000-element benchmark in `rns-truncation.md` measured 80.1 bytes per element in two rounds (opening and flush), against the ideal of ten 8-byte words (80 B). A product followed by truncation took 320.2 bytes against 10,096.5, a $31.5 times$ cut. Nonlinear functions use the same pair-seeded opening. In the batched `spline_v2` gate, a DPF key is dealt for $alpha = -r' mod K$ with carry bits bound in both planes, and random linear combinations batch the checks. The earlier single-test version cut a 256-entry quadratic spline from 5,408 to 2,560 bytes per element. The current gate checks both coordinates with separate calls to `batch_zero2`. In `dark_attention_3proc` the softmax subtracts a *public* constant in place of the row maximum. `score_in_table` in `MaxFreeSoftmax.lean` uses Cauchy–Schwarz to bound the shifted scores given bounds on the query and key norms, the RoPE coefficients and a sufficient table width. The norm bounds are inputs to this proof.

In the `4b96b1b` record for `Ternary-Bonsai-2.5-27B` layer 0 (Mode A, 48 tokens, eight reserved cores), moving from bit-dealt truncation to two planes with batched splines cut traffic $16.77 times$, from 96,313.3 MB to 5,742.5 MB. Summed stage rounds fell from 1,349 to 464 and wall-clock time from 497.0 s to 68.4 s ($7.27 times$), with output cosine 0.9999992 against an `f64` reference. That is one layer of 64. A separate plaintext CPU prefill of the same 48 tokens through the whole GGUF model took 8.24 s.

=== Larger committees and secret addresses

`share-fountain` is a separate engine for $(t, N)$ committees. Its Bonsai profile packs $l = 128$ secrets per Shamir sharing over $FF_(M_(61))$. `open_verified` runs a SCRAPE consistency test with Berlekamp–Welch fallback and blame within the correction radius. SwiGLU takes one opening with preprocessed correlations. RMSNorm takes several rounds. The conveyor models ticks of eight drafts with the accepted count in one-hot form. It includes a shared Gated DeltaNet rollback for the accepted prefix (#link(<appC-threshold-lwe>)[Appendix C] reviews threshold sharing).

Some programs must read memory at a secret address: an embedding row selected by a secret token, or a private key-value table. `MaliciousTreeCluster` (`dark-ram/src/malicious_tree.rs`) is a three-custodian Circuit-ORAM. *The local harness runs three custodian threads in one process.* It works over $FF_(M_(61))$ with $(2, 3)$ replicated state authenticated under MAC keys in $"Ext"_2 M_(61)$. Direct-to-replicated DPF and DCF evaluation removes a reshare and cuts the ideal recursive traversal count from four rounds per tree to three. Identifiers are split into limbs of at most 16 bits, and buckets are zero-initialized lazily. The interesting part is *when* a corrupted key is caught. If an evaluator learns that a key was bad only by watching an opening fail, the failure can depend on the secret index, which is a selective-failure leak. The stage-1 barrier checks pending `VeriFSS` relations before opening a leaf or stash flag. `stage1_preopen_selective_failure_immunity_and_forgery_bound` proves that a fixed nonzero value error with a fixed tag error passes for at most one MAC key out of $M_(61)^2$. For the same errors and key the modeled abort decision is independent of the database and index. The theorem leaves open whether the protocol itself keeps a custodian's errors independent of the secret. In an edge dispute `Stage1ConvictionEvidence` carries the accused party's WOTS+ signature (`w = 16`, 67 chains) on its commitments. The harness requires two independent votes from other custodians for `IdentifiableAbort`. A unilateral accusation yields `UnattributedAbort`. The requirement to select bit-dealt truncation belongs to the separate `oram` strategy of `sarvam_moe_3proc`.

== Proving statements about secret-shared witnesses

A committee that computed on shares often has to prove something about the result: that every activation lies in range, or that a committed table satisfies a public linear constraint. The naive answer is to reconstruct the witness at one prover, which hands that prover everything the sharing protected. Running a hash-based prover generically inside MPC avoids reconstruction but pays for every hash as a circuit.

=== Adding linear commitments with coOuterLab71

`coOuterLab71` (`dsig-lattice-pcs/src/co_outerlab71.rs`) works with the lattice PCS over $"Ring"_(71) = ZZ_(p_(61))[X] \/ Phi_(71)(X)$. Because $p_(61)$ has order 70 modulo 71, $Phi_(71)$ is irreducible and the ring is the field $FF_(p_(61)^(70))$ (#link(<appC-mlwe-msis>)[Appendix C] covers Ajtai commitments). An Ajtai commitment is linear, so $N$ principals can commit their shares and add the commitments, $t_x = sum_i t_(x, i)$, without hashing inside MPC. The local prover takes all $N$ shares, with $2 <= N <= 256$ and corruption threshold $1 <= t < N$. A single verifier checks the receipt. A `Standard128` test checks sizes below 64 KiB for 64 Boolean activations at $(t,N) = (1,2), (2,3), (3,5)$ and 256 at $(2,3)$.

Of the additive witness shares over $"GF"(p_(61))$, the first $N - 1$ are independent and uniform. Any $N - 1$ shares alone hide the witness. Each seat commits to six balanced base-$2^(11)$ digits per scalar, which recompose modulo $p_(61)$. Each principal commits to its commitment share before any are summed, because the gadget inverse $G^(-1)$ is nonlinear and a rushing principal could otherwise choose its share after seeing the others'. Before releasing commitments or sumcheck rounds, the parties open a masked batch check over $"Ext"_5$. A failed witness relation gives `InvalidWitness`. Tampering with authenticated openings can give `IdentifiableAbort` naming a seat.

=== The shifted-box leak

Lattice proofs reveal $z = y + c x$, where $y$ is a mask uniform on $[-M, M)$ and the shift $delta = c x$ depends on the witness, with $abs(delta) <= B$. The naive acceptance rule keeps any $z$ inside $[-M, M)$ and retries otherwise. That rule leaks.

#example-box("Two leaks and one fix at M = 4, B = 1")[
  The mask $y$ is uniform on the eight integers $[-4, 4)$. With $delta = 0$, $z = y$ always lands in $[-4, 4)$: 8 of 8 coins accept, and $z = -4$ appears with mass $1 \/ 8$. With $delta = 1$, $z = y + 1$ ranges over $[-3, 5)$: only 7 of 8 coins accept, and $z = -4$ never appears. An observer therefore learns about $delta$ both from how often the prover retries and from which boundary values show up.

  The tightened rule accepts only $z in [-(M - B), M - B) = [-3, 3)$. With $delta = 0$, the accepting $y$ are $[-3, 3)$: 6 of 8. With $delta = 1$, they are $[-4, 2)$: again 6 of 8. In both cases the accepted $z$ is uniform on the same six values. `shifted_box_trial_prhl_zero_loss` proves that the whole experiment, accept-or-retry included, has exactly zero pRHL loss for $abs(delta_1), abs(delta_2) <= B <= M$, and `shifted_box_conditioned_prhl_zero_loss` proves that accepted values are exactly uniform on the tightened box.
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

Summing independently drawn integer boxes gives a nonuniform distribution. `coOuterLab71` shares a single mask vector and checks the tightened message and blinder boxes together. A masked zero test decides acceptance before any coordinate of $z$ opens. For $D$ independent coordinates with common mask half-width $M_"box"$, acceptance half-width $A$ and fixed admissible shifts, the acceptance probability is $(A \/ M_"box")^D$. The two boxes can have different widths.

=== Range proofs by signed subset sums

To show $abs(w) <= "max_abs"$ for a shared $w$, `coOuterLab71` commits to 32 bits $b_i$ and derives public weights $W_i$ with $sum_i W_i = 2 dot "max_abs"$. It checks booleanity and $w = sum_i b_i W_i - "max_abs"$. `signed_subset_range_gate_sound` gives the implication over integers for any number of bits. The code caps $"max_abs"$ at $2^(30)$. The weights are $1, 2, 4, ...$ up to the largest power that fits, then a remainder, then zeros, so every subset sum from 0 to the span is reachable and nothing beyond it is. For $"max_abs" = 5$ the span is 10 and the weights are $(1, 2, 4, 3, 0, ...)$. Their subset sums are exactly ${0, ..., 10}$, so $w$ ranges over $[-5, 5]$.

=== Sharing binary field elements with coZodaBinPcs

In `coZodaBinPcs` (`dsig-binfield/src/cosnark_zoda.rs`), $N >= 2$ seats hold XOR shares in $"GF"(2^(64))$. Reed–Solomon encoding commutes with that sharing. Each seat commits separately. The public verifier needs no secret shares or MAC keys, but the transcript binds $N$ and the proof carries evidence for every seat.

For tensor ZODA, `CoZodaStatement` fixes the plan and its security target, the seat count, evaluation point, expected value, linear constraints and optional hiding dimensions. `verify_co_zoda` authenticates sampled rows and columns against each seat's roots and checks their XOR combination. Each seat contributes three 48-byte roots. The commitment payload alone is $144 N$ bytes, or $864 N$ with five additional commitments per seat for the hiding mask. The sampled data, paths and sumcheck messages cost extra. Hiding mode restricts constraints to the data rectangle and requires at least five more padding rows and columns than the corresponding sample counts.

The prefix protocol has a different receipt. `verify_co_prefix_binpcs` checks the `Qrom128` hiding plan and one root and set of Stage-0 openings per seat. It checks the recombined fibers and uses the ordinary prefix verifier for the later stages.

Before releasing commitments, the provers check a random combination of the witness relation with pairwise 320-bit MACs. A failed relation check returns `InvalidWitnessRelation`. The public verifier checks the relation independently. In `co_zoda_0ofn_colluding_committee_bypassing_precheck_rejected_by_verifier`, three seats skip this check under the `Das80` plan. The evaluation at zero is correct, but word 1 is one where the constraint requires zero. The verifier rejects. The hiding argument needs fresh masks and at least one honest seat.

#spec-card(
  "Dragon's Breath row-and-column protocol",
  tag: "DRGBRTH1 / Sprayer / ColumnFountain / Grid2D",
  purpose: [Compute $Y = X W$ over `M31` with private $X$ and public $W$ on an unreliable crowd, exactly, with blame for wrong answers.],
  inputs: [Row blocks $X_j$, ramp size $T$ (`ramp_t`), preset `Everyday80` or `Standard128`, strip count $B$, error budget $e$, device clusters with `Ed448` keys.],
  outputs: [Decoded $Y$ and, with public strip checks, `SlashCert` evidence for wrong signed entries. `DRGDRPL1` tags the auxiliary evidence. Signed returns measured 2.1–15.75 times the clear droplet answers.],
  law: [Uniform independent masks hide the input in any $T$ distinct droplets. The RS path corrects up to $e$ errors among $n >= B + 2 e$ distinct answers per droplet. Ignition needs $k + T$ independent droplets.],
  refusals: [Programs whose fixed-point accumulators could wrap; `weightless_ramp` assignments that exceed `ramp_t` per declared observer; responses failing the spark check; accusations beyond the decoding radius are not guaranteed sound.],
  proof: [dragons-breath/lean/DragonsBreath/{DropletSwarm, CauchyRampAndFloors, PositiveCryptanalysis}.lean (ramp privacy, unique decoding, post-commit Freivalds cheat rate, nested masking)],
)

#spec-card(
  "Private LoRA under C127 ct × ct",
  tag: "c127_ctct_lora / RelinMode::{HybridR2, GaloisBsgs}",
  purpose: [Evaluate $X A B$ for a private rank-$r$ adapter and private input on one untrusted server.],
  inputs: [$"ct"(X)$ with $T <= 512$ rows; $"ct"(A)$, $"ct"(B)$; key-switching keys (398 MB or 218 MB per prime) and two plaintext primes.],
  outputs: [Two ciphertext components modulo the 38-bit $q_"out"$ per prime; exact $X A B$ after honest evaluation and CRT while $abs(X A B) < t_0 t_1 / 2$.],
  law: [`lora_forward` calls `check_noise` to check bounds below $Q / 2$ at stage 2, $q_0 / 2$ before the switch and $q_"out" / 2$ afterward.],
  refusals: [Malformed output wire (wrong length, coefficient at least $q_"out"$, nonzero padding). A well-formed wrong result can pass these checks.],
  proof: [hfhss/lean/Hfhss/C127OutputSwitch.lean (switch algebra, worst-case chain, smaller-prime control)],
)

#spec-card(
  "Two-plane truncation and actively secure DORAM",
  tag: "Party::trunc_rns / MaliciousTreeCluster",
  purpose: [Truncate authenticated three-party shares without wrap and with masks no single dealer controls; read memory at secret addresses with pre-open key verification.],
  inputs: [Shares in $ZZ_(p_(61))$ and $ZZ_(m_(61))$ with per-plane MACs; pair seeds; shift $1 <= s < 119$ and value bound $v b <= 58$. For the ORAM: $(2, 3)$ replicated state, dealt DPF and DCF keys.],
  outputs: [Truncated shares in both planes (80.1 B per element in the benchmark). The ORAM model budgets three traversal rounds per tree. `IdentifiableAbort` names the culprit, stage and reason.],
  law: [Wrap-free at $K = 119$; error below two output units; per-opening statistical distance below $2^(-70)$ at $v b <= 48$; in the ORAM model, the abort decision is independent of database and index for fixed errors and key.],
  refusals: [MAC failure in either plane, dealer equivocation on opened values, failed `VeriFSS` checks and, separately, the `sarvam_moe_3proc` ORAM strategy without `--trunc-bits`.],
  proof: [hfhss/lean/Hfhss/{RnsTruncation, RnsSpline, MaxFreeSoftmax, MaliciousTreeDoram}.lean],
)

#spec-card(
  "Committee proofs over shared witnesses",
  tag: "co_outerlab71 / cosnark_zoda",
  purpose: [Prove a public statement from a witness held in shares.],
  inputs: [$N$ seats with additive shares over $"GF"(p_(61))$ (`coOuterLab71`, $2 <= N <= 256$) or XOR shares in $"GF"(2^(64))$ (`coZodaBinPcs`); public statement; anti-rushing commitments.],
  outputs: [A `coOuterLab71` receipt under 64 KiB at `Standard128` in the measured cases, or a collaborative `CoZodaProof` or `CoPrefixProof` with per-seat openings.],
  law: [For `coOuterLab71` the commitments add, the tightened box has zero pRHL loss and the signed subset-sum range gate is sound for $"max_abs" <= 2^(30)$. The binary verifiers check the public statement and the seat evidence.],
  refusals: [Failed relation (`InvalidWitness` for `coOuterLab71`, `InvalidWitnessRelation` for the binary protocols), authenticated opening faults with identified seat, constraints outside the data region in hiding mode.],
  proof: [dsig-v2/lean/Dsig/Crypto/CoOuterLab71.lean (uniform shares, digit recomposition, shifted-box zero loss, integer range gate, pre-open bound $1 \/ p_(61)^5$ for a fixed nonzero residual vector and nonzero multiplier). The binary protocols and their tests are in `dsig-binfield/src/cosnark_zoda.rs`.],
)
