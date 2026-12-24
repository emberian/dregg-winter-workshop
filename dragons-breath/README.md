# Dragon's Breath: Tensor Droplet Computing

Dragon's Breath lets a client hand a private tensor to a crowd of unreliable devices, have them do the
heavy linear algebra, and get back the exact answer. The devices are phones, browser tabs, Raspberry
Pis, laptops and homelab GPUs. Some are slow, some vanish, and some lie. The client only needs the
public weights to be public and a few percent of the work to stay at home.

Everything is arithmetic over the Mersenne field `M31 = 2^31 - 1`, so results are exact integers, not
approximations. The wire protocol is called `DRGBRTH1`, and it has three steps:

- **spray**: the private rows become masked *droplets*.
- **catalyze**: a device multiplies a droplet by the public weight (one plain matrix product).
- **ignite**: the client filters bad answers, peels the droplets, and unmasks the product.

Try it in the browser: the Studio in `docs/index.html` runs the real protocol compiled to WebAssembly.

## How it works

A product `Y = X W` is split along two axes.

- **Rows (privacy).** `X` is mixed with `T` uniform mask rows through a Cauchy/MDS ramp, then expanded
  into rateless LT droplets. Any `T` droplets reveal nothing about `X` (unconditional, zero bits). On top
  of the ramp every droplet carries a Dual-LPN mask from a Repeat-Accumulate-Accumulate generator
  (`q = Ramp(X, R) + G^T e`), so a collusion above `T` still faces an LPN instance.
- **Columns (memory and bandwidth).** The public weight is cut along its output columns into strips and
  coded with a Reed–Solomon fountain. A device holds **one** strip and returns **only that strip's
  columns**. Splitting the inner dimension instead makes every device return a full-width answer, about 30×
  the clear result at the shape of a 27B model's MLP; the strip code is modelled at 1.5× there. No program
  measured here comes to 1.5×: they return 2.1× to 15.8× (see Results). Inner-K sub-sharding remains
  available for single-row, very-low-RAM devices.

Before a response reaches the peeler it passes a secret-free spark check (Freivalds-style probes against
a public weight hint, about 3 µs per check on a 576×1536 weight). Reed–Solomon decoding
(Berlekamp–Massey plus erasure interpolation) corrects wrong answers and a `SlashCert` pinpoints the bad
column. A certificate is for the client and its auditors. `dreggference-program` in this tree can take a bond
for one (`OPEN_ED448_FRAUD_SLASH`), if the query, the strip and the answer fit in a 600-byte witness together,
which no product measured below does. That program is not deployed.

## Security presets

| | `Everyday80` (default) | `Standard128` |
|---|---|---|
| Prange ISD, post-quantum | 80.9 bits | 128.2 bits |
| Prange ISD, classical | 141.6 bits | 236.0 bits |
| RAA noise weight (inner dim 576, code length 2304) | 73 | 116 |
| Collusion up to `T` droplets | 0 bits leaked | 0 bits leaked |
| Lightest RAA word found / GV floor | 2297 / 1664 | 2297 / 1664 |

The preset weights are derived by a search over the ISD cost model, and the tests check that one weight
lower misses the target at inner dimensions 576, 1536 and 4096. LPN hardness is an assumption. The
cost model covers Prange only, and the RAA minimum distance is a measured upper bound, not a proof.
`TestFast` parameters exist for tests only.

## Results

Run from this repository with `cargo run --release -p dragons-breath-condenser --bin dragon_bench`
(output in `validation/results/dragons_breath_benchmarks.json`). The fleet has 48 simulated devices,
25% stragglers and 10% Byzantine poisoners, at `Everyday80`.

| Program | Result |
|---|---|
| SmolLM2-135M-Instruct, 30 layers, 210 sprayed projections per token | both prompts match the cleartext quantized model token for token; 393,923 poisoned answers caught, 0 honest devices blamed |
| Private LoRA forward, VJP and 6 SGD steps | every node equal to the clear run |
| 2D PDE stencil, 4 steps | every node equal to the clear run |
| Biometric batch search plus dead-drop PIR pickup | 8 of 8 identities matched, all pickups correct |

What went over the wire in the same run, signatures and all droplets included:

| Program | Sent to the fleet | Returned | Returned / clear result | Time, sprayed | Time, clear |
|---|---:|---:|---:|---:|---:|
| SmolLM2-135M, two short answers | 14.4 GB | 875 MB | 2.8 | 175 s and 168 s | 0.33 s and 0.35 s |
| Biometric batch search | 590 KB | 157 KB | 2.1 | 0.055 s | not recorded |
| 2D PDE stencil, 4 steps | 664 KB | 114 KB | 8.3 | 0.064 s | 0.09 ms |
| Private LoRA, 6 steps | 2.36 MB | 484 KB | 9.8 | 0.24 s | 0.50 ms |
| Small MLP classifier | 393 KB | 72.6 KB | 15.8 | 0.041 s | 0.04 ms |

More goes out than comes back in every one of them. The ratio is worst where a result has few columns, since
each answer carries a signature and the code adds the same number of strips to a narrow product as to a wide
one. The largest coded strip is 147 KB.

`dragon_chat` answers `What is the capital of France? Answer in one short sentence.` with "The capital
of France is Paris." The quantized model answers `How many r's are in strawberry?` with "2", which is
wrong (the answer is 3); the sprayed run reproduces exactly that text. Sprayed generation costs about
3 s per token with the simulated fleet on one thread; the clear run takes 10 ms. With real worker processes
the fleet's products run in parallel (see below).

## Real workers and speculative verification

`dragon_worker` is one strip worker as an OS process. It loads only the coded strips its operator sends it
(one 147 KB strip per projection for SmolLM2-135M, none of the other strips), answers `q C_task` and signs
every answer with its own Ed448 key. Links are mutually authenticated `DRGNET01` channels: the client pins
each worker's key, and the worker pins its operator (`--operator-pk`), the only client that may LOAD or
QUERY. The strip store and per-query cost are capped. `--insecure-dev-open` drops client authentication
for local experiments. Fault flags `--drop-prob`, `--corrupt-prob` and `--delay-ms` make a worker silent,
Byzantine or slow.

`TcpStripPool` is the client: it sends each droplet to all workers at once and gathers answers with a
per-droplet deadline. Once it holds enough answers to decode it waits only a short grace period, and it
stops waiting at all for workers that missed the previous droplet, so dead or hung processes do not
slow ignition. Use it with `dragon_chat --workers host:port,...` or `--spawn-local-workers N` (a
`--loss` fraction of them silent, a `--byzantine` fraction corrupting); `dragon_bench` takes the same
flags for its language-model run. `tests/net_workers.rs` spawns real worker processes, kills one, hangs
one and corrupts one, and checks the output against the clear run token for token with no honest worker
blamed.

A one-row query costs `T + 1` droplets for `T` mask rows; a `B = K` batch costs `K + T + 2` droplets for
`K` positions. `speculative_sprayed_generate` drafts up to `K - 1` tokens with a local clear drafter (an
n-gram lookup in `dragon_chat --spec-draft K`), sends the pending token and the drafts as one causal
batch (`LlamaCore::causal_step_batch`, one sprayed product per projection per layer), keeps the longest
prefix the target agrees with and replaces the first wrong draft with the target's own token. The tokens
are exactly those of token-by-token greedy decoding. Each batched pass is one sprayed round per
projection per layer, so rounds saved equal tokens decided per pass; the prompt also goes through as
one batch. Measured on SmolLM2-135M with 32 local worker processes (3 silent, 2 corrupting): the France
prompt (43 tokens, 7 answer tokens, 21 drafted, 4 accepted by the n-gram drafter) took 6 sprayed rounds
instead of 49, gave the same sentence, caught 39,060 bad answers and blamed no honest worker. The n-gram
drafter accepts little on short chat answers; the gain here is mostly the batched prompt.

## Repository layout

| Path | Contents |
|---|---|
| `crates/dragons-breath-core` | `#![no_std]` + `alloc`: field, `spray`, `column_fountain`, `grid`, `engine`, RAA hint, security tiers, `twisted_pauli`, `cohomology`, `positive_cryptanalysis` |
| `crates/dragons-breath-condenser` | `TensorProgram` DAG with VJP and fixed-point rescaling, TEE triad verifier, 3-process share condenser, dead-drop PIR and daemon, SmolLM2 runner with `ResidualHook`, `sparse_moe`, `hypergraph_bridge`, PTQ1_0 GGUF loader, `net_pool` (TCP strip pool), `spec_verify`, `dragon_worker`, `dragon_condenser_shard`, `dragon_dead_drop`, `dragon_chat`, `dragon_bench` |
| `crates/dragons-breath-wasm` | WebAssembly exports behind the Studio (`docs/dragons_breath.wasm`) |
| `lean/` | Lean 4.37.1 proofs, no external dependencies |

**Condenser.** Outsourced contractions are interleaved with barriers (`RmsNorm`, `SiLU`, `GelU`,
`Softmax`, `RoPE`, `Clip`, `SgdUpdate`) that rescale the fixed-point accumulators. A static bound check
rejects any program whose accumulators could wrap modulo `M31`. The TEE triad verifies AMD SEV-SNP
(1184-byte report), Intel TDX (v4 quote) and AWS Nitro (`COSE_Sign1`, ES384) against pinned keys and
measurements and requires three distinct vendors, so the seed stays private if any two vendors are
compromised. Vendor certificate chains are not walked; keys are pinned directly. The dead drop is a
content-addressed epoch board with two-server AES-NI DPF-XOR / XOR PIR and single-server 58-bit `StreamReinsPIRe-PIR`.

**Networked condenser.** `dragon_condenser_shard` is one shard of the triad as its own OS process
(0 = SNP, 1 = TDX, 2 = Nitro). Every private value is split into three additive shares over `M31`, so no
shard holds a cleartext activation and any two shards together see uniform values. The shards verify each
other's evidence, talk over X25519 + ChaCha20-Poly1305 channels bound to the attested keys, and agree on a
joint seed by commit-reveal. Each contraction is sprayed jointly: the shards' droplets `q_s` add up to a
`DRGBRTH1` droplet, the pool multiplies the sum once and returns shares, and the shards open only the sum of
their spark-check residuals. Requantization, `Clip` (ReLU), `ClipVjp` and `SgdUpdate` run as 3-party GMW on
bit shares with daBits; products of two private operands use matrix Beaver triples. Results equal the
cleartext run bit for bit, including a whole LoRA training step. The client is the data owner and acts as
the dealer of the correlations and the relay to the pool.

```sh
dragon_condenser_shard --vendor snp --attest fixture --listen 127.0.0.1:7101   # and tdx, nitro
```

`condenser_net::run_session` is the client. `tests/condenser_triad.rs` runs the three processes.

**Networked dead drop.** `dragon_dead_drop serve` is one board replica over HTTP
(`POST /post`, `GET /epoch-meta`, `POST /rollover`, `POST /pir-dpf`, `POST /pir-dpf-batch`,
`GET /hint-rlwe`, `POST /pir-rlwe`, `POST /pir-xor`). `submit` seals results,
posts them to two replicas and writes a ticket (receipt plus key) per result; `pickup --mode dpf|rlwe|xor`
fetches one later. The two-server DPF-XOR and XOR schemes leak nothing about the slot while the replicas do not collude; the
single-server `StreamReinsPIRe-PIR` scheme uses a compact `~29 KiB` epoch hint over 58-bit RLWE, and the client derives the public seed itself.

**Extensions.** `SprayConfig::weightless_ramp` (noise weight 0) keeps no `W` and no `G^T W` at the client:
the hint is the `K × probes` probe image, about 4.6 KB for 576×1536. `hypergraph_bridge` runs
`dsig-hypergraph` graphs over a batch, spraying `MatVec` (centered `F_p` lift, refused if it could reach
`2^30`) and evaluating the other ops at the Condenser; `vjp_sprayed` runs both legs of an optic.
`ResidualHook` steers, ablates or probes the clear residual stream between sprayed layers at no network
cost (`dragon_chat --steer-token`). `sparse_moe` routes top-`k` of `E` and pads every expert to the layer
maximum, so workers see identical products and no expert load.

**Experimental, non-LWE.** `twisted_pauli` is the symplectic 2-cocycle Weyl–Pauli algebra with a fast
Walsh product and a silent 128×128 matrix-triple PCG. An executable attack recovers the secret in the
untwisted abelian control, and the twisted algebra has center dimension 1. The PCG's hardness is an
assumption, and weak keys (supports with all-zero `a` parts) are documented. `cohomology` is a 2D
cochain complex with `d1 ∘ d0 = 0`, gauge cancellation on closed cycles and local triangle checks.

**Model weights.** `dragon_chat` downloads SmolLM2-135M-Instruct (Apache-2.0) into
`~/.cache/dragons-breath/` on first use. Model files are never part of the repository. The PTQ1_0
loader (28 bytes per 128 weights) was checked against a real PTQ1_0 layer with zero mismatches; point
`DRAGONS_BREATH_PTQ1_GGUF` at a file to repeat that test.

## Proofs

`cd lean && lake build` builds in about ten seconds with no dependencies: no `sorry`, no `native_decide`,
and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), listed per theorem in
`DragonsBreath/Axioms.lean`.

- `DropletSwarm`: `T`-collusion bijection privacy, exact unmasking, unique bounded-distance decoding,
  `SlashCert` soundness, instantiated at `M31`.
- `TwistedPauli`: cocycle identity, non-commutation obstruction, trivial center.
- `CohomologyStokes`: boundary–coboundary adjointness, `d1 ∘ d0 = 0`, gauge cancellation on closed cycles.
- `PositiveCryptanalysis`: additive fibre uniformity, `dual_distance_fools_low_degree`, the noisy Walsh
  bias `(1 - 2τ)^wt`, simplicity of `M_n(F)` and injectivity of homomorphisms out of it, `nested_security`.

Stone–von Neumann (that the twisted algebra is a matrix algebra) is not formalized.

## Build and test

```sh
cargo test --release --workspace
cargo run --release -p dragons-breath-condenser --bin dragon_chat -- --backend spray --prompt "How many r's are in strawberry?"
cargo build --release -p dragons-breath-condenser --bins
target/release/dragon_chat --backend spray --spawn-local-workers 32 --loss 0.1 --byzantine 0.05 --spec-draft 8
# The Studio opts into the deterministic demo seeds; a wasm32 build without them is refused.
cargo build --release --target wasm32-unknown-unknown -p dragons-breath-wasm --features sim-test-seeds
cp target/wasm32-unknown-unknown/release/dragons_breath_wasm.wasm docs/dragons_breath.wasm
```

## Limits

- In the default mode the sprayer's client keeps a hint of `rep` (at least 4) times the weight size per projection; weightless Ramp mode drops it to a few kilobytes.
- A `SlashCert` is confidential to the client or an auditor. Releasing it publicly could leak more than
  the `T`-collusion view; a public, succinct slashing proof is future work.
- Error correction is sound only up to the configured radius. With more poisoners than that, an honest
  device can be blamed, and a test constructs exactly that case.
- The networked condenser is semi-honest. Shares carry no MACs, so a deviating shard can corrupt a result,
  and the dealer must not collude with a shard.
- It has no shared evaluation for `RmsNorm`, `SiLU`, `GelU`, `Softmax` or `RoPE`; programs using them
  (including the SmolLM2 runner) still run in the in-process condenser, in the clear.
- Shard evidence is synthetic (`--attest fixture`, published test keys). No hardware evidence source is
  implemented.
- The dead drop speaks plain HTTP with no server authentication or posting credential, and assumes one
  poster per epoch.

## Closed Devnet programs

Earlier builds of this workshop ran three programs on Solana's Devnet. They are closed, and nothing in this
repository calls them:

- `dreggference-program`: `Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`
- `dreggference-col-dispute` (the retired `PTJ1` fraud court): `CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`
- `qsag-solana-sbf` (`Everyday80-1TX` custody): `9heTwnYuQgmCTGm8oaEavYUBZRMtVqRvYPefrerJkThn`

Licensed under AGPL-3.0-or-later.
