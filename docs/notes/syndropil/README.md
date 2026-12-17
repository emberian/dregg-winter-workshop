# Syndropil

Research on inference with private linear operators, local nonlinear computation and independently verifiable answers. We kept the experiments in the winter workshop so they use the same Bonsai engine, arithmetic, proof libraries and Lean statements. [Shared assumptions](brief.md)

## Experiments since the report

The [published survey](https://doi.org/10.5281/zenodo.25310651) freezes the earlier evidence. The following results belong to the next round.

* **Does the table pay across prompts?** [One release, four fresh answers](reuse.md) certified two with the large dictionary and three with direct proofs. A separate pair-product construction reduces enrollment to 17,472 additional bytes for the two-case predicate.
* **Can we reuse the new DCR and LPN construction?** [Part I cost and a 64-byte decision proof](hexagon.md) · [Full-trunk CPU comparison](dcr-setup.md#measured-follow-up-on-all-256-public-projections) · [Key derivation reuse](dcr-contract.md) · [Low-degree limits](dcr-basis.md).
* **What can a block buy?** A [public compiler](observable-budget.md) reasons over 64 decisions together. A [128-byte OR proof](prefix-receipt.md) checks that one registered set of signs suffices for the entire answer on both archived reranker fixtures. It can decline valid releases. A 192-byte variant admits more. The [live experiment](prefix-receipt.md#held-out-results) recorded one acceptance and one abstention on two held-out test releases. The stock trunk remains public and requires replay.
* **How much does the encrypted buyer retain?** [Compact window](phase32.md) · [Machine-word recovery theorem](phase32-lean.md). The encrypted-input experiment uses stock public projections. It does not rely on a secret adapter.
* **Can unknown future rows be prepared together?** [Future basis](future-basis.md) contrasts a positive 64-layer construction with a near-full-rank bound on the recorded stock trace.
* **Can frequency measurements be checked without fetching the signal?** [Moment openings](moment-opening.md) assume a separately pinned signal. They do not verify the replay that generated it.
* **Can a smaller proof verify faster?** [Accelerated folded readout](fold-fast.md) compares both locally accelerated verifiers on the identical synthetic 64-step problem.

## Paper and experiment register

The [conference-style survey](../../papers/syndropil/main.tex) includes five construction appendices and an [evidence register](../../papers/syndropil/experiments.csv). [Reproduction guide](../../papers/syndropil/README.md).

* [Frequency probes and gluing](../../papers/syndropil/frequency.tex) · [Live sparse localization](frequency-live.md) · [Retrial bounds](probe-lifetime.md) · [Repeated disclosure](repeated-view.md)
* [Public-weight encrypted run](window.md) · [Next window estimates](window-next.md) · [First-use preparation](first-use.md) · [Fast head](fast-head.md) · [LPN timings](lpn-cost.md) · [Mask algebra](mask-preparation.md)
* [Network placement](public-placement.md) · [Return bandwidth](return-bandwidth.md) · [Confidential head](confidential-tube.md) · [Nonlinear closure](nonlinear-closure.md)
* [Private scale link](private-scales.md) · [Exact scale arithmetic](scale-absorption.md) · [Rounding cells](rounded-cells.md) · [Logarithmic opening](log-opening.md) · [Consumer](consumer-bridge.md)
* [Folded hidden readout](private-readout-fold.md) · [Trit enrollment](trit-registration.md) · [Coded registration](registration.md) · [Prover costs](private-prover.md)

## Where can the nonlinearities run?

The [semisymbolic experiment](semisymbolic.md) eliminates static linear paths and leaves a triangular program on the client. For a restricted synthetic case this moves 64 nonlinear gates behind one linear reply. The client can see intermediate reads that the final answer does not determine. The [confidential-input analysis](confidential-input.md) prices a possible remedy. The answer depends on what the client is entitled to learn and who runs the nonlinear suffix.

## The split we can already verify

The [public-engine run](bonsai-engine.md) and [private equilibrium proof](adapter-proof.md) cover two complete 64-token continuations on a public 64-layer Bonsai 2.5 27B trunk. A new hidden sign vector controls an equilibrium reranker over the top 128 candidates. Each chosen token becomes the next input. An independently pinned verifier starts with the actual token IDs, reconstructs the public features and checks one slab receipt.

On the first fixture the reranker changed 17 top choices. The median receipt was 213,292 bytes, with 0.631 s issuance and 0.181 s proof checking after graph construction. Public replay alone still took about 15 seconds. The test releases use reproducible public signs. Their values are witness wires in the proof. No meaningful weight secrecy can be inferred for the fixtures themselves.

This split puts most parameters in the public computation. The original semisymbolic proposal puts most parameters in the remote operator. Crossing the two requires a way to connect a large hidden linear evaluation to a local nonlinear decision under the chosen disclosure policy.

## What has to cross that boundary?

| Question | Result | Main unresolved cost |
|---|---|---|
| Can the client evaluate future nonlinear gates in one round? | [Semisymbolic elimination](semisymbolic.md) places their triangular dependencies on the client. | The dependencies and gate inputs can disclose more than the answers. |
| Can we keep input and intermediate reads private? | [Encrypted projection](confidential-input.md) exercises packing and a single encrypted column. | Authenticating the release, protecting the nonlinear suffix and pricing full private evaluation. |
| Can weights be registered once? | [Hidden scalar opening](weight-openings.md) tests a fresh commitment to a model evaluation. | Connecting the scalar field to the binary proof without opening it, and amortizing the initial weight sweep. |
| Is a small private fraction cheap? | [Private adapter placement](private-split.md) finds the first private write can bring the entire suffix into the proof. | Train a narrow read-only side computation without losing utility. |
| How much can be deferred? | [Queue measurements and models](schedule.md) distinguish burst capacity from sustained throughput. [Streaming proof design](streaming-proofs.md) prices replay and layer-local batches. | Proof bandwidth and a challenge schedule compatible with bounded buffers. |
| What about sparse frontier models? | [Routing costs](../route-cost.md) and [coded private lookup](moe.md) count real sibling dimensions and explicit scenarios. | Hidden routing, membership, reads and private control flow together. No 2.4T run. |

A recurring result is that the client can provide much of the nonlinear depth only if it is allowed to see enough to run that depth. Write this interface down before training. The cost of hiding a request from the server, hiding a checkpoint from the client and proving an answer are distinct. [Assurance boundaries](assurance.md) · [Basis changes](basis-change.md) · [Published proof systems and comparisons](proof-systems.md)

## Evidence that can emerge from execution

* The [block experiments](../trajectory.md) separate wrong operators, wrong state transitions and changed decisions. [Time folding](../trajectory-frequency.md) shares a matrix application. [Separate strips](../trajectory-strips.md) preserve more checks in one scan. [Fault localization](../trajectory-locator.md) needs authenticated local residuals. [Steering](../steering-trace.md) demonstrates that trajectories can change despite identical tokens.
* [Decision interfaces](../trajectory-quotients.md) determine what we can forget. [Head radii](../trajectory-tube.md) measure how robust 72 actual decisions are. The [joint score-band reduction](../trajectory-fold.md) reduces arithmetic messages for a whole answer. The [eight-token hidden proof](../trajectory-sealed.md) tests causal feedback.
* [Lossless dynamics](../signal-machine.md) replace per-gate equalities by local inequalities plus one endpoint comparison. The [hidden circuit](../lossless-proof.md) currently costs more than direct absolute values. [Causal convolution](../causal-convolution.md) makes cross-token terms part of the model. [Topology](../tellegen-audit.md) checks connections subject to additional algebraic constraints.
* [The variational formulation](../global-minimum.md) gives a known minimum or a bound on distance to the reference. [ProximalBudget.lean](../ProximalBudget.lean) checks local bounds for proximal and reflected gates. [Backward bounds](directional.md) target unresolved rivals. [Weighted energy](head-flux.md) follows relevant heads. [Sampling](sampling.md) distinguishes an agreed random tape from a probability law.
* [Equilibrium certificates](../equilibrium-gap.md) avoid proving an entire solver. [The actual slab comparison](../equilibrium-slab.md) prices that benefit. [Slow feedback](equilibrium-design.md) reuses a residual on a constrained input family. It failed on every changed context in a separate character benchmark. [Readout training](training.md) improved coverage for the same greedy function, with a cost to distribution quality. [Attention dynamics](attention-dynamics.md) identifies a projected memory check and the limits of the biological analogy.

## Review decisions

The independent reviews prompted three tests. The history harness enumerates every layer against its own fixed prefix instead of inferring local faults from downstream changes. The verifier reconstructs its own features instead of accepting an unauthenticated table with valid proofs. The three-tick [circuit test](../../../panzk/crates/panzk-voleith/examples/sealed_decision/bonsai.rs) holds the job and input fixed and changes only the rank claim. The radius-one case is accepted by the adaptive bound and rejected at a fixed four-tick penalty. The promise is the unique equilibrium decision. A proof need not recover a particular iterate or the provider's physical execution.

A shared challenge across many matrices does not give a product of individual error probabilities. For a fixed bad table, acceptance of every required equality implies acceptance of the first bad one, so a single worst-case bound survives. Rank amplification needs the joint rank certificate in [TrajectoryProbe.lean](../../../hfhss/lean/Hfhss/TrajectoryProbe.lean). [TrajectoryMargin.lean](../../../hfhss/lean/Hfhss/TrajectoryMargin.lean) makes the hypotheses on interaction and per-cell bounds explicit.

## Native execution, enrollment and evidence

The two historical wins refer to different workloads. The 49.3% reduction
in live buyer arithmetic was observed on a 27B BSGS trajectory. The
1.95× speed ratio compared two different private readout proofs with
a script driving a Rust arithmetic helper. Neither figure measures the
CPU or GPU runtime of the paid 2B endpoint.

### Packed R1 service

The [node buyer](../../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs)
takes the same path as private_step and its cached batch registration.
For a single-slot DRGSKT04 file it keeps scale vectors, connection and
manifest metadata, and the authenticated entry digest between projections.
Registration still checks the record. At projection time it loads one
record through the retained authenticated index and holds it across all
slices and limbs. Registration and later use each cost a file pass.
Recovery may add another pass. No claim of lower latency follows.
Resident registration without a file, a rotating sketch bank, and the
low-level caller-owned query API retain separate lifetimes.

[PackedWindow.lean](../../../hfhss/lean/Hfhss/PackedWindow.lean) relates
indexed and resident verifier outputs and session updates in order. It
includes accepted prefixes across a restart and the single-use external
projection witness. The model assumes a binding authenticated table,
the same deterministic query operation and coins, exclusive ownership
and successful durable retirement without rollback. A restored old file
can violate the last premise. The Rust buyer checks the device and inode
before writing retirement, syncs the burned body and closes that connection.
It assumes the caller holds the cache lease. This is not a verified storage
system or settlement proof.

The small-ring Cargo test `r1_indexed_window_carries_four_complete_groups`
runs both cold and memoized registrations through 96 exact projections,
checks the signed stream receipt and payment witness handoff for each
and completes four ordered groups. A separate two-row projection uses
two independently encrypted queries with a single projection read. The
[registered-model test](../../../dreggference/crates/dreggference-node/src/dpw_packed_gpu/model_window_test.rs)
pins the 2B checkpoint, prepares fresh buyer material and runs a CPU
loopback peer with the deployed Everyday80 geometry. The peer and
buyer are in one test process. No funds move.

On Persvati, the registered 429,183,456-byte checkpoint produced the
continuation 11751 → 13. Every one of 96 encrypted trunk projections
matched independent clear arithmetic bit for bit. All four groups
finished with 24 verified records each. The test walked all authenticated
records and measured the following sizes from the decoded arrays.

| Verification data in bytes | All resident | Indexed single projection |
|---|---:|---:|
| Decoded mask and probe arrays | 48,267,264 | 688,128 maximum |
| Scales | 2,285,568 | 2,285,568 |
| Additional per-group digest copies | 0 | 3,072 |
| **Counted payload** | **50,552,832** | **2,976,768** |

This is **94.1% less counted payload**. The comparator sums the same
96 records as the old retention policy. This is not an RSS comparison.
The encoded file remains 43,786,990 bytes. Both columns exclude the
common index, decode scratch, capacities, session state, page cache and
model. In particular the encoded buffer, flattened residues and decoded
vectors can overlap. The test process containing both roles peaked at
4,670,300 KiB. The CPU cache build took 184.24 s. A separate warm
read/decode/drop pass over the 96 records took 174 ms. Memoized
registration took 3.90 s. The instrumented CPU continuation, including
worker preparation, signatures and every clear comparison, took 343.90 s.
These are one-host measurements, with no timed GPU service comparison.

### Compact BSGS backend

[CompactEpoch](../../../dreggference/crates/dreggference-node/src/bonsai_engine/compact_epoch.rs)
implements BonsaiProjectionBackend using the existing
[compact window](../../../hfhss/crates/dark-pouw/src/stream_reinspire/window_client.rs)
and [Phase32](../../../hfhss/lean/Hfhss/Phase32.lean) arithmetic.
The caller supplies the trusted enrollment, durable single-use record
loader and response transport. The complete-trunk constructor checks
every tensor in order. This is an opt-in backend with a local head.
It does not change the paid R1 wire protocol. Cargo checked two
registered tensors over prefill and decode and separately checked the
256-matrix 27B geometry. A nine-position plan uses 9,953,280 samples
per key on two keys and 35,094,528 output cells. The [27B measurement](phase32.md)
used the earlier experiment driver, which remains the source of the
172,177,408-byte post-prefill figure.

### Public verification of hidden effective rows

[The native readout crate module](../../../hfhss/crates/dark-pouw/src/folded_readout.rs)
now checks compressed Ristretto openings and the affine bit proof using
cached public bases and variable-time multiscalar multiplication on public
data. The Rust issuer is test-only and uses public deterministic coins.
The application independently pins the release, graph, job and public
inputs. The native registration API checks that the committed effective
entries have signed representatives in [−255,255] by encoding a difference
of two unsigned bytes. It checks the actual linear operator, without
certifying a trit-times-shared-scale decomposition. A model identifier
alone cannot substitute for that range proof.

[FoldedReadout.lean](../../../hfhss/lean/Hfhss/FoldedReadout.lean)
checks the exact floor-by-256 decision, smallest-index tie convention,
field lifting, coefficient expansion, causal uniqueness and the two-stage
registration/decision implication. For fixed extracted false relations
the bad fraction over independent uniform row and column challenges is
at most (2p−1)/p². The proof does not establish extraction, generator
independence, Fiat–Shamir security, adaptive zero knowledge, or that
the Rust implementation refines Lean. [PrefixProduct.lean](../../../hfhss/lean/Hfhss/PrefixProduct.lean)
checks the distinct degree-two prefix membership construction and the
disclosure boundary for richer public queries. The corresponding prefix
protocol remains experimental.

On Persvati the native test `registered_prefix_64_5120` enrolled three
synthetic 5,120-wide rows with a 2,400-byte proof. Issuance took 35.29 s
and verification 7.59 s. The test dropped the one-time enrollment cache
and verified two distinct 64-decision jobs against the same registration,
389 and 166 ms for 2,080 proof bytes each. These figures exclude public
inputs, the pinned commitments and any trunk reconstruction. The original
[fold comparison](fold-fast.md) measured 230.70 vs 449.58 ms on another
machine and compared proof formats. The native direct-sum control instead
changes the arithmetic for the same proof. No claim about a production
private-weight 27B service follows from either.

### Reproduce from the workspace

```sh
(cd hfhss/lean && LEAN_NUM_THREADS=2 lake build Hfhss.PackedWindow Hfhss.FoldedReadout Hfhss.PrefixProduct Hfhss.Phase32)
cargo test --locked -p dark-pouw --lib -- folded_readout stream_reinspire::window_client stream_reinspire::phase32 --test-threads=1
cargo test --locked -p dark-pouw --lib -- --ignored --exact folded_readout::prover::registered_prefix_64_5120 --nocapture
cargo test --locked -p dreggference-node --lib -- dpw_packed_gpu:: compact_epoch:: --test-threads=1
DREGG_R1_MODEL="$model" cargo test --locked -p dreggference-node --lib -- --ignored --exact dpw_packed_gpu::tests::registered_model::registered_r1_window --nocapture
```

Keep the workspace resource wrapper on build hosts. The CPU test runs
used package-specific opt-level 1 and debug 0 for the two changed crates
over the warm workspace target. The registered-model test needs the
registered 429,183,456-byte GGUF and a private writable temporary directory.

The scripts under epoch27 remain experiments, fixture generators, reports
and benchmark drivers. In particular window.rs and fresh_window.rs record
the historical BSGS workload, fold_fast.py and its helper compare the old
readout variants, and the dictionary, frequency and DCR scripts are
research controls. None is a runtime dependency of these native verifiers.
The survey and its deposited source remain unchanged.
