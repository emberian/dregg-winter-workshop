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
