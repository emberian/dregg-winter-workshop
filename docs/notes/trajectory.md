# What an answer block buys an auditor

[Signal-based architecture](signal-machine.md) · [Lean](../../hfhss/lean/Hfhss/TrajectoryProbe.lean) · [Whole-model replay](trajectory-replay.md) · [Co-design log](decision-research.md)

A returned prefix is a set of distinct inputs to the same operator **and** a chain of obligations. A weight substitution can produce independent discrepancies across those inputs. A bad cache handoff can break the chain even when both chunks pass separately. We tested the two effects on the [public 64-layer Bonsai 2.5 27B](whole-bonsai.md).

## One wrong state, five more right tokens

[Executable](../../scripts/epoch27/trajectory_seam.rs) · [Counts and times by layer](trajectory-seam.json)

Use two seven-ID prompts differing only at index 2, with ID 21388 in A and 13159 in B. We selected the pair for a common prefix after trying four substitutions. In each case the first call consumed the prompt and three generated IDs. The two runs produced the same four decisions. Their position counters were both ten. Their recurrent and attention states differed. Feed their common last decision and the following five common IDs into a second call.

| State used at the cut | Six decisions | Logit words different from A | Layers failing a history check |
|---|---|---:|---:|
| A after A | 1156, 369, 9859, 728, 310, 7276 | 0 | 0 |
| B after B | 1156, 369, 9859, 728, 310, 328 | 1,489,920 | 0 |
| B after A | 1156, 369, 9859, 728, 310, 328 | 1,489,920 | 64 |
| B only at layer 37 after A | 1156, 369, 9859, 728, 310, 7276 | 1,489,911 | 1 |

All four histories are greedy up through the inputs to the last draw. **The last output is never fed back.** Replaying the second chunk from the supplied B state reproduced all of its layer boundaries, logits and final state. A checker accepting that starting state would have missed the cross. Both the honest B trace and the crossed trace give the same suffix outputs. The prompt determines which is valid.

The single-layer case uses B's prefix to rebuild just the cache of layer 37. Every other layer uses its A cache and the actual input from the preceding layer. All six outputs differed at 27 successive layer boundaries. Only layer 37 had an invalid transition on its own supplied input stream. Later layers had honestly propagated the change. The unchanged token IDs make it impossible to distinguish this trace from A using IDs alone.

## What the layer check authenticates

Fix the request, checkpoint, schedule, ordered IDs and 65 ordered BLAKE3 digests of complete two-part hidden streams before selecting a layer. These digests take 2,080 bytes. The fixture constructs the vector locally, verifies the input embedding and checks every greedy choice by applying the head to the final stream. For layer i, obtain one 16 × 5,120 binary32 input stream (327,680 bytes), check it against digest i and run **only that layer**, from position zero through both parts. Compare the resulting digest with i+1. The final stream for checking the head is an additional opening. The experiment exhausts all possible single-layer challenges, with all data local. It has no network transport or remote authentication mechanism. In a deployment, fix the vector or its root under the [request binding](linkage.md) before a fresh challenge. Treat refusal or a bad opening as failure to provide the required evidence.

For a fixed trace with b independently invalid layer transitions among 64, sampling k distinct whole layers catches at least one with probability

    1 − choose(64−b,k) / choose(64,k).

On this full cache cross any layer worked. On the single-layer cross even eight distinct checks give only 1/8. Counting the 27 changed outputs as 27 invalid transitions would be wrong. Each layer's six local mismatches are also correlated. Repeating a check on more time positions cannot repair a layer omission.

One six-thread run on the shared Ryzen host gave a median **54.1 ms** per crossed layer, including opening hash, fresh cache, projection computation and output hash. All 64 checks summed to 3.02 s. The timers exclude packing, terminal head, generating the record and transport. This is an open-weight check with activation access. The shared state should be an internal wire or a hiding commitment in a private proof. Disclosing these raw streams or their per-layer failure pattern would change the privacy contract.

## What a repeated operator reveals

Write E = Y − XW for the fixed matrix of pre-rounding errors with one row per position. Draw a uniform output vector v after the commitment and check **every** coordinate of Ev = 0. The exact miss probability in a prime field is p to the power −rank(E). The rank concerns distinct constraints on v. One physical change can generate many independent constraints.

* In the [precision experiment](trajectory-precision.md) we removed the low bit of each group scale **on the original inputs** of all 256 trunk matrices. After 64 draws, 255 had time rank 64 in M31. The first had rank 48, matching its distinct input IDs. Changing a single output column instead gave rank one throughout. These are measured algebraic ranks on one trace. They give no empirical security bits or reduced-model quality estimate.
* [Four separate strips of the head](trajectory-strips.md) used the same weight traversal as one combined check. The 24-draw medians were 316 and 330 ms, within run variation. Four independent full probes cost 1,234 ms. A real row exchange changed two winners while preserving the sum. Every strip caught it. A single-coordinate change gets only one strip. Preserve enough independent probes for that case.
* [Steering](steering-trace.md) made almost every logit change without changing any winner. A compensated intervention changed a winner while leaving almost zero signed average displacement. [Related work](trajectory-literature.md) motivates targeted diagnostic tests. Statistical plausibility provides no acceptance rule for execution.
* [Lean](../../hfhss/lean/Hfhss/TrajectoryProbe.lean) proves the row bound using a right inverse of selected rows. A spanning witness gives equality. Shared challenges across layers require a **joint** certificate. No sum of per-layer ranks is assumed. The numerical ranks were computed by elimination and have no kernel-checked certificates here.

The choice of reduction matters. Compressing the time axis too early to one random scalar test uᵀEv = 0 gives probability 1/p + (1−1/p)p^(−rank(E)) of missing a fixed error. Even very high rank hits a floor of 1/p. A fixed u permits exact cancellation. Better to preserve the output of every time check through the projection. If scalar communication is essential, a later independent fold over a larger extension K adds at most 1/|K| conditional on a nonzero residual array, assuming the array and its evaluation are bound first. Such a fold cannot establish that the inputs were authentic.

## Other parts of the construction

[The block head reduction](trajectory-fold.md) binds different candidate IDs to different rows of a single sumcheck. It reduces arithmetic messages, with no meaningful CPU speedup. [An eight-output hidden proof](trajectory-sealed.md) checks the actual token feedback in a tiny synthetic network. [Exact full replay](trajectory-replay.md) measures the speed from knowing the next inputs on a real 27B model. [Hidden routing](route-cost.md) prices a scan of the active union or a fixed schedule at larger scale. These are separate experiments.

For continuations the strongest design is to identify every producer and consumer of the same wire, including cache writes and delayed reads, inside one argument. Use the same hidden operator on the whole time axis. For every routed call preserve the original time and route slot even after grouping by expert. Include transition selection, nonlinear rounding and the sampling rule. An existing-model proof still needs these operations linked at scale. Open questions are whether a lossless design can reduce the amount of private state that needs proving, and whether any savings survive the cost of learning the intended function.

## Reproduce the history check

Follow the [packed replay instructions](trajectory-replay.md#reproduction) with the current node library exposing `BonsaiLayerReplay` and its matching model library. Our history run used the same rebuilt node as the [linkage test](linkage.md), SHA-256 `0b96f4ab9b283092f39283791aff85dd4fe1edbae5e030deb2abad3e3dbb131c`, and model library `1871b078f9cf2a4cf6dde452840af68f731165c4f0e693ab53abf899cc26e813`. The earlier replay rlib lacks this interface.

```bash
export SWARM_MEM_MAX=19G RAYON_NUM_THREADS=6
swarm-build taskset -c 0-5 rustc +1.99.1 -O -C strip=debuginfo --edition=2021 \
  --cfg history -L dependency="$deps" -L dependency="$(dirname "$node")" \
  --extern dreggference_node="$node" --extern bonsai_model="$bonsai" \
  --extern dark_3pc_core="$core" --extern blake3="$blake" \
  scripts/epoch27/trajectory_replay.rs -o "$private/seams"
swarm-build taskset -c 0-5 "$private/seams" "$model" 10 --seam
```
