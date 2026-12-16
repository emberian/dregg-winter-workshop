# Verifying 64 choices of a private equilibrium reranker

[Public engine](bonsai-engine.md) · [Proof circuit](../../../panzk/crates/panzk-voleith/examples/sealed_decision/bonsai.rs) · [Residual implementation](../../../panzk/crates/panzk-voleith/examples/sealed_decision/equilibrium.rs) · [Lean](../../../hfhss/lean/Hfhss/EquilibriumWinner.lean) · [Measurements](adapter-proof.json)

A public 27B model generated candidate lists for a private 128-sign decision rule. Two fixed test releases completed 64 causal decisions each. The private rule chose a different token from the top public candidate on 17 and 14 of those positions respectively. The language quality of these untrained rules is unknown. All positions use their actual earlier decisions.

**The proof covers the reranker.** The buyer performs a full independent replay of the public model on the claimed answer. The public model, prompt, graph and ranking semantics are fixed. The job has a buyer nonce and an independently authenticated release digest. The provider sees the input, carries the private signs and knows the proof witness. The production of the public features and verification of the receipt can run on different machines under the buyer's control. Never accept the provider's feature file as the buyer's reconstruction.

## What is bound

The public engine uses the exact [schedule and feature rule](bonsai-engine.md). It creates one 644-byte record per decision containing the signed inputs u, the ordered public candidate IDs and the claimed ID. The secret signs are shared by rank over all 64 steps. The proof uses the application-specific graph plus the [salted registration](../sealed-decision.md) and bit constraints restricting every trit to a sign. The hash and every application use the same sign wires in a group. Separate groups bind the same release digest. Assume correct device-independent evaluation of the specified public model and a binding registered release.

For each group, the checker hashes a domain, model identifier, prompt, pin, nonce, fixed lengths and **all** public rows in order. It binds the group number to that digest. Thus even the one-draw and eight-draw comparisons here wait for the complete answer. They measure amortization, with no early finality claim. A fresh prompt or sampling policy would need a new contract and appropriate public reconstruction.

The checked equilibrium v satisfies 2v = G(v). For the proposed unsigned 15-bit vector y, the circuit verifies r = 2y − G(y) in the signed range [−2,1]. It computes R = max |rᵢ| from the two-bit residual codes and requires a strict gap greater than 2R between first and second place. Because G is nonexpansive in the maximum norm,

    2‖y−v‖∞ ≤ R + ‖G(y)−G(v)‖∞ ≤ R + ‖y−v‖∞.

The winner is forced without checking how y was obtained. The reference equilibrium is unique by contraction. At a solution, choosing the active branch at each coordinate leaves an invertible rational linear system, since the iteration matrix has infinity norm at most one half. A common denominator therefore suffices. [EquilibriumWinner.lean](../../../hfhss/lean/Hfhss/EquilibriumWinner.lean) checks the distance bound, uniqueness, winner, adaptive radius and word bounds given a rational fixed point, signs and a runner-up bound. It includes an equality-at-threshold tie. Existence, circuit compilation, the backend's cryptographic properties and the public model implementation are separate obligations.

Proofs use the Standard128 slab profile. The verifier derives each claimed winning rank from the chosen ID and its own ordered shortlist. The strict rank winner binds the next public input by induction on the prefix. The last token is checked as a claim, never consumed as an input.

## Measurements

Column medians of three complete 64-decision jobs per seed on an Apple M2 Max with two workers. Issuance includes candidate reconstruction, witness evaluation and proof encoding. Verification includes parsing the receipts and rebuilding the instances. These columns exclude process startup, graph construction and public inference. The bytes include a four-byte length per proof. Encoded lengths vary with proof randomness.

| Seed | Draws per proof | Rows per proof | Total bytes | Issue s | Verify s |
|---|---:|---:|---:|---:|---:|
| v1 | 1 | 42,709 | 4,876,448 | 2.584 | 0.437 |
| v1 | 8 | 175,912 | 1,087,584 | 0.594 | 0.110 |
| v1 | 64 | 1,241,536 | 213,292 | 0.631 | 0.181 |
| v2 | 1 | 42,709 | 4,879,360 | 2.574 | 0.436 |
| v2 | 8 | 175,912 | 1,087,280 | 0.596 | 0.110 |
| v2 | 64 | 1,241,536 | 213,236 | 0.517 | 0.175 |

The 64-draw graph saves the most bandwidth. The eight-draw grouping verified fastest on this configuration. For v1, median graph construction added 207 ms on the 64-draw prover and 200 ms on its verifier, with full measured process times in the JSON. The [eight-step solver experiment](../equilibrium-slab.md#eight-causal-decisions-under-one-release) separately compares proving each iteration with checking one residual.

A separate Mac-issued v1 receipt of 214,076 bytes verified on Linux via [verify.py](../../../scripts/epoch27/syndropil/verify.py). That command hashed the pinned GGUF, performed the 64-layer public replay from the 256-byte answer, and ran a separately built Linux verifier. Wall time was 28.19 s including model hash, loading and packing. Public replay took 14.65 s. Building the proof graph took 185 ms and checking the proof took 173 ms. The fast producer alone took 22.44 s after loading and packing on the same Ryzen. The replay and proof machines were not benchmarked as one concurrent service.

Both the generation-only and independent replay modes reproduced the original 41,216 public feature bytes without retaining full diagnostic copies of all hidden layers and logits. The live model, 6.29 GB packed copy, inference state and ordinary working buffers remain. Peak process RSS for the generation-only run was 12,909,696 KiB. This is a laptop or server experiment.

The [paired harness](../../../scripts/epoch27/syndropil/adapter_check.py) rejected all ten controls per seed, including a different last ID inside the real shortlist, a wrong pin, a different job, edited features, reordered and missing groups and malformed lengths. These tests establish behavior on the tested statements only. There is no claim of a full hidden 27B proof, confidential prompts, adaptive multi-query privacy, private training data protection or weight custody. The seeds are deliberately reproducible. A real release must keep the signs and salt private and authenticate the pin independently. Proofs can reveal the public decisions and whether the provider managed to certify them.

## Reproduce

Build the [engine](../trajectory-replay.md#reproduction) and [proof CLI](../equilibrium-slab.md#reproduce). Obtain independent provider and buyer files by following the [engine run](bonsai-engine.md#reproduction). Run this from the repository root.

```bash
for seed in 1 2; do
  python3 -B scripts/epoch27/syndropil/adapter_check.py --seed "$seed" \
    "$private/provider-$seed" "$private/buyer-$seed"
done
```

To check one receipt, use the following with a fresh private directory, the same v1 answer and the locally trusted binaries. The sign bytes and salt are registration and issuer inputs only. Here a local test generates both the enrolled pin and the client nonce.

```bash
umask 077
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
checker="$PWD/target/release/examples/sealed_decision"
python3 - "$private" <<'PY'
from hashlib import sha256
from pathlib import Path
import os,sys
d = Path(sys.argv[1])
with (d/'secret').open('xb') as f:
    f.write(bytes(sha256(f'syndropil-v1-{i}'.encode()).digest()[0]&1 for i in range(128))+os.urandom(16))
with (d/'nonce').open('xb') as f:
    f.write(os.urandom(32))
PY
pin=$("$checker" --bonsai-equilibrium register < "$private/secret")
"$checker" --bonsai-equilibrium issue 64 "$private/provider-1" "$private/nonce" \
  "$pin" "$private/receipt" < "$private/secret"
SWARM_MEM_MAX=19G RAYON_NUM_THREADS=6 swarm-build taskset -c 0-5 python3 -B \
  scripts/epoch27/syndropil/verify.py "$model" "$private/check" "$checker" \
  "$private/ids-1" "$private/receipt" "$private/nonce" "$pin"
```

The provider can use `--produce` in place of `--adapter` for a single generation pass. The verifying wrapper is the entry point when the buyer receives just IDs and a receipt. Its engine and proof checker must be trusted local binaries with the expected model file held stable during the command.
