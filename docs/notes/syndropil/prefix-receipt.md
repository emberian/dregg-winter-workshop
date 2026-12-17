# Proving a whole answer from a disjunction of sign prefixes

The verifier starts with independently reconstructed public Bonsai 27B features. Across 64 draws it derives a small set of **sufficient conditions on one fixed set of weights**. A provider then proves that the enrolled private reranker satisfies one of those conditions. The receipt contains neither the signs nor a branch index.

This is the 128-sign equilibrium adapter, a modification of the public model. Its state across draws is just the static signs and the emitted tokens. A proof of this form would need a different argument if hidden state crossed the boundary. The two test releases use reproducible signs. Treat the timings as prototype measurements.

## What ran

[Executable](../../../scripts/epoch27/syndropil/prefix_receipt.py) · [Numerical argument](observable-budget.md) · [Earlier slab receipt](adapter-proof.md)

One Mac run used the two independent pairs of 41,216-byte generation and verifier feature archives, with the verifier files checked against their recorded SHA-256 pins. All 128 decisions matched. The prover and verifier independently constructed the allowed cases. Each timing is the median of nine trials after one warm-up. It includes the public search, excludes the model replay, and uses a fresh job nonce per trial.

| 64 draws | Sufficient prefix lengths | Receipt | Issue | Verify | Compatible assignments covered |
|---|---|---:|---:|---:|---:|
| v1 | 8, 9 | 128 B | 12.93 ms | 12.65 ms | 12/13 |
| v2 | 13, 14 | 128 B | 17.94 ms | 18.16 ms | 524,288/614,519 |
| v1 with refinement | 8, 9, 11 | 192 B | — | — | 100% |
| v2 with refinement | 13, 14, 15 | 192 B | — | — | 1,835,008/1,843,557 |

The denominator counts **all sign assignments producing that fixed answer under the finite solver**, including its refusal rule. It comes from an independent [decision diagram calculation](../../../scripts/epoch27/syndropil/observable_budget.py). It is unrelated to the fraction of future prompts that would be certifiable. The last two rows were exercised on additional enrolled releases for which the 128-byte method returns no proof. A fixed public policy chooses the refinement regime. Selecting between them based on a secret could reveal information.

These are per-answer proof bytes. The 256-byte answer, a 32-byte job nonce, an authenticated model identifier, public reconstruction, and registration are separate. One-time enrollment sends 4,096 bytes of commitments plus 16,384 bytes of bit proofs. Its check took 27–28 ms. Each verifier can cache the checked commitments. The registration and arithmetic differ from the 213 kB slab demonstration, which had a salted hash registration and checked residual witnesses. A direct speed ratio would conflate those changes. The earlier full public replay alone took about 15 seconds.

## Public compilation

For each proposed answer replay all 64 draws on the actual preceding IDs. Check that an ID is present exactly once among the 128 candidates and obtain its rank. Search sign prefixes jointly. Use endpoint comparisons to propose prefixes, with at most 256 search nodes and depth 32. Incorrect pruning can lose coverage. It cannot suffice for acceptance because the verifier checks every retained prefix against **every** decision again.

For that check enclose 15 floored synchronous updates from zero. A four-tick margin covers the proven residual range. A second sufficient test checks a forced state with vanishing residual. Optionally enumerate the live suffix when at most four signs can still affect a row. A coordinate with zero cap is identically zero, and a sign multiplying a zero successor has no effect. Require every enumerated continuation to pass the actual finite rule. The public table and search determine the disjunction without seeing a private sign. Exhaustion or lack of a suitable prefix means abstention. The native circuit and the compiler remain separate implementations.

## Binding the disjunction

The protocol uses [Cramer, Damgård and Schoenmakers' partial knowledge construction](https://link.springer.com/chapter/10.1007/3-540-48658-5_19) with Schnorr equations over Ristretto. The verifier authenticates the registration pin independently, checks a proof that every commitment Cᵢ = bᵢG + rᵢH contains a bit, and derives for each sufficient prefix p of length k the public point

    Yₚ = Σ_{i<k} 2ⁱ Cᵢ − integer(p) G.

Bit i contributes 2ⁱ for a positive sign. Under binding, knowledge of a discrete logarithm of Yₚ to H certifies that prefix. Two distinct bit strings of length k cannot have equal encodings modulo the group order since k ≤ 32. The one-time bit checks are essential. A single aggregate of unrestricted scalars would not enforce individual bits.

The prover forms a Schnorr OR proof across the public list. For each case the verifier reconstructs the announcement zH − cY. The challenges must sum to a hash over all announcements, all points and a context binding the job, registration, model, prompt, complete feature digest, ordered answer, policy and prefixes. The verifier receives two scalars per branch. It learns the public predicate and acceptance, which already constrain the sign vector. This experiment does not establish adaptive zero knowledge, computational soundness under composition, or side-channel privacy. Python branches on private data. A refusal can distinguish otherwise equivalent releases. The test binds a **new** registration and cannot be applied retroactively to the earlier hash pin.

## Reproduce

Run from the workshop with Python 3.10+ and libsodium. The default uses the numerical subset, with its own statement domain. Full mode takes independent files from the [generation and public replay](bonsai-engine.md) runs. A real verifier must produce its own features from the pinned trunk and claimed tokens.

```sh
python3 -B scripts/epoch27/syndropil/observable_budget.py
python3 -B scripts/epoch27/syndropil/prefix_receipt.py
python3 -B scripts/epoch27/syndropil/prefix_receipt.py --features \
  "$producer1" "$buyer1" "$producer2" "$buyer2"
```

The tests cover both branches with separate registrations, an answer-compatible release requiring refinement, a release outside the cover, altered job, answer order and final ID, changed feature digest, bad registration, scalar encoding, framing and cross-policy substitution.

## Checking the numerical implication

[FiniteReranker.lean](../../../hfhss/lean/Hfhss/FiniteReranker.lean) formalizes
the 15 integer iterations, the two-bit residual bound and the enclosure
induction. Given an interval at each time, check the image of its
two endpoints for every allowed sign. The verifier can enclose the omitted
coordinates with static caps. The lemma `allCompletions` concludes that
every allowed completion clears the literal solver's refusal test if the
lower winner exceeds every upper rival by more than four. This lemma
does not require assuming that an exact rational equilibrium exists.
The separate `winner15` gives agreement with such a solution if supplied.

[The premise check](../../../scripts/epoch27/syndropil/check_prefix_tubes.py)
expands the compact caps into full enclosures and checks all 128 coordinates
and 15 updates for all six public cases, including the last-to-first edge.
Of 384 case-by-draw checks, 379 have four ticks of clearance plus a strict
lead. Three use exact zero residual. Two require the bounded enumeration
in the 192-byte method. The tests connect these formulas to the fixtures.
They are not a source-level proof of either implementation or its registration.

```sh
(cd hfhss/lean && LEAN_NUM_THREADS=2 lake build Hfhss.FiniteReranker)
python3 -B scripts/epoch27/syndropil/check_prefix_tubes.py
```

## From archived features to live replay

An independent review identified a limitation of the first experiment.
It selected a registration after the feature archives already existed.
The [live harness](../../../scripts/epoch27/syndropil/prefix_live.py)
now builds the release and freezes its pin in the verifier before running
the serial generator. The verifier checks the 27B model digest, starts a
separate public replay process and passes it only the 64 chosen token IDs.
Proof checks use the replayed features. The harness subsequently compares
the two feature files for equality. Replacing a sign outside every queried
prefix produces a second valid registration compatible with the answer.
The proof under the new registration fails against the original pin and
vice versa. The job and policy also have to match. This is a locally
trusted enrollment experiment. Authentication of a remote publisher
and provenance of a physical execution remain separate.

### Why the first compiler declined two valid answers

On the first four live releases the unrefined search succeeded on v1 and
v2. It stopped short on v3 and v4. The smallest winning gaps were **527**
and **3,073** ticks, both above four. The continuous endpoint test had
already accepted the prefixes of length six and two respectively. That
test kept the correlation between rival scores. The independent rounded
enclosures were wider, and the compiler discarded each incomplete
certificate instead of exploring its children. The search visited just
103 and 39 nodes of its 256-node budget. Both failures came from the
stopping rule.

The revised policy subdivides each unresolved terminal prefix by up to
two more signs. A successful check of one row continues to hold in both
children. When both children certify every completion, merge them back
into the parent. The listed prefixes are disjoint. For a length k case,
exactly 2^(128−k) strings lie underneath. Retaining the two shortest
therefore maximizes the number of covered strings among any two cases on
this list. Public traversal order resolves ties. This objective assumes
uniform weighting of sign assignments. It gives no guarantee on prompts.
The client and provider choose the search policy in advance and include
it in the proof context. Publishing an uncapped fallback selected by a
private sign would change the disclosure policy.

On the captured inputs from v1 through v4 the revised capped method
issued four 128-byte proofs. The uncapped version would cost 192, 256,
1,344 and 576 bytes respectively. These four releases informed the rule.
Only v5 and v6 were reserved for subsequent testing. They use the same
prompt. Every seed is reproducible and every sign vector is untrained.

### Reproduction

Use the [portable engine](bonsai-engine.md#reproduction), Python 3.11+
and libsodium. The second command sets public subdivision depth two and
retains at most two cases. The diagnostic records also compare the
uncapped and initial policies. These comparisons stay in the local
experimental log.

```sh
export SWARM_MEM_MAX=21G RAYON_NUM_THREADS=6
swarm-build taskset -c 0-5 python3 -B scripts/epoch27/syndropil/prefix_live.py "$engine" "$model" 1 2 3 4
swarm-build taskset -c 0-5 python3 -B scripts/epoch27/syndropil/prefix_live.py "$engine" "$model" 3 4 5 6 --depth 2 --cap 2
```

## Held-out results

[Run data](prefix-live.json) report a 20,480-byte fresh enrollment for each
run and 256 answer bytes, separate from the receipt. The two new releases
produced **one success and one abstention**. Here, a dash indicates a
generated answer whose private proof was unavailable. It cannot be accepted.

| Sign seed | Minimum gap | Ranks other than zero | Original | Two extra levels, no case cap | Two levels, at most two cases | Public replay process |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 527 | 29 | — | 1,344 B | 128 B | 32.72 s |
| 4 | 3,073 | 0 | — | 576 B | 128 B | 34.85 s |
| 5 | 101 | 24 | — | — | — | 33.24 s |
| 6 | 4,929 | 0 | — | 576 B | 128 B | 38.26 s |

The new search reproduced the feature digests of v3 and v4 from fresh
enrollments. Seed 5 failed even without the two-case limit. Seed 6
produced the **same public feature and answer digest as seed 4**, despite
a different enrolled vector. That is a useful example of observational
equivalence and a poor basis for generalizing the success rate. All runs
used the coffee prompt. The revised experiments ran two processes in
parallel on disjoint sets of six CPUs on the same host. Process times
include loading and packing. The 128-byte checks took 82, 36 and 36 ms
on v3, v4 and v6. The failed v5 attempt spent 5 ms checking for a proof.
The 64-token public replay dominates.

A review raised a concern about disabling refinement. The finite test
runs unconditionally in `covers`. The optional refinement flag enables
bounded literal enumeration only after that test fails. The prefix-only
v3 and v4 abstentions are regression cases for the distinction. The
case cap also introduces a separate selection effect even among valid
certificates. No conclusion about completeness follows from an accepted
proof. The estimates should be revisited on independently varied prompts
and trained parameters before treating them as typical.
