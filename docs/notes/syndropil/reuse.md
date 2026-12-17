# Is a precomputed decision dictionary worth keeping?

The question is whether one registration serves new prompts well enough
to justify a table. [Earlier results](hexagon.md) used two fixed answers
and chose depths after seeing the fixtures. Here we held one 128-sign
release, one dictionary and one public policy fixed across prompts. The
private reranker is intentionally untrained. The workload measures
certification, not quality or protection of the public 27B trunk.

## Result

**Keep direct proofs as the reference.** All four 64-token answers were
different. All generated successfully and every independent replay
matched. The large dictionary bought 64 bytes on each of two accepted
requests relative to the two-case proof, without improving coverage on
this sample. The broader direct proof certified a third request. The
failure of every method on the fourth request was a compiler abstention,
not an incorrect model output.

[Public timing records](reuse.jsonl) · [Accounting check](../../../scripts/epoch27/syndropil/reuse_report.py)

| Prompt | Public cases / depth ≤14 | One | Two | All | Table | Replay process |
|---|---:|---:|---:|---:|---:|---:|
| Small boat | 3 / 3 | — | 128 B | 192 B | 64 B | 46.37 s |
| Three colors | 37 / 9 | — | — | 2,368 B | — | 49.60 s |
| Open book | 5 / 4 | — | 128 B | 320 B | 64 B | 47.04 s |
| Blue sky | 0 / 0 | — | — | — | — | 47.10 s |

A dash means no receipt. It establishes neither a false answer nor
failure of the underlying 15-step generation. For colors the actual
prefix was outside all nine short cases. For sky even the full bounded
search produced no eligible case of any length. Failure to find one
does not prove none exists. Four prompts from one model and sign vector
are a falsification test. They cannot estimate a population acceptance rate.

Every proof in the table excludes the 256-byte answer and the one-time
20,480-byte sign enrollment. The dictionary additionally cost 2,621,568
bytes, 10.92 s to issue and 7.17 s to check. Compare against a
hypothetical direct OR over exactly the same depth-eligible cases,
including the same abstentions. At 64 bytes per case the two successes
would save (3−1 + 4−1) × 64 = 320 bytes per four requests. At the
observed mix it would take 8,193 such groups to recoup just the extra
transfer. Equal acceptance counts for two and table do not mean that
the two predicates coincide for other sign assignments.

The two successful table checks took 16.55 and 26.23 ms. The uncapped
direct proof for colors took 375.61 ms. Public feature replay still
dominated. Timings include machine load from running two lanes and
should not be interpreted as an isolated speed comparison.

## Test fixed before generation

The [driver](../../../scripts/epoch27/syndropil/reuse_trial.py) enrolls
the second reproducible sign vector once, checks all bit proofs and
registers a depth-14 dictionary before starting inference. It selects the
first four non-coffee prompts in [the earlier varied set](../epoch27-vulkan-varied.json).
For each, the generator executes 64 serial decisions and a separate
verifier replays from those token IDs. A receipt binds the actual public
prompt token sequence, job nonce, features, model and pin. The tests
require the two 41,216-byte feature records to match. For every accepted
receipt the verifier also rejects a different prompt with the same
features, a new nonce and a shortened proof. Only hashes, public
measurement data and tokenized prompts are retained.

The [case compiler](prefix-receipt.md) uses two extra levels of subdivision
for every method. One and two denote the corresponding number of shortest
public sufficient prefixes, with ties broken in public traversal order.
All takes every case the bounded compiler found. The table takes all
those cases of length at most 14. Every method can abstain. The generator
can separately refuse an insufficient margin.

The methods express different public statements. Successful verification
of a single case identifies that prefix. A disjunction reveals membership
in its union, even if the proof conceals the branch. An answer and these
acceptance events can disclose information across calls. The benchmark
compares alternative policies locally. A service exposing every result
would disclose their intersection. The test does not claim adaptive
privacy or provide a proof of the compiler or of a fully hidden model.

## A smaller dictionary for two cases

[Executable](../../../scripts/epoch27/syndropil/pair_dictionary.py).
Let b be the registered zero/one vector. For a sign prefix a, define

    Eₐ(b) = Σᵢ<|a| 2ⁱ (bᵢ − [aᵢ > 0]).

In the Ristretto scalar field, Eₐ vanishes precisely on its prefix because
the integers are bounded. For two cases the predicate is

    Eₐ(b) Eᵦ(b) = 0.

This changes the target from a public linear evaluation of a Boolean
indicator to a public linear evaluation followed by a **zero test**.
Expand once symbolically and replace bᵢ² by bᵢ. Precommitting all pairwise
products suffices for every choice of two prefixes through depth D.
With the same policy this preserves the two-case union. It does not
cover more than two cases or prove that every valid answer is admitted.

For each pair i < j, register Cᵢⱼ using the same bases as the checked bit
commitments. A simultaneous Schnorr representation proof uses common
witness bᵢ for Cᵢ = bᵢG + rᵢH and Cᵢⱼ = bᵢCⱼ + tH. This links the product
under the discrete-log binding and knowledge assumptions. Proofs bind
the original pin, whole product table, depth and pair. At query time the
verifier derives a commitment to the product polynomial and checks
knowledge of its discrete logarithm to H. There is no public evaluation
or decryption of either discrepancy. This prototype is variable-time
and uses public fixtures. A full Fiat–Shamir and joint privacy proof is open.

| D = 14, excluding common 20,480-byte enrollment | Extra enrollment | Per successful answer | Coverage |
|---|---:|---:|---|
| Direct OR | 0 | 128 B for two cases | Chosen pair |
| Pair products | 17,472 B | 64 B | Same pair within depth |
| One-hot table | 2,621,568 B | 64 B | Any union within depth |

At D = 14 the new method sends 91 points and 91 proofs, each pair
costing 192 bytes. It breaks even on transfer after 273 two-case
answers per caching verifier. At D = 32 it costs 95,232 bytes and can
handle longer prefixes. One direct case needs just 64 bytes already.
For many cases, the direct product of all linear tests would have high
degree and bring back the combinatorial table cost.

On the two archived coffee fixtures the 9- and 14-sign pair registrations
took 9.92 and 23.87 ms to create, 11.33 and 28.17 ms to check. Five warm
trials gave median checks of 20.64 and 24.16 ms, excluding model replay.
The test exhausts 15,376 ordered pairs of prefix conditions and assignments
through depth four, then checks registration, proof and job substitutions.
A separate replay-file control on the four earlier coffee releases
accepted 64-byte pair proofs for the same two-case statements as the
128-byte direct proofs. The pair method was developed after the varied
trial began. Its timings are separate from the live experiment.


## Reproduction

Build the [portable replay engine](../trajectory-replay.md#reproduction)
with the adapter and head sources in the same directory. Its adapter
modes accept an optional comma-separated public prompt after the output
path. Omitting this argument preserves the original coffee prompt.

Run with Python 3.11+ and libsodium. The live test uses Linux CPUs 0–5
and 6–11. The other two commands use only local fixtures. The summary
checks the recorded outcomes and sizes, not cryptographic validity of
the original runs.

```sh
export SWARM_MEM_MAX=40G RAYON_NUM_THREADS=6
swarm-build python3 -B scripts/epoch27/syndropil/reuse_trial.py "$engine" "$model" >trial.jsonl
python3 -B scripts/epoch27/syndropil/reuse_report.py docs/notes/syndropil/reuse.jsonl
python3 -B scripts/epoch27/syndropil/pair_dictionary.py
```
