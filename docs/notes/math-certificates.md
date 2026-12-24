# Search for cheaper mathematical certificates

A requester fixes the proposition and the price of checking it. Producers
can change the derivation, its representation and its use of already
approved lemmas. A verifier must be able to ignore how a candidate was
found. The first useful unit for optimization is a **checked instance of
a theorem under a particular substitution**, including every side condition.

## Running a competition

The [library](../../panzk/crates/panzk-zkvm/src/zolean/search.rs) pins a
domain, theory or environment root, goal digest, allowed public envelopes
and proof profile. It accepts closed padded hiding theorem entries with
no bus ports under the embedded book. A second representation with a
different book or theory would need an explicit checked bridge to this
same claim. Neither a producer's time estimate nor a claim of a smaller
proof suffices for admission.

Use the two local public examples from the workshop root. The HOL example
needs the [pinned article](math-hol.md). Choose fresh paths for each run.
The verifier commands reconstruct the claim independently. They do not run
the search. The HOL example also replays the library to establish its root.

```sh
export DSIG_THREADS=2
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --features lean-native \
  --example hol_library --example math_census
tools=target/debug/examples
out=$(mktemp -d)
article="$HOME/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art"
"$tools/hol_library" --prime-at-least 2026 --search --save "$out/prime.zolean" "$article"
"$tools/hol_library" --prime-at-least 2026 --verify "$out/prime.zolean" "$article"
"$tools/math_census" --search --save "$out/add.zolean"
"$tools/math_census" --verify "$out/add.zolean"
```

The [example driver](../../panzk/crates/panzk-zkvm/examples/math_support/mod.rs)
measures a candidate from an already prepared derivation through
serialization. The verifier cost is the median of five decodes and checks
of the exact bytes, with the expected statement already loaded. It retains
every non-dominated receipt. Give it `PANZK_CHECKS` (default 1000) and
`PANZK_NS_PER_BYTE` (default 0) to price the audience.

* When **planning another production**, minimize P + N(V + B·t), for
  prover time P, N checks, verification time V, bytes B and transfer time
  t per byte per recipient. A multicast network may need another cost
  function. All times here are local measurements.
* When **distributing existing receipts**, the production cost has
  already been incurred. Save the winner by V + B·t. Each trial must pass
  the same verifier. The driver also checks refusal with a changed goal,
  changed root and no allowed class, and reads the saved bytes back.
* When **deciding whether to keep searching**, the available savings on
  future checks must justify another attempt. A four-way race can cost
  much more than producing one receipt. Use cheap structural estimates to
  discard obviously expensive plans, then benchmark close alternatives.
  The current prototype exhausts the small candidate set.

## First race

Single runs of 2026-12-15, arm64 macOS, two workers, Everyday80, fresh
proving randomness, on the books of that day (conversion has since become
typed, and the runs were not repeated). These are alternative derivations and capacities for the same
claim within each group. Absolute times and winners can vary.

| Claim and candidate | Production | Median check | Complete bytes |
|---|---:|---:|---:|
| Prime ≥ 2026, transitivity / standard | 1.072 s | 14.745 ms | 453,272 |
| Prime ≥ 2026, transitivity / small | 0.909 s | 14.534 ms | 451,488 |
| Prime ≥ 2026, two equality transports / standard | 1.091 s | 14.633 ms | 456,928 |
| Prime ≥ 2026, two equality transports / small | 0.857 s | 14.209 ms | 450,704 |
| 1 + 1 = 2, exported / small | 3.665 s | 32.985 ms | 782,440 |
| 1 + 1 = 2, exported / wide | 7.760 s | 33.445 ms | 839,760 |
| 1 + 1 = 2, compiled / small | 3.550 s | 32.303 ms | 780,152 |
| 1 + 1 = 2, compiled / wide | 7.454 s | 34.336 ms | 838,656 |

The races took 4.22 s and 23.09 s including local checks, excluding
candidate discovery and loading the approved theory. Each frontier had
one winner on this run. Small differences in verifier timing can be
noise. Charging only verifier CPU, the extra HOL search over the first
candidate would break even at roughly 5,900 checks if the measured
difference persisted. There is no demonstrated universal 10× improvement
from searching these eight candidates.

The HOL translator checks the original article, its imported sequents
and the reusable theorem before the race. The two alternatives compose
equalities before transport or transport twice. The transferred .zolean
proof is conditional on that reused theory. The Lean example trusts the
same public Init prefix for both candidates and checks the goal against
the actual export. The optimizer reduces 715 facts to 708. Both receipts
were checked in fresh processes. The HOL proof failed for 2027 and under
the Lean policy.

## When a requester needs several conclusions

[The shared bundle experiment](math-sharing.md) checks eight public
instances with one proof. Its ordered target is stronger than any one
of the individual goals. Compare plans for the entire request list.
Charging the full cost of a shared dependency to each goal can make the
wrong plan win. The next unit of planning is the marginal cost of adding
a goal to an already selected derivation DAG under a public class. Keep
a separate cost for delivery to verifiers that need only one component.

## Where to look for 10–100×

1. **Amortize the proof of a family.** The [HOL experiment](math-hol.md)
   takes a 32,471-row proof down to 207 rows after one checked library
   theorem. Count library construction once. With public instantiation
   arguments and no privacy requirement, it can be cheaper to check
   specialization directly. Prove a private residual only when needed.
2. **Certify the solution to matching.** Check the types of the head
   and every argument in the same scope. Instantiate both sides of the
   law with one shared assignment and verify all dependent premises.
   [Delayed substitution](math-unification.md) avoids constructing
   every intermediate codomain. The new Lean proof establishes that
   the delayed compiler walker agrees with the old walker even on failure.
   Its standalone benchmark exceeds 100× on selected long telescopes.
   This is checker time, with no new packed ZK relation yet.
3. **Extract a shared explanation.** [The rewrite control](math-rewrite.md)
   measured 38.6× fewer additional syntax nodes than a left-comb chain
   of rewrites and 2.57× fewer than simp only. At each equality, try
   reflexivity, an instantiated law, typed congruence, transitive joins
   and specialized normalization. Charge the union of shared subgraphs,
   transport obligations and newly activated table tiers. Retain context,
   universes and relation kind in every key. A propositional equality is
   not automatically a definitional conversion.
4. **Compile a relation for the proof graph.** In the [two mathematical
   exports](math-census.md), roughly half of all facts handle substitution.
   Fetch machinery and tree construction also dominate. Split rules by
   what they read. Compare immutable arena handles internally and prove
   their connection to authenticated boundaries. The actual older direct
   Slab template uses 284 words per fact including 184 read payloads.
   A 16-word row is a design target. A layout simulation suggests a 16–32×
   PCS capacity change if the boundary-hash estimate holds. Prove the
   necessary equality, lookup, memory and binding properties before
   treating that projection as attainable.
5. **Use public capacity classes as part of the request.** A budget
   should cover many witnesses, with costs shared over their alternatives.
   [The earlier HOL control](native-witness-folds.md) measured 9.1×
   on an upgrade by separating tree and rule capacities. This changes
   allowed sizes. A time-saving from one tier change cannot also be
   credited to every local rewrite that helped cross the threshold.

## Research connections

* [zkPi](https://opencryptology.org/2024/267) makes the cost of the
  widest judgment and its ROM accesses explicit. Its separate lifting
  table is a useful comparison for PanZK's combined R10. [ZKSMT](https://www.usenix.org/conference/usenixsecurity24/presentation/luick)
  uses theory-aware instructions and multiset constraints. Its backend
  and verifier model differ from portable noninteractive receipts.
* [Matching Logic Proofs Meet Succinct Cryptographic Proofs](https://pi2labs.org/papers/matching-logic-succinct-cryptographic-proofs)
  illustrates a small common calculus with explicit freshness obligations.
  [Crêpe](https://arxiv.org/abs/2504.01198) takes the other direction,
  validating a specialized coinductive calculus. Its cycle rule needs
  its own semantics. Ordinary lemma dependencies remain well-founded.
* [Dowek, Hardin and Kirchner](https://www.cs.cmu.edu/~fp/papers/jicslp96.pdf)
  study higher-order patterns with explicit substitutions.
  [Pientka and Pfenning](https://www.cs.cmu.edu/~fp/papers/optunif03.pdf)
  treat contextual existential variables and linearization. The
  [full unification setting](https://arxiv.org/abs/2011.09507) is a reason
  to certify a successful instance without committing the verifier to
  enumerating alternatives.
* [Small Proofs from Congruence Closure](https://arxiv.org/abs/2209.03398)
  distinguishes tree costs from explanation sharing. [Lean e-graphs](https://arxiv.org/abs/2405.10188)
  and [dependent congruence closure](https://arxiv.org/abs/1701.04391)
  explain the cost of reconstructing typed arguments. A certificate
  consumer must check any extra logical assumptions, including UIP where
  required. [Versioned e-graph proofs](https://programming-group.com/assets/pdf/papers/2026_Proof-Primitives-for-Equality-Saturation-Based-Automated-Provers.pdf)
  make case-local equalities relevant to the design of the memo key.

## Boundary for a shared service

Run search outside the statement. A Lair policy could pin the admissible
theories, goal, permitted books, profiles, envelopes and verification
budget. A Powercall can return a candidate. A consuming Anchorcall must
check the policy and decide whether it authorizes a reward or state
change. A wall clock on the producer's machine is no evidence for payment.
Use reproducible work counters or an independently priced verifier.

The demos expose their cost data on public inputs. For private work the
winning budget, timing, lengths, number of attempts and proof-dependent
selection can all matter. Fresh masks per attempt are necessary. They
do not establish joint hiding, hiding under selection or a bound for
adaptive trials. Pin the disclosure policy and account for all attempts
in the soundness budget before treating this as a private search market.
No external market, new protocol or payment mechanism was deployed.
