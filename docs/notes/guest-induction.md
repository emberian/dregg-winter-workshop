# What follows from checking one recursive layer?

[GuestInduction.lean](../../panzk/lean/PanZk/Zkvm/GuestInduction.lean)
proves a conditional answer for the [opening experiment](fp-pcs.md).
Start with one accepted root, a fixed registry and an extracted log of
vertices whose rank strictly decreases along dependencies. Each vertex
has one record, however many clients reuse it. The registry supplies a
one-layer checker whose successful invocations must implement `Layer`.

`Log.sound` proves three alternatives.

* Some reachable vertex was accepted despite failing its local check or
  importing a child without acceptance.
* Two distinct openings in the same finite log have equal commitments.
* Every reachable claim has its stated meaning.

The proof propagates acceptance from the root to each dependency, uses
[the bus binding theorem](../../panzk/lean/PanZk/Zkvm/DagPcdAndMegacircuit.lean)
to replace local imports by the actual ordered parent outputs and then
inducts on rank. The last step needs the parents' semantic results.
It works at every finite depth with sharing. The log is a proof witness.
A cold receiver need not download it if a sound extraction argument is available.

## Two instances

For the counter, `counter_trace` symbolically evaluates the actual
`counterStepSrc`. On a successful run with enough fuel and valid query
replies it reads the first two cells, passes the increment trap, and
submits the original and updated four words to the aligned hash.
`Leaf` requires that hash query to be pinned to the claimed endpoints.
`leaf_exact` rules out wraparound. The wrapper starts with a single leaf
and extends only with a predecessor and a leaf sharing the middle state.
A valid wrapper of count n has n positive, first word increased by exactly
n in natural numbers and three unchanged words. The wrong-join control
excludes mismatched endpoints even if each component is valid.

For the [two-proof guest](fp-pcs.md), `pair_exact` proves that an ordered
pair requires exactly its two constituent sequent claims in order.
Validity requires derivability of both under one ambient theory. This
logical interface still needs a correspondence proof to the guest's
digest representation.

For HOL, the public interface is a complete decoded sequent including
hypotheses. A local [zkHOL checker](../../panzk/lean/PanZk/ZkHol/Soundness.lean)
must export that sequent with the registered theory followed by exactly
its ordered imports as axioms. `discharge` substitutes derivations of the
imports throughout the proof, including under instantiation. The resulting
derivation needs only the registered theory. `Diamond.checked` evaluates
four concrete checker instances. One β conversion proves P. A branch
derives P = P, another forwards P and the join uses equality modus ponens.
Swapping the join's imports fails. `Diamond.linked` derives the result with
an empty axiom table. This example concerns reusable mathematical facts.
It grants no authority to replay a settlement effect.

## What a receipt still has to establish

The theorem takes the log and the local refinement implication as inputs.
Instantiating it for DRGFP002 still requires binding the root, registry,
theory, ranks, exact ordered edges, count and mode. Each shared vertex
must identify one verification event with one authenticated statement.
The full transcript, hidden equations, matrix queries, bank coefficients
and openings must establish the local checks and child acceptance.
The counter's pinned hash query needs binding to the returned digest.
The HOL layer uses the Lean checker directly. A recursive proof must
establish equivalence to that checker and its decoded public interface.

`Log.budgeted` requires a duplicate-free enumeration of exactly the
reachable vertices. For at most 2²⁰ vertices and assigned errors at most
2⁻¹⁴⁸ each, their sum is at most 2⁻¹²⁸. This is arithmetic. A probabilistic
reduction still has to bound the actual local failures, account for
adaptive extraction and charge collisions separately. Neither hiding
nor closure of the physical verifier layout follows.

## Recheck

From `panzk/lean` with current dependencies use
`lake env lean -j2 PanZk/Zkvm/GuestInduction.lean`. The file checks the
axioms of the main theorems. If the cached verifier predates the counter,
the following makes a private overlay using the other warm modules.

```sh
export LEAN_NUM_THREADS=2 DSIG_THREADS=2
D=$(mktemp -d)
mkdir -p "$D/PanZk/Zkvm"
lake env lean -j2 -o "$D/PanZk/Zkvm/FixedPointSemVmVerifier.olean" \
  PanZk/Zkvm/FixedPointSemVmVerifier.lean
for rel in PanZk PanZk/Zkvm; do
  for file in "$PWD/.lake/build/lib/lean/$rel/"*; do
    test -e "$D/$rel/${file##*/}" || ln -s "$file" "$D/$rel/"
  done
done
export D
lake env bash -c 'LEAN_PATH="$D:$LEAN_PATH" lean -j2 PanZk/Zkvm/GuestInduction.lean'
```
