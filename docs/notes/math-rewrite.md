# Checking an equality at its endpoints

The benchmark proves preservation of bracketed products by any binary-operation
homomorphism between two types. It assumes only
`h : ∀ a b, f (m a b) = n (f a) (f b)`. Neither associativity nor commutativity
is available. Every leaf is a distinct local variable. A left comb makes every
successive rewrite descend farther. A balanced tree checks how much that matters.

```sh
# From the repository root, using the installed PanZK toolchain
work=$(mktemp -d)
python3 docs/notes/math-rewrite.py > "$work/Bench.lean"
toolchain=$(cat panzk/lean/lean-toolchain)
(cd "$work" && DSIG_THREADS=2 lean +"$toolchain" -j2 Bench.lean)
```

Lean 4.37.0-rc2 checked all four proofs of the same statement for each size
and shape. The table counts distinct Lean expressions in the proof body
beyond those in the goal body, after peeling matching outer binders. It uses
Lean's `Std.HashSet Expr`, so shared subexpressions are charged once, curried
applications individually. Shared lemma definitions are amortized.

| Leaves | Shape | Goal | Repeated rw | simp only | Fused | Reflected |
|---:|---|---:|---:|---:|---:|---:|
| 16 | comb | 101 | 765 | 296 | 117 | 204 |
| 16 | balanced | 101 | 483 | 207 | 117 | 204 |
| 64 | comb | 389 | 9,213 | 1,160 | 453 | 661 |
| 64 | balanced | 389 | 2,351 | 759 | 453 | 661 |
| 128 | comb | 773 | 34,813 | 2,312 | 901 | 1,256 |
| 128 | balanced | 773 | 5,101 | 1,495 | 901 | 1,256 |

At 128 leaves the fused proof shrinks the comb's sequential rewrite proof
38.6×, or 21.3× including both goal bodies. Against `simp only` the extra
nodes shrink just 2.57× on the comb and 1.66× on the balanced tree.
An ordinary Lean reflection proof costs more nodes than fusion here. It
explicitly quotes the tree and a list of variables and needs conversion to
recover the goal. Converting the list lookup separately at every leaf can
itself entail quadratic work. These numbers measure syntax, with no claim
about PanZK rows, proof bytes or proving speed.

## From this proof to a certificate

`pushOp` composes one law and two child equalities directly into a parent
equality. `check_sound` proves the corresponding simultaneous traversal of two
trees and applies it to the very same Lean goals. The generator also checks
that a swap of distinct variables and a shape mismatch fail. The returned
counter measures successful fork pairs only. A 128-leaf instance additionally
checks 128 variable pairs. A native checker can use the existing typed term
arena as input to avoid quoting the tree and valuation again.

For a first-order fragment of general rewriting, take a **local equality
judgment** `(environment, context, type, lhs, rhs)` as the memo key. Pin the
environment and context once per block. Resolve local indices against that
context. Intern typed endpoints and require checked references into the same
arena as the theorem statement. Emit a topologically ordered DAG with these
reasons for a fact.

* **Same** requires identical endpoints. Inline this case for unchanged children.
* **Law** references a proved theorem or local hypothesis and its direction.
  Match the two endpoints against both sides using one substitution. Check
  repeated variables, binder types, universes, instances and any earlier
  facts for side conditions. Supply arguments that matching cannot recover.
* **Congruence** checks a common typed head and prior facts for changed
  arguments. Start with nondependent applications. A different head requires
  a separate function equality and an applicable congruence theorem.
* **Join** references earlier facts with an identical middle endpoint.
  Orient edges by a bit. Materialize intermediates only at genuine joins.
* **Fused law** checks the law on the source, then congruence on its result
  using child facts. Specialize recurring shapes such as `pushOp` once. Here
  the input pair `(m a b, n c d)` under the fixed map descriptor means
  `f (m a b) = n c d`. Child keys `(a,c)` and `(b,d)` use the same descriptor.
  This avoids allocating `f` applications to internal subproducts.

Require the final fact to be the promised proposition. A prover may discover
facts by any search method. Validate every reference, including conditional
premises, at strictly smaller row index to rule out circular justifications.
Fallbacks for dependent transport, binder congruence and conversion must
invoke the existing typed checker. A propositional equality alone cannot
license kernel conversion. Treat Iff as a separate relation with its own
admissible congruences or use an explicit checked `propext` bridge.

## PanZK integration boundary

* `PanZk/Zkvm/EqSatAndCfgBooks.lean` proves `eqSatBook_sound` for
  `TermEquiv RtlAlgebraRule`. Its ranked DAG checks are reusable design
  material. Its rule set gives no blanket authority for mathematical laws.
* `PanZk/ZkLean/ReflectiveTacticPacCc.lean` proves `ccBook_sound` for
  `EquivRel`. Its `ccBook_defEq_sound` lift explicitly requires each hypothesis
  already be a `DefEq`. Instead prove a propositional lift on a sorted
  nondependent fragment, with checked assumptions and congruences.
* `PanZk/ZkLean/ProofCompiler.lean` requires `ReflectionCutTable.hSound`
  to yield `∃ pf, HasType env [] pf Q`. Close over the block telescope before
  cutting or prove a context-indexed extension. A native Lean semantic lemma
  alone leaves the reification and object-kernel typing bridge outstanding.
* In `PanZk/ZkHol/RuleCheck.lean`, existing `trans` and `appThm` use two
  prior sequents and two hypothesis-subset obligations. A fixed-hypothesis
  block can share weakening at entry and exit by deriving each internal
  step under that same list. Retain substitution and freshness obligations
  when instantiating laws or crossing binders.

The useful next comparison is a single fixed verifier with and without
fused reasoning on identical endpoints. Charge arena validation, all
premise reads, relation checks, theorem binding and actual padded backend
costs. Test a wrong law handle, changed instance, missing conditional proof,
cycle and swapped target against that verifier. Keep the generic checker
when the block fails to amortize its setup.
