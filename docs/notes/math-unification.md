# Certifying a dependent application spine

**Implemented Lean rule.** Let an untrusted matcher solve for arguments. Certify the resulting application of a theorem, including all conversions, without materializing the type after each argument. This checks a particular solution. It makes no claim about uniqueness, most general unifiers, failed searches or arbitrary higher-order unification.

## Proposed arithmetization

Use an ordinary checked head `Γ ⊢ f : P₀` and an immutable, contiguous vector of arena references `a[0..k)`. Require the uninstantiated source types to expose `Pᵢ = Π Aᵢ, Pᵢ₊₁` syntactically. Let `σᵢ = reverse(a[0..i))` and `D(t,i,d) = psubst d σᵢ t`. All arguments live in the same Γ. Only the source telescope binds de Bruijn variables. Context, theory, universe instantiation and vector identity are fixed for the block.

* Start a chain with the head typing fact, index zero and its exact type. Each row cites the previous row, checks its Π children, checks the actual application node and the next vector element against its argument typing fact, and advances to the body and index `i+1`. Require the argument type to be `D(Aᵢ,i,0)` via the readback below, with ordinary checked conversion if necessary. End at exactly k. Check all bounds and arithmetic before packed indexing.
* The invariant is `Γ ⊢ f a₀ … aᵢ₋₁ : D(Pᵢ,i,0)`. The Π body before application is `D(Pᵢ₊₁,i,1)`. Applying `HasType.app` and rewriting by `instAt_psubst_succ` gives precisely the next invariant. These are existing rules in [ConvCert](../../panzk/lean/PanZk/ZkLean/ConvCert.lean) and [ClosureNbeAndPropErasure](../../panzk/lean/PanZk/ZkLean/ClosureNbeAndPropErasure.lean). The executable [block checker](../../panzk/lean/PanZk/ZkLean/SpineCert.lean) proves this by expansion. The packed readback relation still needs an implementation and a refinement proof.
* A readback fact `(vector,i,t,d,out,children…)` asserts literal expression equality `out = D(t,i,d)`. Check earlier child rows with the same vector and prefix. Copy constructor and metadata, increment d for binder bodies only, including let bodies. For bound index j below d keep j. For `d ≤ j < d+i` read `a[i-1-(j-d)]` and require its existing `liftLoose 0 d` fact. Otherwise emit `j-i`. If the checked bound-variable range is at most d, or i is zero, reuse t immediately. This is a structural induction. Memoize with all inputs. A vector read requires a checked address and immutable memory consistency.
* Read back the final result into the ordinary typing interface. If a Π appears only after reduction, end the block early and use the existing conversion checker. Later, two consumers sharing identical closures can use reflexivity directly. Distinct closures require checked equality. If a metavariable is shared across matches, bind its ID once to a checked solution in its declared telescope, apply that same solution to each occurrence's scoped arguments, and check each required equality. Only allow earlier solutions in bodies. For a theorem proof alone, an ordinary fully elaborated application already suffices.

## What actually ran

The [block checker](../../panzk/lean/PanZk/ZkLean/SpineCert.lean) checks every argument, including ignored ones. Its `expands` theorem constructs an ordinary TyCert checked to the same term and type. A separate [closed cut adapter](../../panzk/lean/PanZk/ZkLean/SpineCut.lean) supplies the proof compiler's ReflectionCutTable. Its selector can be untrusted. It checks the exact requested type with the empty context. The test applies the closed proof of ∀ P : Prop, P → P to False, rejects a different goal and rejects a missing table entry.

[ProofCompiler](../../panzk/lean/PanZk/ZkLean/ProofCompiler.lean) already represented implicit spines and guided joins. Its old walk still instantiated the whole body per argument. The new `walkSpineArgs_eq_compiled` uses Lean's csimp mechanism to substitute an extensionally equal walker in compiled callers. It supports inferred arguments, explicit DAG slots, erased proofs and ordinary fallback if a substitution exposes a new binder. The theorem covers failures too.

From `panzk/lean` with `PanZk` built, `lake env lean -M 8000 tests/SpineCut.lean` checks the cut table and `lake env lean -M 8000 --run tests/SpineBench.lean` runs the benchmark. The [benchmark](../../panzk/lean/tests/SpineBench.lean) holds a local typing context fixed and applies a hypothesis to k propositions. Its result is Qⁿ(R) → Qⁿ(R) for an uninterpreted propositional operator Q. R is either the first variable or an implication chain using all k. All checks also confirm that lowering and ordinary checking return exactly the same pair.

| k | n | Variables in R | Ordinary checkTy | Block check | Existing OP rows |
|---:|---:|---|---:|---:|---:|
| 1 | 128 | first | 108 μs | 39 μs | 263 |
| 8 | 64 | first | 527 μs | 27 μs | 156 |
| 8 | 64 | all | 501 μs | 30 μs | 1,190 |
| 16 | 64 | first | 924 μs | 30 μs | 180 |
| 16 | 64 | all | 1,123 μs | 41 μs | 2,570 |
| 64 | 1,024 | all | 57,257 μs | 392 μs | unmeasured |

These are eleven-call median timings in the Lean interpreter on one local run. They exclude building the two certificates, lookup of the target, and ZK proving. The ordinary baseline is the expanded checkTy tree. Neither side times the existing optimized compiler walker. OP counts come independently from the existing memoized SlabWitness.tyRow.

A first estimate of k·n operations for the first-variable case was wrong. Once the first argument is supplied the repeated body is closed and range pruning works. A chain using all variables can keep changing throughout. Count the actual distinct states and lift work. Native speedups do not translate directly to fewer ZK rows.

## Rejection cases and trust

* In `(λ x. λ y. x) #0` under an outer binder the answer is `λ y. #1`. Copying the argument captures y. Reversing the environment incorrectly swaps the result of `(λ x y. x) a b`.
* `?F x = y` with y absent from F's declared scope cannot be solved by capturing y. Independent per-use assignments can falsely solve both `?F x = true` and `?F x = false`. Checking only the final type also misses an ill-typed argument to an unused binder.
* [Rust zkHOL](../../panzk/crates/panzk-zkvm/src/zkhol.rs) already performs simultaneous free substitution in `fsub`. Its `tsub` inserts an argument unchanged at the matching cutoff. Preserve the closed-argument discipline. A delayed HOL implementation must also transport hypotheses as [memo kind 10](../../panzk/lean/PanZk/ZkHol/SubstMemo.lean) requires, preserve first-match semantics, and justify beta via HOL rules. Lean conversion gives no HOL theorem for free.
* The intended theorem concludes PanZk `HasType` under the pinned theory and exact context. It still needs a checked public conclusion, authorized environment and axioms, a proof from packed execution to the new rows and the underlying proof system's memory, commitment and soundness assumptions. Equivalence with upstream Lean's kernel is a separate obligation. Until refinement lands, expand to ordinary certificates for acceptance. That fallback saves no proof rows.
