# Sharing checked Lean applications on the upgrade floor

The [compiler](../../panzk/lean/PanZk/ZkLean/ProofCompiler.lean) uses two
optimizations on its ordinary `compileTyCertWith` path. Both leave the
certificate format and checker unchanged.

* **Recover long reductions.** If bounded head search misses a join, walk
  the supplied conversion tree. Carry directed scripts from each endpoint.
  Symmetry swaps them. Congruence under applications and projections prefixes
  each step with its path. In a transitive chain, at least one path out of
  the middle expression must be empty for this simple concatenation rule.
  `guidedFallback` accepts a smaller script only after `checkGuidedJoin`
  replays both sides to a common result. Divergent paths, unsupported rules
  and failed replays keep the kernel conversion. `guidedFallback_complete`
  proves this choice preserves success.
* **Share exact slots.** After proposition sharing, `shareExact` interns
  checked triples of context, optional term and type in topological order.
  A dependent application can reuse a concrete argument without any proof
  irrelevance assumption. A cut with no concrete term stays distinct from
  a slot with a term. The compiler replays the smaller DAG before replacing
  the original. `shareExact_checkedRoot` preserves the entire optional root
  judgment, including failure. `shareExact_checks` preserves the checker
  answer for every context and goal. The exact pass preserves the root of
  its input, which earlier compiler passes may already have simplified.

## Two exports in one environment

Run `lake env lean -M 8000 tests/SpineReuse.lean` from `panzk/lean` once
`PanZk` and the emitter's olean are built (see [Lean judgments](lean-judgments.md#replay)).
The [replay](../../panzk/lean/tests/SpineReuse.lean) imports
the [upgrade emitter](../../panzk/lean/ZkLeanUpgradeEmit.lean), reuses its
interface, private declarations and certificate generator, and checks both
strong-floor exports with no reflection cuts. It compares the actual
environments and requires distinct goals.

The starting compiler is the version of `ProofCompiler.lean` at
`906598453`. Each pair below is **DAG nodes / compiledCertCost**.
The last column adds every nested application or projection path
constructor in the guided steps, comparing the old and final versions.

| Export | Starting compiler | With scripts | With scripts and exact sharing | Cost including paths |
|---|---:|---:|---:|---:|
| floor_self | 120 / 1,915 | 120 / 601 | 100 / 572 | 1,935 → 1,417 |
| floor_upgraded | 250 / 2,148 | 250 / 956 | 171 / 842 | 2,187 → 1,670 |

[SharedCert.link?](../../panzk/lean/PanZk/ZkLean/SharedCert.lean)
also builds a suffix for a previously checked prefix. It evaluates a
standalone certificate under the same theory and cuts, remaps the local
indices and checks the proposed extension. A successful `Extension`
carries replay, exact-root equality, a cost bound and acceptance of the
independently requested closed goal. `Extension.sound` concludes
`∃ pf, HasType T [] pf goal`.

Appending the upgrade after the reference proof
emits 170 new nodes at cost 841, saving one slot. Requesting the reference
again emits no steps. The test replays the concatenated DAG from empty,
compares the complete state with
incremental checking and requires the ordered goals. It rejects swapped
goals, an out-of-range root, a cyclic premise, a wrong script endpoint and
an altered reduction path.

## Limits

The compiler charges each directed reduction once. Counting the path
constructors too brings the savings down from 70% to 27% on the floor
and from 61% to 24% on the upgrade. Most of the saving comes from
compressing conversions within one proof. The two different proofs
share little across their private binder contexts. Slot search and index remapping are linear scans per
node, and the producer still evaluates standalone certificates. The
compiler cost and path counts measure certificate structure. They exclude
expression payloads, search time and memory. The Slab emitter still
flattens `TyCert` directly. These measurements give no reduction in
padded proof rows, proof bytes or proving time on that path.
