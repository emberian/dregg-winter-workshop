# Sharing checked Lean applications on the upgrade floor

The [compiler](../../panzk/lean/PanZk/ZkLean/ProofCompiler.lean) works on typed
certificates. The [table checker](../../panzk/lean/PanZk/ZkLean/ProofDag.lean)
replays what it produces.

* **One table for typings and equations.** In `Γ ⊢ a ≡ b : A` the typing of each
  reduction step contains the steps before it, so a certificate read as a tree
  grows exponentially with the length of a computation. Equations are nodes of
  the same table as typings and are cited by index. `compileShared` builds the
  table from a certificate that is shared in memory, visiting each part once.
  `compileShared_checks` states that what it returns was replayed.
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

Run `lake build PanZkTests` from `panzk/lean` (see [Lean judgments](lean-judgments.md#replay)).
The [replay](../../panzk/lean/tests/SpineReuse.lean) imports
the [upgrade emitter](../../panzk/lean/ZkLeanUpgradeEmit.lean), reuses its
interface, private declarations and certificate generator, and checks both
strong-floor exports with no reflection cuts. It compares the actual
environments and requires distinct goals.

| Export | Nodes, direct lowering | Nodes, compiled |
|---|---:|---:|
| floor_self | 3,905 | 3,789 |
| floor_upgraded | 5,085 | 4,896 |

[SharedCert.link?](../../panzk/lean/PanZk/ZkLean/SharedCert.lean)
also builds a suffix for a previously checked prefix. It evaluates a
standalone certificate under the same theory and cuts, remaps the local
indices and checks the proposed extension. A successful `Extension`
carries replay, exact-root equality, a cost bound and acceptance of the
independently requested closed goal. `Extension.sound` concludes
`∃ pf, HasType T [] pf goal`.

Appending the upgrade after the reference proof emits 4,020 nodes, 876 fewer than
it has alone. Requesting the reference again emits no steps. The test replays the concatenated DAG from empty,
compares the complete state with incremental checking and requires the ordered
goals. It rejects swapped goals, an out-of-range root and a cyclic premise.

## Limits

`compileShared` runs neither the scaffolding pass nor the spine pass: both walk a
certificate as a tree, which the upgrade exports are too large for. Slot search and index remapping
are linear scans per node, and the producer still evaluates standalone
certificates. Node counts measure certificate structure. They exclude expression
payloads, search time and memory. The Slab emitter flattens the certificate
directly, so these measurements give no reduction in padded proof rows, proof
bytes or proving time on that path.
