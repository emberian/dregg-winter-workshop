# Fixed-point verifier routes

**Five of the ten wide call widths could leave PointerLink.** The entry region calls each of five chain heads once at most. Each destination has only that one external caller and one adjacent self-loop. The first physical lane is therefore predictable when enabled. This is a compiler candidate for this particular entry point. The census makes no change to execution or proof bytes.

Run `python3 docs/notes/static-routes.py` from the repository root. The [script](static-routes.py) reads the actual [Lean-emitted SVB6 book](../../panzk/crates/panzk-zkvm/artifacts/sem_vm/fixed_point_semvm_verifier.sembook), 189,909 bytes, SHA-256 `354ae5663c77d792d4aaed9c090ecf15e9ae5779bbb3a3c065ee6b6685d3447a`. It cross-checks effect sites against the six port lists and record widths, and propagates constants through WPRG v1 AND/XOR rows including the implicit left-shift recurrence in `add64Row`. Counts are per compiled site, before lane replication. The wrapper's entry call and added VP token channel sit outside the book.

## Which row does each call hit?

All 27 call sites resolve to constant region IDs. Eleven self-loops already use adjacent lanes, 16 use pointers and zero currently use static row-0 calls. The distinction that matters for proofs is the destination **lane**.

| Entry to chain | Width in words | Source guard |
|---|---:|---|
| 0 → 1 duplex | 38 | one |
| 0 → 3 child plan | 29 | one |
| 0 → 5 coprocessor chain | 14 | one |
| 0 → 6 sumcheck loop | 11 | nonzero sumcheck count |
| 0 → 9 group loop | 15 | one |

The [Lean entry](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean#L612) supplies these guards. Test replacing the calls with `SP.callRow0` while preserving those exact guards, fuel, return, status and carries. The [runtime](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L3211) groups ordinary lookups by width. Removing those five sites leaves wide widths 13, 17, 19, 34 and 35, plus the required width-8 exec proof. Each replacement still needs authenticated static linkage. Compare the resulting adjacent proof, masks, opening, time and full bytes with [the instrumented baseline](portal-recursion.md). Test both zero and nonzero sumcheck counts, absent targets, active row zero versus an uncalled prefix, changed carries, and the existing depth-two recursion and fresh-verifier tests. Regeneration changes the verifier book digest.

The other 11 pointer sites break down as follows.

- Three 3 → 2 sponge chains per child have variable lengths. The 3 → 4 code point loop, 6 → 8 sumcheck rounds, and 9 → 12 hash chain also start at offsets that depend on earlier chains.
- Region 9 conditionally calls 11, 10 and 8. Region 10 also calls 11. Both caller multiplicity and varying chain lengths affect placement. A single static region ID cannot stand in for a row index.
- Region 3 calls the width-8 token sink 7 once per active child. This is a candidate for a same-index link if the compiler proves equal active prefixes and order. Keep the [added VP token channel](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs#L181) and the root exec proof.

## Arena and hashing

There are 283 read sites and 28 allocated cell ports. Constant propagation resolves 32 reads to literal cell indices, entry cells 0–25 and child-plan cells 8–13. The other 251 include dynamic pointers and fixed offsets from runtime bases. They are unresolved by this pass. Every literal read still requires authenticated contents. Specializing just these sites leaves **11 entry arena ports**, and **89 reads plus 9 allocated cells** in region 3. Measure whether the host axes actually shrink after padding.

The book has 22 aligned single-block sponge sites, five in-place permutation sites and **zero pointer-based hash sites**. The clearest redundant hashing is the same three `vkPair` sponges [in each child](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean#L259) and [once at entry](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean#L629). They consume the same arena cells and unchanged budget. Compute them at entry before the child call and carry the four checked result words through the chain. That would remove three of eleven child companion tables, or three sponge instances per padded child lane, at the cost of widening the child record from 29 to 33. Check the 32-word padding threshold. The child's six book reads remain necessary for its independent statement comparison unless separately wired.
