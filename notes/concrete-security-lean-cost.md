# What the ConcreteSecurity Lean tree costs to check

Peak resident memory and wall time of `lake env lean <file>` for every file under
`lean/Hfhss/ConcreteSecurity`, each elaborated alone against built `.olean`s of its imports, on a
24-core Linux box, one file at a time. Measured by `lean/scripts/concrete_security_cost.py`, which is
also the gate (below). Times are single-file wall clock; a parallel `lake build` overlaps them.

## Where the memory went

* **All of it is kernel evaluation.** A shipped row file spends 100-350 s in `type checking` (the
  kernel) and under a second in elaboration (`-Dprofiler=true`). The certificates were already plain
  `Bool` checkers over `Nat`/`Int` with fixed-point `log2` enclosures; the cost is how much one
  declaration asks the kernel to evaluate.
* **Peak memory is the largest declaration, plus every earlier one when elaboration is
  asynchronous.** With one 5 GB declaration per row, that declaration was the whole story
  (`Planes1to4`, eight rows, peaked below `Planes5`, two rows). Once no declaration exceeded about
  1.8 GB, the residue showed: `planes1_quantum.lean`, eleven declarations each checking alone in
  0.5-1.8 GB, peaked at 3.0 GB by default and with `-j1`, and at 1.9 GB with `Elab.async=false`, in the
  same 68 s. Asynchronous elaboration keeps each checked declaration's data until the end of the
  file. Every generated row file now sets `set_option Elab.async false`, and the generator writes one
  file per row and model (`Shipped/<group>/<row>_<model>.lean`, imported by `Shipped/<group>.lean`),
  which also lets `lake build` check them in parallel.
* **The heavy declaration was the hybrid certificate**, one `decide +kernel` on `hybridOKFast` over
  every block: about 35 s and 5 GB for Planes5, more for the ring rows (more blocks, larger
  dimensions). The primal and dual scans (`allFrom`) took 5-7 s each.
* **`decide` over a bounded quantifier is not in itself the problem in kernel mode.** The primal
  half of a row as `decide +kernel` over `∀ β < 518, 50 ≤ β → primalExcluded … β = true`
  (`Nat.decidableBallLT`) checks in 3.9 s at 1.1 GB, close to the `allFrom` form. What costs is
  putting a whole certificate under one declaration, in whatever form.
* **A different failure, in proofs over symbolic arguments.** With `w` a variable, any kernel
  comparison of a definition whose body contains `guessBitsLo w` unfolds it and runs the `log2`
  squaring loop symbolically: a one-line lemma `phCostCheck C T D w g X = true → PhCost …` ended
  in `(kernel) deterministic timeout` (`maxHeartbeats` 5000 to see it; without, it runs until
  killed). `attribute [irreducible]` does not reach the kernel. The fix is to keep such terms out of
  definitions that soundness lemmas unfold: `PhCost` now takes the guessing rate as an integer `gb`
  with `gb ≤ guessBitsLo w` checked once per row on closed data.

## What changed

* `HybridFast.lean`: the hybrid check in pieces. `hybridPreOK` (scalar conditions, prefilter scan,
  adjacency `blocksAdj`) and `hybridChunkOK` (per-block checks of a sublist, shared values forced
  once); `hybridOK_of_parts` recovers `hybridOK`, `hybridChunkOK_append` joins chunks.
  `rowBound_of_parts` / `rowBoundAut_of_parts` in `Rows.lean` replace the one-Boolean forms.
  `blockSliceOK` splits one block's scan by block size (the last block of a quantum row, scanned
  from `β = 50` against some 60 bands, was 3.4 GB and 25 s by itself). The generator groups blocks
  by estimated kernel work (block sizes scanned, times `1 + bands / 24`; `WORK_BUDGET` units per
  declaration) and slices a block above the budget. Every row statement except `Planes1to4`'s is
  unchanged; `Planes1to4` is proved above the target (192 bits for planes 1-3, searched for planes 4).
* `CheckerControls.lean`: the two hybrid controls are now about `hybridOK` itself and evaluate only the
  rejecting piece (`hybridOK_false_of_chunk`, `hybridOK_false_of_adj`) instead of two full
  certificates.
* `PrimalHybrid.lean`: the certificate is a `Bool` (`phBlocksCheck`) over an explicit `gb`, and the
  shipped primal-hybrid row (`Shipped/PrimalHybridRows.lean`) proves each block's scan as its own
  declaration (`phBlocks_cons`).

## Before and after

| file | before: peak RSS (MB) | before: wall (s) | after: peak RSS (MB) | after: wall (s) |
|---|---:|---:|---:|---:|
| `Audit.lean` | 1545 | 1.8 | 1575 | 0.8 |
| `CheckerControls.lean` | 4318 | 66.9 | 1063 | 3.3 |
| `Combinatorial.lean` | 1540 | 2.6 | 1559 | 0.7 |
| `Dual.lean` | 497 | 2.9 | 531 | 1.0 |
| `Findings.lean` | 1507 | 1.8 | 1520 | 0.6 |
| `Guessing.lean` | 487 | 1.2 | 517 | 0.3 |
| `Hybrid.lean` | 539 | 2.1 | 553 | 0.8 |
| `HybridFast.lean` | 489 | 0.5 | 508 | 0.3 |
| `LatticeAtoms.lean` | 528 | 0.9 | 524 | 0.4 |
| `LatticeModel.lean` | 480 | 0.6 | 481 | 0.3 |
| `Primal.lean` | 610 | 3.0 | 613 | 1.6 |
| `PrimalHybrid.lean` | 507 | 1.2 | 517 | 0.7 |
| `RealLog.lean` | 520 | 1.0 | 513 | 0.6 |
| `Rows.lean` | 472 | 0.4 | 476 | 0.2 |
| `SamplerLink.lean` | fail | 0.2 | 462 | 0.2 |
| `Shipped/Joint.lean` (7 files) | 5611 | 256.6 | 1659 | 234.8 |
| `Shipped/Planes1to4.lean` (13 files) | 3097 | 201.2 | 1837 | 488.1 |
| `Shipped/Planes5.lean` (4 files) | 5128 | 137.8 | 1306 | 114.7 |
| `Shipped/Planes6.lean` (4 files) | 5035 | 127.4 | 1399 | 121.2 |
| `Shipped/Planes7.lean` (4 files) | 5189 | 103.8 | 1510 | 124.4 |
| `Shipped/Planes8.lean` (4 files) | 5364 | 100.5 | 1542 | 131.0 |
| `Shipped/Planes9.lean` (4 files) | 5430 | 105.2 | 1608 | 130.0 |
| `Shipped/PrimalHybridRows.lean` | (new) |  | 1033 | 132.3 |
| `Shipped/Ring.lean` (13 files) | 8473 | 349.9 | 1851 | 592.1 |
| `Shipped/Controls.lean` | 479 | 0.3 | 470 | 0.3 |
| `Shipped/Tier1.lean` (10 files) | 8041 | 227.3 | 1522 | 339.5 |
| `Shipped/TwoCorrupt.lean` (7 files) | 6161 | 165.0 | 1307 | 262.3 |
| **total / max** | 8473 | 1862 | 1851 | 2682 |

A group split into files reports the largest file's peak and the sum of their walls. `SamplerLink` failed before only because the run did not build `CompactMlweDistributions`. `PrimalHybrid` in the before column is the predecessor's file after its own rework (1.2 s); it reached 28 GB earlier. The per-file numbers are in `validation/results/concrete_security_cost_{before,after}.json`. A full
parallel `lake build` of the tree, (Audit, SamplerLink, PrimalHybridRows targets), timed once each with `/usr/bin/time -v` (logs not kept), took 13.1 min with a 5.1 GB largest process before, and 15.4 min with 1.9 GB after (the after tree also checks the planes6 primal-hybrid rows and Planes1to4 at 192 bits).

Time went up, not down: 2682 s against 1862 s summed over files. Planes1to4 proved at 192 bits instead
of 128 scans block sizes up to 725 (+287 s), and every slice and chunk re-forces the parameter
logarithms and its blocks' band bounds, which the ring rows, the most sliced, pay most for (+242 s).
Memory was the constraint; the next lever on time is sharing those forced values across declarations
(emitting them as literal data with one equality theorem each) rather than recomputing them.

## The gate

    cd lean && lake build Hfhss.ConcreteSecurity.Audit Hfhss.ConcreteSecurity.PrimalHybrid \
        Hfhss.ConcreteSecurity.SamplerLink Hfhss.ConcreteSecurity.Shipped.PrimalHybridRows
    python3 scripts/concrete_security_cost.py --limit-mb 2048     # table; exit 1 over the limit
    python3 scripts/concrete_security_cost.py --control             # exit 0 iff the gate rejects the plant

The control, `scripts/cost_gate_control/PlantedBallDecide.lean`, is the Planes6 hybrid certificate
closed by one `decide +kernel` over `∀ b ∈ planes6.classical.blocks` (`List.decidableBAll`): a true
statement that elaborates, at 3.7 GB peak, which the gate rejects and a gate without the
memory check would pass.
