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
* `CheckerTeeth.lean`: the two hybrid teeth are now about `hybridOK` itself and evaluate only the
  rejecting piece (`hybridOK_false_of_chunk`, `hybridOK_false_of_adj`) instead of two full
  certificates.
* `PrimalHybrid.lean`: the certificate is a `Bool` (`phBlocksCheck`) over an explicit `gb`, and the
  shipped primal-hybrid row (`Shipped/PrimalHybridRows.lean`) proves each block's scan as its own
  declaration (`phBlocks_cons`).

## Before and after

| file | before: peak RSS (MB) | before: wall (s) | after: peak RSS (MB) | after: wall (s) |
|---|---:|---:|---:|---:|
AFTER_TABLE

## The gate

    cd lean && lake build Hfhss.ConcreteSecurity.Audit Hfhss.ConcreteSecurity.PrimalHybrid \
        Hfhss.ConcreteSecurity.SamplerLink Hfhss.ConcreteSecurity.Shipped.PrimalHybridRows
    python3 scripts/concrete_security_cost.py --limit-mb 2048     # table; exit 1 over the limit
    python3 scripts/concrete_security_cost.py --tooth             # exit 0 iff the gate rejects the plant

The tooth, `scripts/cost_gate_tooth/PlantedBallDecide.lean`, is the Planes6 hybrid certificate
closed by one `decide +kernel` over `∀ b ∈ planes6.classical.blocks` (`List.decidableBAll`): a true
statement that elaborates, at GATE_TOOTH_RSS peak, which the gate rejects and a gate without the
memory check would pass.
