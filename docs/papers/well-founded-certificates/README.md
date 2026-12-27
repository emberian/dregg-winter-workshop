# Single-rank certificates for well-founded semantics

A solver reports one of three values for each atom of a normal logic program.
A second party checks the entire answer with one integer per atom of a ground
program, or one per row of a table of facts for safe Datalog with negation.
The same test checks win-move games and the grounded semantics of
argumentation frameworks directly on the graph.

## Reproduce the article

Run from this directory with Python 3.9 or later, Lean 4.37.1 and Lake
(the toolchain file pins the release), a C toolchain for Lean's native
executable, and TeX Live with pdfLaTeX, BibTeX, newtx and TikZ.

```sh
python3 check.py
python3 check.py --bundle well-founded-certificates.zip
```

The first command recomputes the archived medians, builds the proofs, runs the
fixtures and the exhaustive comparison, extracts the 119 declarations of the
appendix and typesets the paper. The second also writes a standalone archive.
Build products go below `.lake/`, and the article is `.lake/paper/main.pdf`.

The archive has the article, the 30 Lean modules, TeX sources, benchmark data
and scripts. It needs no Git, network, Mathlib or other library once the tools
above are installed. From an extracted archive run the same first command. To
check the files before rebuilding, use `sha256sum -c SHA256SUMS`.

Other modes:

* `--lean-only` rebuilds the proofs and runs the fixtures without TeX.
* `--typeset-from theorems.json` typesets from an inventory that was extracted
  before. It checks the source digest and skips Lean.
* `--data-only` checks the measurements, tables and quoted figures.
* `--tables` writes `tab-*.tex` from the CSV files.

`REVISION` names the commit that holds the Lean sources.

## Try the checkers

In the repository the Lean sources are in `../../../dsig-v2/lean/Dsig/`. In the
archive they are in `Dsig/`.

```sh
lake build wfs-bench
.lake/build/bin/wfs-bench --example
.lake/build/bin/wfs-bench --fixtures
```

```lean
import Dsig.Logic.WfsWorked
import Dsig.Logic.WfsNonGround
open Dsig.Logic.WfsSingleRank Dsig.Logic.WfsNonGround
#eval checkSingleProfile Worked.program Worked.answer Worked.ranks
-- win(X) <- move(X,Y), not win(Y), with the moves 1->0, 2->3, 3->2
#eval solveNonGroundAndCertify
  ⟨[2,1], [⟨⟨1,[.var 0]⟩, [⟨0,[.var 0,.var 1]⟩], [⟨1,[.var 1]⟩]⟩]⟩
  [(0,[1,0]), (0,[2,3]), (0,[3,2])]
```

The first returns `(true, 33)`. In value columns 0 is undefined, 1 is true and
2 is false.

## Proof map

All module names have prefix `Dsig.Logic.`.

| Module | What to inspect |
| --- | --- |
| WfsSingleSpec, WfsSingleProof | `SingleRankCert` and its equivalence with the model, `wfsSingleRank_iff`. |
| WfsSingleExamples, WfsWorked | Why each comparison is needed, the tight range, and the paper's eight-atom program. |
| WfsRounds, WfsSccChain | The number of rounds, also within one strongly connected component. |
| WfsFlat, WfsLevels, WfsSingleCheck | The scans over flat arrays and over lists, and what acceptance means. |
| WfsSolver, WfsBuckets | `solveAndCertify_complete`, `solveAndCertify_sound`, and ranks from the solver's evaluation order. |
| WfsNonGround | Safe Datalog: `subHerbrand_exact`, `check_sound`, `solver_complete`, `domain_independent`, and the compiled joins, `activeProgram_indexed`. |
| WfsAlternating | Presented operators, `alternating_exact`, and the graph checkers, `CSR.checkGame_exact` and `CSR.checkArg_exact`. |
| WfsSingleCircuit, WfsSingleRank, WfsWitness | The constraint system in both directions, and the function that computes a satisfying assignment. |
| WfsSingleSize, WfsUnroll | The size of the system and of an unrolling of the fixpoint. |

`ExtractTheorems.lean` imports the development, checks for each theorem its
module and its transitive axioms, and prints the elaborated signature. The
measurements are described in [bench](bench/README.md).
