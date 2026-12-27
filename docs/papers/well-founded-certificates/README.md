# Single-rank certificates for nested fixpoints

One integer below n and one selected successor per state certify the answer of
a nested fixpoint: the winning regions of a parity game, a modal mu-calculus
formula on a finite frame, or the well-founded model of rules with negation and
weighted thresholds. For Datalog the certificate is a sorted table of facts.

## Reproduce the article

Run from this directory with Python 3.9 or later, Lean 4.37.1 and Lake (the
toolchain file pins the release), a C toolchain for Lean's native executable,
and TeX Live with pdfLaTeX, BibTeX, newtx and TikZ.

```sh
python3 check.py
python3 check.py --bundle fixpoint-certificates.zip
```

The first command recomputes the archived medians, builds the proofs, runs
every checker on small inputs with an altered certificate beside each good one,
extracts the declarations of Appendix A and typesets the paper as
`.lake/paper/main.pdf`. The second also writes a standalone archive.

The archive has the article, the Lean modules, TeX sources, measurements and
scripts. It needs no Git, network, Mathlib or other library once the tools
above are installed. From an extracted archive run the same first command. To
check the files before rebuilding, use `sha256sum -c SHA256SUMS`.

Other modes:

* `--lean-only` rebuilds the proofs and runs the small inputs without TeX.
* `--typeset-from theorems.json` typesets from declarations that were extracted
  before. It checks the source digest and skips Lean.
* `--data-only` checks the measurements and `numbers.tex`.
* `--tables` writes `numbers.tex`, which holds every table and every measured
  number of the article, from the files in `bench/`.

`REVISION` names the commit that holds the Lean sources.

## Proof map

All module names have the prefix `Dsig.Logic.`. In the repository the sources
are in `../../../dsig-v2/lean/Dsig/`, in the archive in `Dsig/`.

| Module | What to inspect |
| --- | --- |
| FixpointWorked | The running example: one graph as a game, a frame, threshold rules and a relation. |
| SimplicialNerveCocycle | Interval maxima, the stack and the Cartesian tree. |
| ParitySinglePerm | `checkParitySinglePerm`, `winner_iff`, `solveParityCertifying_complete`, `linear_cost`. |
| ModalMuParityBridge | The fixpoint semantics against the evaluation game, `modal_evalModal_certification`. |
| CartesianOpenFixDecompile | Accepted orders are terms, `coherence_tfae`. |
| OpenFixDoubleCat, OpenFixCoherence | Open systems, their composition laws, and composition of certificates. |
| FixpointUnification | The well-founded model as a formula of alternation depth two, `wfs_modal`, `certificates_agree`. |
| AggregateSingleRank | Threshold rules, quorums and shortest paths. |
| BilatticeAft | Approximation operators, `fundamental`, `lax_change_of_base`. |
| WfsLoglinearJoin | Tables for Datalog, the sorted join and its bound, guarded tables. |
| ParityCartesianCircuit, WfsSingleRank, WfsSingleSize | The constraint systems and their sizes. |

`ExtractTheorems.lean` lists the declarations under each result, checks their
axioms and prints their signatures. The measurements are described in
[bench](bench/README.md).
