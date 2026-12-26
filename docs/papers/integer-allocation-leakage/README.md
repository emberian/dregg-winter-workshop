# Randomized Integer Allocations and Minimax Part-Count Variation

The article studies the number of parts received by **one named recipient** as other demands change. The parts are fixed before the demand vector is known. The rule can randomize separately for every ordered vector, including vectors with zero entries.

## Reproduce the results

In the source archive, change into the directory containing this file. In a checkout use `docs/papers/integer-allocation-leakage`. Run with Python 3.9 or later and the Lean 4.37.1 toolchain, including Lake, installed. If using elan, the pinned toolchain can be installed once with `elan toolchain install leanprover/lean4:v4.37.1`.

```sh
python3 check.py
```

The checker uses the Python standard library. It stages a fresh Lake project, builds the proof modules and their axiom audit, then compares the generated LaTeX statements and tables with the copies in the article. No Mathlib, solver, Git checkout, remote build service or network is needed in the extracted archive. The source files in `proofs/` there correspond to `docs/Coordination/Denominations*.lean` and `dsig-v2/lean/Dsig/Tactics/StdAxioms.lean` in the repository. The latter imports only Lean. The included LICENSE is the repository licence for the code.

To inspect the mean optima separately or rebuild the article, run

```sh
python3 alloc_lp.py
python3 check.py --pdf
```

The second command also requires pdfLaTeX and BibTeX with the LaTeX packages used in `main.tex`, including newtx and TikZ. A full TeX Live installation suffices. It writes `main.pdf` beside the sources after checking the final log. The two appendices are included as source, so a reader who only wants to typeset the article can run pdfLaTeX, BibTeX on `main`, and pdfLaTeX twice more.

## What is checked

Every result of the article is checked by Lean, for probability laws and couplings with weights in an arbitrary ordered field.

* `DenominationsField` states the axioms of an ordered field, with the rational numbers as a proved instance. The reals satisfy the same axioms; Lean's core library has no reals, so that instance is not constructed.
* `DenominationsRule` defines allocation rules as weight functions on the finite set of assignments, the law of a part count, couplings and the 1-Wasserstein distance. A list of equally likely assignments, the form in which the constructions produce rules, becomes a rule over every ordered field, and a rational coupling becomes a coupling there.
* `DenominationsGeneral` proves the lower bounds for all rules: the ceiling bound and its two specializations, the bounds for five recipients with nine and with six units, the bound for twos and ones at their limit, and both halves of Result 6(d).
* `DenominationsTargets`, `DenominationsOffset`, `DenominationsRoutes` and `DenominationsTransport` give the interval fill, the uniform offsets, the owner lists and the couplings behind the constructions. `DenominationsTen` contains the seven assignments for each demand at ten units. `DenominationsOptima` combines lower and upper bounds. `Optimum F B r d v` says that both optima equal v.
* `DenominationsSymmetry` averages a rule over the permutations of the recipients. `DenominationsDuality` and `DenominationsTickets` are the checkers of lower and upper certificates with their soundness proofs. `DenominationsTableThree` and `DenominationsTableMore` hold one pair of certificates for each of the 75 entries of the table, written by `alloc_lp.py --lean`, and the kernel evaluates the checkers on them. `DenominationsTable` states the table.
* `DenominationsMinimaxAudit` checks the axiom dependencies. `ExtractTheorems.lean` statically imports it, verifies each theorem's defining module and checks that the only axioms used are among `propext`, `Classical.choice` and `Quot.sound`. It prints the types from the imported environment at elaboration time. The source hashes in `allocation-theorems.tex` are SHA-256 digests of the defining files. In the signatures, an ellipsis stands for an implicit proof term printed by Lean.
* `alloc_lp.py` finds the certificates by exact rational linear programming. `check.py` compares its output with the two certificate modules byte for byte, and the table that Lean proves with the table that the article prints. Nothing about this program has to be trusted.

## Regenerate the sources

After changing the mathematics or the frontier, `python3 check.py --refresh` rewrites the statement boxes, the source and axiom lists, the assignment table and the LP frontier. The certificate modules are written by `python3 alloc_lp.py --lean ../../Coordination`. To create a portable copy with the specific proof sources used by this article, run

```sh
python3 check.py --pdf --bundle integer-allocation-leakage.zip
```

The ZIP contains the source package. The article PDF is separate.
