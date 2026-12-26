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

* `DenominationsModel` encodes a rational law by lists of assignments with a common positive length N on all valid requests. Repeated assignments contribute repeated mass. The lower bounds remain inequalities at N = 0, and `Exact` restricts competitors to N > 0. `Budget p δ` bounds ordered differences of mean counts by δ/N. Swapping the requests gives the opposite inequality.
* `DenominationsLower` proves the general ceiling bound, its two specializations, the stronger bound for five recipients and nine units, and a lower bound with maximum part two. `DenominationsTargets`, `DenominationsOffset` and `DenominationsRoutes` give the interval fill, uniform offsets and actual owner lists, in the same order as the parts. Every assignment satisfies `Route` from `Denominations`.
* `DenominationsTransport` represents couplings of two count lists of length D by lists of pairs with n copies of each marginal, for any positive n. The mean gap bounds every coupling from below. The marginal permutation in `cyclic_grid` and the common offset in `GridLaw.distance` give equality. The common offset couples the reordered marginal samples. Their order can differ from the original order of joint samples.
* `DenominationsTen` contains the seven assignments with multiplicities for each sorted three-recipient demand at ten units. Lean checks every ordered demand. `DenominationsMinimax` combines lower and upper bounds. `Exact B r d w D` gives a universal mean lower bound w/D and a particular law with transport cost at most w/D for the worst equal-amount comparison. Together with `TransportBudget.mean` this determines both optima.
* `DenominationsMinimaxAudit` checks the axiom dependencies. `ExtractTheorems.lean` statically imports it, verifies each theorem's defining module and checks that the only axioms used are among `propext`, `Classical.choice` and `Quot.sound`. It prints the types from the imported environment at elaboration time. The source hashes in `allocation-theorems.tex` are SHA-256 digests of the defining files. In the signatures, an ellipsis stands for an implicit proof term printed by Lean.
* `alloc_lp.py` enumerates all partitions and sorted demand vectors in the table. Averaging over simultaneous permutations of demands and recipients cannot increase the largest mean gap. Averaging equal-amount positions then gives precisely the profiles used in the linear program. The script compares these profiles with direct enumeration of labelled assignments for three and four recipients through seven units. It checks rational primal and dual witnesses against each feasible partition's original inequalities, then compares the resulting 101 optima, including d = 0, with the expected values. These are computations for means. The Wasserstein results use the separate coupling proof.
* Not machine-checked, and proved in the article: the extension of the lower bounds from rational laws to arbitrary probability laws and of the transport bound from rational to arbitrary couplings (Sections 3 to 5), the optimum 2/3 for five recipients and six units, and Result 6(d), that {3,2,2,1,1,1} is the only multiset of six parts attaining 2/7 for three recipients and ten units.

## Regenerate the sources

After changing the mathematics or the frontier, `python3 check.py --refresh` rewrites the statement boxes, the source and axiom lists, the assignment table and the LP frontier. To create a portable copy with the specific proof sources used by this article, run

```sh
python3 check.py --pdf --bundle integer-allocation-leakage.zip
```

The ZIP contains the source package. The article PDF is separate.
