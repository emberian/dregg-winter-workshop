# Single-rank certificates for well-founded semantics

A solver reports one of three values for each atom of a finite ground normal
logic program. A second party can check the entire answer with one integer
per atom. The extra rule for undefined atoms distinguishes a positive loop
from a loop through negation.

## Reproduce the article

Run from this directory with Python 3.9 or later, Lean 4.37.1 and Lake
(the toolchain file pins the release), a C toolchain for Lean's native
executable, and TeX Live with pdfLaTeX, BibTeX, newtx and TikZ.

```sh
python3 check.py
python3 check.py --bundle well-founded-certificates.zip
```

The first command builds the proofs, runs the native example and finite
census, recomputes the archived medians, extracts the appendix and typesets
the paper. With `pdftotext` installed it also compares the shift operators of
the appendix, as printed in the PDF, with Lean's output. The second also creates a standalone archive. Both write build
products below `.lake/`. The article is `.lake/paper/main.pdf`.
The archive includes the article, the exact Lean sources of all dependencies
outside the Lean distribution, TeX sources, benchmark data and scripts.
It has no Git, network, Mathlib or workshop dependency once the above tools
are installed. From an extracted archive, run the same first command to
rebuild from source. To check file integrity before rebuilding, use
`sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`.

For a machine without TeX, run `python3 check.py --lean-only`. To typeset
on a separate machine, copy the resulting `.lake/paper/theorems.json`
and run `python3 check.py --typeset-from /path/to/theorems.json`.
That option checks the source digest and reuses the supplied theorem
inventory. It skips Lean and the executable tests, so use the default
command to verify an untrusted archive.

## Try the checker

In the repository, Lean sources are in `../../../dsig-v2/lean/Dsig/`.
In the deposit they are in `Dsig/`. From this directory run the following.

```sh
lake build wfs-bench
.lake/build/bin/wfs-bench --example
.lake/build/bin/wfs-bench --quick
```

The example gives two positive answers for different rankings and proves
three wrong classifications impossible at every rank. The first command
below a Lean import checks the proposed ranks. The second gives the Boolean
result together with the visit count.

```lean
import Dsig.Logic.WfsWorked
open Dsig.Logic.WfsSingleRank
#eval checkSingle Worked.program Worked.answer Worked.ranks
#eval checkSingleProfile Worked.program Worked.answer Worked.ranks
```

The example returns `true` and `(true, 33)`. The full measurements and
machine details are in [bench](bench/README.md). The quick run still checks
all 373,041 status decisions on the 41,449 two-atom programs with at most
four distinct rules. The Lean results cover all three scans and the certifying wrapper,
including its reference branch. They do not establish that the raw SCC proposal
always passes. The flat format requires 0 < n < 2^32, m and total literal count
below 2^32, valid CSR boundaries and atom indices, valid status bytes and n
entries per status or level column. The list check omits the two flat size
limits on rules and occurrences. Circuit correctness requires the rule bound.
Semantic exactness needs only in-range atoms.

The table bodies and plotted points of the article (`tab-*.tex`) are written from
the CSV files by `python3 check.py --tables`. Every other run compares them
with the data. The driver records hashes for new measurements.
The archive contains the source commit in `REVISION` and uses the version of
`lakefile.toml`. In the repository build from a clean committed copy of these
sources to stamp that commit in the PDF.

## Proof map

All module names in this table have prefix `Dsig.Logic.`.

| Module | What to inspect |
| --- | --- |
| WfsSingleSpec | `DecidedCert` holds the first two tests and the bounds. `SingleRankCert` adds undefined support. |
| WfsSingleProof | For every finite program, `wfsSingleRank_iff` and `wfsSingleRank_gamma_iff` connect to the model and the least fixed point of the squared reduct operator. |
| WfsCompress | `compress_getD`, `compress_spec` and `compress_cost` give the rank, its order and 130 radix decisions per atom. |
| WfsSingleCheck | `checkSingle_iff_wf` rejects malformed inputs. `checkSingle_eq_fast` registers the compiled scan. `checkSingleProfile_eq` gives its answer and count. |
| WfsDualRank, WfsComplete | The two-column semantics and emitter, decoding and a witness extension preserving both orders. This result gives existence of a dual assignment. |
| WfsSingleCircuit | One rank input per atom. Its range check takes the former second word. |
| WfsSingleRank | `checkSingle_exact`, `checkSingle_generateFromArrays`, `emitWfsSingleRankCircuit_sat_iff` and `emitWfsSingleRankCircuit_rank_iff`. The last theorem fixes the individual rank vector. |
| WfsFlat, WfsLevels | The three CSR scans. `checkSingleFlat_iff_wf` and its siblings give acceptance on every input, `checkSingleFlat_exact` and its siblings the model. |
| WfsSolver | `solveAndCertify_complete` and `solveAndCertify_sound`. The proposal by components is returned if the scan accepts it, and the reference construction otherwise. |
| WfsBuckets | `Solver.buckets_spec` and `Solver.buckets_accept`: dense ranks from the solver's columns in three array passes. |
| WfsWitness | `emitWfsSingleRankCircuit_eval_witness`: the function that computes the satisfying assignment. |
| WfsSccChain, WfsUnroll | A single component that needs floor(n/2) + 1 rounds, and the size of its unrolling against the circuit. |
| WfsRounds | `rounds_le`, `negChain_rounds`: how many rounds the alternating fixpoint takes, at most and on a chain of negations. |
| WfsSingleSize | `emitWfsSingleRankCircuit_size`: the numbers of words, constraints and lookups. |
| WfsSingleExamples, WfsWorked | Three planted counterexamples, a tight chain bound and the paper's eight-atom program with its nine Fitting fixpoints and two stable models. |

The iteration count charges one visit per initialized mark, rule, body
occurrence and final atom of the scan over lists. The executable reference
`canonicalRanks` evaluates the definitions directly and suits small examples.

`ExtractTheorems.lean` statically imports the development. For each theorem
it checks the module of origin and the transitive axiom set, and prints
the elaborated signature from the imported environment. The appendix and
machine-readable inventory are regenerated from that output.
