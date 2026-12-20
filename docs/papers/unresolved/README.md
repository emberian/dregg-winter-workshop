# What Can a Dark Market Leave Undecided?

Private policies, deferred allocation, and the cost of observation

Ember Arlynx · Dregg Winter Workshop · Preprint 0.3.0 · December 2026
[DOI for all versions](https://doi.org/10.5281/zenodo.25310948)

## Reading and building

The primary manuscript starts in [paper.tex](paper.tex). Its included sections cover the initial swap, dispatch, observation, inference and recovery. It has the abstract in
[abstract.tex](abstract.tex) and an embedded bibliography. The research
trail in [supplement.tex](supplement.tex) retraces 17 decisions in the
investigation and links the examples to their source revisions. Each
document flows continuously in two columns.

The archive includes the rendered supplement and the two vector figures.
From the top of the extracted archive, with TeX Live and Python installed, run

```sh
python3 -B compile.py build
```

This runs pdfLaTeX three times for each document in an isolated temporary
directory. It needs no network or workshop checkout. We tested Python 3.12
with TeX Live 2022, newtx, microtype, enumitem, caption, hyperref, balance
and booktabs. To redraw the figures from the data instead of using the
supplied vector files, install ReportLab 4.4.10 and run

```sh
python3 -B figures.py .
python3 -B compile.py build
```

In the workshop checkout, `python3 -B release.py` produces the versioned
PDFs, metadata and ZIP under output/pdf. The checkout also requires
Matplotlib's DejaVu Sans fonts or PAPER_FONTS pointing to the folder with
them. The ZIP includes the two fonts and their license. The release script
writes only local files.

## Reproducing the claims

[The artifact instructions](artifacts/README.md) distinguish portable
arithmetic checks, optional numerical optimizations and a separate local
Rust replay. For the most complete portable suite run

```sh
python3 -B artifacts/check.py --scipy
python3 -B artifacts/eager_control.py
```

The first command includes Lean 4.37.0-rc2 and a numerical SciPy check.
The second requires NumPy and cryptography with HPKE support. The exact
inputs and count conventions are recorded in artifacts/measurements.csv.

| Section | Evidence |
|---|---|
| 2 | OpenMarket, BonsaiContinuation, DecisionInterface and JointObservation |
| 3 | PrefixNet, CommonPlan and prefix_net.py |
| 4 | private-dispatch.py, SwitchChoice and SlotPrivacy |
| 5 | DarkLadder, dark-ladder.py, claim_laws.py, tree_law.py and claim_floor.py |
| 6 | Activity.Core, BranchRights and branch_rights.py |
| 7 | turnover.json, open-measurements.json, measurements.csv and eager_control.py |
| 7.3 | artifacts/protocol and the separate permit experiment at revision 786ec035d |
| 8 | GlobalMinimum, ClippedSignal, DecisionTube, OneSeam and the inference experiments |
| 9 | ChoiceResource, soft_support.py, refine_plan.py and the ingress experiment |
| 10 | IndependentCover and the recovery case studies |

The ZIP includes selected files from workshop revision
`ce4e9f2b2d81c36a6c0d5070a54ee5ec40820615` under evidence/. Some numbers
are historical measurements. The portable checks do not replay the
million-ticket workload or private communications. The archive also includes the fixed-readout aggregate JSON, without the model checkpoint or hidden-state captures. The full Rust proof
experiment requires a separate source checkout at its specified revision.
The supplementary source links refer to that research repository, which
may require access. The 25 Lean modules and 131 named axiom checks do not
prove the security of a composed clearinghouse.

For two additional negative controls from Section 9 run
`python3 -B evidence/docs/notes/epoch-mpc/soft_support.py` and
`python3 -B evidence/docs/notes/epoch-mpc/refine_plan.py`. The latter
reruns a timing experiment. Machine speed will affect the medians.

The supplementary technical discussion includes the protected-register,
rounding and probability-flow controls. Run the following from the
extracted archive. The last two numeric controls require NumPy.

```sh
python3 -B artifacts/depot_control.py
python3 -B evidence/scripts/epoch27/sort_energy.py
python3 -B evidence/scripts/epoch27/kl_coupling.py
python3 -B evidence/scripts/epoch27/one_seam.py
python3 -B evidence/docs/notes/epoch-mpc/market_tube.py
```

The main text includes component experiments, negative results and models
with different boundaries. The rights after upgrade and reference to the
semantic VM in Section 10 draw on the workshop notes
[SemVM cuts](https://github.com/emberian/dregg-winter-workshop/blob/6f4acee2c/docs/foundations/semvm-cuts.md),
[live agent upgrade](https://github.com/emberian/dregg-winter-workshop/blob/6f4acee2c/docs/notes/live-agent-upgrade.md)
and [provider choice](https://github.com/emberian/dregg-winter-workshop/blob/6f4acee2c/docs/notes/stapled-api.md).

## Release history and rights

This version corrects the Lean support for settlement conservation and
adds four Lean results; the paper's "Changes since v0.2.0" paragraph lists
them. [v0.2.0](https://doi.org/10.5281/zenodo.25311238) rewrote
[v0.1.0](https://doi.org/10.5281/zenodo.25310949) as a continuous article,
tied its shared-policy counterexample to the wallet experiment, and added
failed reductions and evidence. The earlier layout can be recovered from
workshop commit 7bab5ac3e.

The text is licensed under CC BY 4.0. Existing code retains its original
notices. The Cargo workspace declares AGPL-3.0-or-later for the Rust
packages included by patch. The accompanying font files carry their own
license. The archive includes a SHA-256 manifest for all other files.
