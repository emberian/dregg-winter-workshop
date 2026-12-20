# What Can a Token Prove? Experiments in Confidential and Verifiable Neural Inference

Ember Arlynx, 17 December 2026. Working paper 0.1.1, revising 0.1.0 of 16 December 2026. The paper lists the changes before its acknowledgments.

This archive contains the editable LaTeX paper, its four vector figures, a register of 162 results and controls, a selection of research implementations, Lean modules and public measurement records. The paper describes several different experiments and statements. The client checking encrypted public-model projections and the public verifier checking a private reranker have different information. The three-row proof and the 27B replay are separate experiments.

## Start with the included checks

From the root of the extracted archive, with Python 3.11 or later, no network is required for the following. The optional directional replay takes longer than the aggregate checks.

```sh
python3 -B docs/papers/syndropil/check.py
python3 -B docs/papers/syndropil/check.py --directional
python3 -B scripts/epoch27/trajectory_locator.py
python3 -B scripts/epoch27/equilibrium_gap.py
python3 -B scripts/epoch27/causal_convolution.py
python3 -B scripts/epoch27/kl_coupling.py
```

The first script checks tables and algebraic controls from public records, including the locations recovered in the whole-model frequency experiment. It cannot regenerate raw activation matrices, measured wall times or private proofs from a digest. The locator's standalone examples use synthetic amplitudes. The measured 27B case and reproduction instructions are in `docs/notes/syndropil/frequency-live.md`. See `docs/notes/syndropil/window-run.txt` for the compact-window benchmark.

## Formal statements

Install the exact Lean toolchain indicated in `lean/lean-toolchain` with elan. The collected local imports are in dependency order. Compile them into a temporary directory by running

```sh
python3 -B docs/papers/syndropil/check_lean.py
```

The formal results include continuation equivalence, linear probe counts and lifetimes, the energy argument, proximal bounds, the residual certificate and the conditional claim about repeated views. They establish mathematical implications under the hypotheses in the files. They do not validate compiler correctness, cryptographic composition, device timing, entropy or the stored observations.

## Rebuild the paper

The paper uses pdfLaTeX, newtx, booktabs, tabularx, geometry, caption and other standard TeX Live packages. The figures are included. Run from the directory below.

```sh
cd docs/papers/syndropil
python3 -B inventory.py
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
```

To regenerate the figures, install the pinned ReportLab dependency in `requirements.txt` and run `python3 -B charts.py` before compiling. The manuscript is `main.tex`. Appendix F, `frequency.tex` and `live.tex`, describes the frequency checks, Prony inversion, Fourier and Walsh controls, causal convolution and local gluing.

## Optional cryptographic and systems experiments

The Ristretto controls require libsodium. The small hidden fold uses `python3 -B scripts/epoch27/syndropil/private_readout_fold.py`. Its `--baseline` comparison and `trit_registration.py --large` require nightly Cargo with script support and locally available dependencies specified in `consumer_bridge.rs`. The Python controls are variable-time research examples. Other numerical controls may require NumPy. Reproduction instructions in each script specify the assumptions and any additional data.

The source tree preserves excerpts of the public engine, encrypted client and prover for inspection. The full model workloads require a compatible workshop checkout, matching Rust dependencies, the specified PTQ1_0 model, a trusted model pin and sufficient local resources. The portable implementation used rustc 1.99.1. The replay modes require AVX-512 VNNI and Linux. The source archive is not a full distribution of the workspace, third-party model files, hardware images or private traces.

## Index, provenance and rights

The CSV at `docs/papers/syndropil/experiments.csv` links each entry to its source path. `record-sha256.txt` fingerprints the underlying research records as observed at collection, including records outside this selection. Entries beginning with `zkml-research/` refer to revision `7c51d9fc82b84132cb63fd150ed97344a988fde4` of that project. Other paths refer to the winter workshop. Part of the workshop evidence was first assembled at revision `e8594ef52`, with follow-up code and new tests included in this release. The archive's own `SHA256SUMS` covers all other bundled files. Records are selected by evidence availability. Shared fixtures are identified throughout. This is not a count of independent replications.

Existing source notices remain applicable. No license to third-party models, data, papers or dependencies is implied. Research and AI assistance are acknowledged in the manuscript. This working paper has not been independently peer reviewed.
