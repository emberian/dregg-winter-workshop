# Succinct Checking of Lean 4 Proofs: From Satisfied Constraints to Derivations and Set Models

Ember Arlynx (ember@ember.software, ORCID 0009-0002-3750-9516). Predominantly AI-generated work (IACR AI Policy designation); the
paper's last section has the disclosure.

| File | What it is |
|---|---|
| `main.tex`, `appendix.tex`, `refs.bib`, `figures/`, `abbrvunsrt.bst` | the paper |
| `generated_theorems.tex` | the 28 statements of Appendix A, printed from the compiled modules by `ExtractTheorems.lean` through `PaperImports.lean` |
| `numbers.tex` | the coverage and cost summaries, written by `summarise.py` from `data/` |
| `data/` | the samples, the outcome of every declaration, every argument, and the instruction counts; `summarise.py` says what each file is |
| `verify_paper_claims.py` | compares the statements and the numbers with their sources |
| `PLAN.md`, `TERMS.md` | the argument in one page; the paper's word for each name of the development |

## Build

In the checkout or the unpacked ZIP, change to `docs/papers/zklean-dependent-types`.
Use Python 3.9 or later, Git (for `hash-object`, no checkout needed), and the
pinned Lean 4.37.1 toolchain including Lake. With the toolchain installed,
the ZIP needs no network. The first build compiles the imported libraries.
Typesetting separately requires TeX Live with the fonts and packages in `main.tex`.

    python3 check.py
    python3 check.py --bundle succinct-lean4-checking.zip

The second command checks first and writes a source ZIP. It includes the
import closure recorded in `generated_theorems.tex`, with local Lake projects
for Dsig and PanZk. It omits compiled files. Extract into an empty directory
and repeat the check there. From the extracted root, `sha256sum -c SHA256SUMS`
checks the contents independently of Lean.

For typesetting and individual checks

    pdflatex main && bibtex main && pdflatex main && pdflatex main
    python3 verify_paper_claims.py --offline
    python3 verify_paper_claims.py            # builds the Lean modules (Lean 4.37.1)

## Repeat the measurements

The archive checks the reported aggregates against captured data. It includes the
exporter and benchmark driver for reference. Running the benchmark requires
the full repository and its build dependencies. The following commands illustrate
a single-process replay. Timings and budget outcomes depend on the machine.
From the repository root, after `scripts/emit-all --for panzk-zkvm`:

    export DSIG_THREADS=8
    cd panzk/lean
    tail -n +2 ../../docs/papers/zklean-dependent-types/data/zkpi.tsv | cut -f1 > NAMES.txt
    lake build zklean-bench-export
    lake env .lake/build/bin/zklean-bench-export --census ../benchmarks/zklean_reproducible/CensusImports.lean \
        census.export samples.tsv --names NAMES.txt --sample Init 1000
    awk -F '\t' '$3 == "present" && ($4 == "def" || $4 == "thm") {print $1}' samples.tsv | sort -u > TARGETS.txt
    cargo build --locked --profile measure -p panzk-zkvm --example zklean_reproducible_bench
    ../../target/measure/examples/zklean_reproducible_bench --regime cone --export census.export --env cone-only --targets-file TARGETS.txt \
        --native-log native.log --tsv declarations.tsv --budget-gb 16 --budget-s 600 --skip-prove
    ../../target/measure/examples/zklean_reproducible_bench --regime cone --export census.export --env cone-only --targets-file TARGETS.txt \
        --native-targets-only --native-log native.log --prove targets --proof-log proofs.tsv --budget-gb 64 --budget-s 1800

`NAMES.txt` is the first column of zkPi's `data/stdlib_times_lean4.csv` (`github.com/emlaufer/zkpi`, commit `c65fc443`, MIT licence);
`data/zkpi.tsv` holds that file's outcomes. A run that passes a budget logs the declaration and exits with status 3; run it again to go on.
