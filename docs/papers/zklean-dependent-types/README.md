# Succinct Checking of Lean 4 Proofs: From Satisfied Constraints to Derivations and Set Models

Ember Arlynx (ember@ember.software, ORCID 0009-0002-3750-9516). Predominantly AI-generated work (IACR AI Policy designation); the
paper's last section has the disclosure.

| File | What it is |
|---|---|
| `main.tex`, `appendix.tex`, `refs.bib`, `figures/`, `abbrvunsrt.bst` | the paper |
| `generated_theorems.tex` | the 24 statements of Appendix A, printed from the compiled modules by `ExtractTheorems.lean` through `PaperImports.lean` |
| `numbers.tex` | every number of Sections 7 and 8, written by `summarise.py` from `data/` |
| `data/` | the samples, the outcome of every declaration, every argument, and the instruction counts; `summarise.py` says what each file is |
| `verify_paper_claims.py` | compares the statements and the numbers with their sources |
| `PLAN.md`, `TERMS.md` | the argument in one page; the paper's word for each name of the development |

## Build

    pdflatex main && bibtex main && pdflatex main && pdflatex main
    python3 verify_paper_claims.py --offline
    python3 verify_paper_claims.py            # builds the Lean modules (Lean 4.37.1)

## Repeat the measurements

From the repository root, after `scripts/emit-all --for panzk-zkvm`:

    cd panzk/lean && lake build zklean-bench-export
    lake env .lake/build/bin/zklean-bench-export --census ../benchmarks/zklean_reproducible/CensusImports.lean \
        census.export samples.tsv --names NAMES.txt --sample Init 1000
    cargo build --locked --profile measure -p panzk-zkvm --example zklean_reproducible_bench
    zklean_reproducible_bench --regime cone --export census.export --env cone-only --targets-file TARGETS.txt \
        --native-log native.log --tsv declarations.tsv --budget-gb 16 --budget-s 600 --skip-prove
    zklean_reproducible_bench --regime cone --export census.export --env cone-only --targets-file TARGETS.txt \
        --native-targets-only --native-log native.log --prove targets --proof-log proofs.tsv --budget-gb 64 --budget-s 1800

`NAMES.txt` is the first column of zkPi's `data/stdlib_times_lean4.csv` (`github.com/emlaufer/zkpi`, commit `c65fc443`, MIT licence);
`data/zkpi.tsv` holds that file's outcomes. A run that passes a budget logs the declaration and exits with status 3; run it again to go on.
