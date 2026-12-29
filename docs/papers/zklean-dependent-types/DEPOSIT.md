# Deposit description

**Title.** Succinct Checking of Lean 4 Proofs: From Satisfied Constraints to Derivations and Set Models
**Author.** Ember Arlynx (ORCID 0009-0002-3750-9516)
**Version.** v0.3.1, 29 December 2026
**Licence.** CC BY 4.0

**DOI.** https://doi.org/10.5281/zenodo.25741620
**All versions.** https://doi.org/10.5281/zenodo.25741159

## Files

| File | Bytes | SHA-256 |
|---|---|---|
| `succinct-lean4-checking-v0.3.1.pdf` | 296,390 | `ff6f608efeab160dc117ca642f030206a1f3819e3de8f8b1eba6f2fb8fcd3bf4` |
| `succinct-lean4-checking-v0.3.1.zip` | 2,641,097 | `a4e8efa0ea95dbdb6de9685738a6d204b8a9b826f980132530263852734941cc` |

Both were made from commit `a56c12fcd318`: the PDF by `pdflatex`, `bibtex`, `pdflatex`, `pdflatex`, and the ZIP by the
bundling step of `check.py` (`sources()`), which checks the 221 pinned Lean sources and the absence of private paths.
`python3 verify_paper_claims.py` passed at that commit on a build box: the 36 statements extracted anew equal
`generated_theorems.tex` byte for byte.

To print a version's own DOI in its title block, open the new-version draft first
(`zenodo new-version <published id> --state ...`), put its reserved DOI in `main.tex`, land, and then build the files.

## Earlier versions

| Version | DOI | Commit | Note |
|---|---|---|---|
| v0.3.0, 29 December 2026 | https://doi.org/10.5281/zenodo.25741160 | `22a0a951a352` | Its account of Ix was wrong in places and was replaced in v0.3.1 by a short one. Its PDF does not print a DOI. |

Version 0.2.0 (27 December 2026) was not deposited.
