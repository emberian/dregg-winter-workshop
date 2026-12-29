# Deposit description

**Title.** Succinct Checking of Lean 4 Proofs: From Satisfied Constraints to Derivations and Set Models
**Author.** Ember Arlynx (ORCID 0009-0002-3750-9516)
**Version.** v0.3.0, 29 December 2026
**Licence.** CC BY 4.0

**DOI.** https://doi.org/10.5281/zenodo.25741160
**All versions.** https://doi.org/10.5281/zenodo.25741159

## Files

| File | Bytes | SHA-256 |
|---|---|---|
| `succinct-lean4-checking-v0.3.0.pdf` | 296,356 | `dcb8b167942fb4963acc42a6d4ec7187ba3ed853bd2e91e6bb872d096df68c67` |
| `succinct-lean4-checking-v0.3.0.zip` | 2,641,270 | `6c4351b2ef90ed7b097534fffcb6a8dc93e5e201d97f5e509fa0d1e646a4ebd3` |

Both were made from commit `22a0a951a352`: the PDF by `pdflatex`, `bibtex`, `pdflatex`, `pdflatex`, and the ZIP by the
bundling step of `check.py` (`sources()`), which checks the 221 pinned Lean sources and the absence of private paths.
`python3 verify_paper_claims.py` passed at that commit on a build box: the 36 statements extracted anew equal
`generated_theorems.tex` byte for byte.

The deposited PDF does not print its own DOI. For the next version, open the new-version draft first
(`zenodo new-version 25741160 --state ...`), put its reserved DOI in the title block, and then build the files.

Version 0.2.0 (27 December 2026) was not deposited.
