# Hankel challenges for cooperative degree enforcement

Ember Arlynx, 15 December 2026, preprint 0.1.0

This is the source and verification material for a study of two interactive
checks associated with SmallWood+. It does not implement a payment system
or establish end-to-end soundness of a noninteractive argument.

## Reproduce the results from the extracted archive

Install Python 3.11 or later and the Lean toolchain in `lean/lean-toolchain`
(Lean 4.37.0-rc2). With the toolchain installed, the checks use no network
services, workshop checkout, prebuilt workshop artifacts, Mathlib or
external Python packages. From the directory containing this file, run

```sh
python3 -B check.py
```

The checker compiles the 19 modules in `modules.txt` in dependency order
with one Lean worker, then runs the vector comparison and the two arithmetic
experiments. The seven modules under `lean/Dsig/Crypto` use standard-axiom
checks and treat warnings as errors. The checker needs a temporary directory
and deletes only its own temporary build artifacts. Run with assertions enabled.
`expected.txt` records the reference output. Times are not part of the checks.

For a short arithmetic-only run use `python3 -B exit_smallwood.py --team`
and `python3 -B hankel_schedule.py`. The latter prints counts for four
implementation choices. Strip width 0 means the recursive split. Other
numbers give input strip widths for the binary Chinese remainder algorithm.
XOR totals include the printed setup counts. They exclude one common mask
XOR per answer word. Each cost is for the receiver only. The final lines
recalculate the three conditional sampling bounds exactly before converting
to bits for display.

## Where to read the proofs

The names below are in the namespace `Dsig.Crypto.SmallWood`.

| Claim | Lean source and declaration |
|---|---|
| Field | SmallWoodField, `Field16.irreducible` |
| Uniform output on a fixed nonzero input | SmallWoodHankel, `fiber` |
| Degree reduction | SmallWoodDegree, `one_subset` and `degree_bound` |
| Projection | SmallWoodTeam, `helper_bound` and `two_stage` |
| Arbitrary openable subsets | SmallWoodExtract, `team_extraction` |
| Adaptive attempts | SmallWoodRetries, `Retry.adaptive`, `Retry.original`, `Retry.expanded` |
| Query sampling | SmallWoodSampling, `Sampling.shared_sample`, `Sampling.original_misses`, `Sampling.single`, `Sampling.repeated` |

The two-stage demonstration uses synthetic field words. The random seeds
in the executable checks are reproducible test inputs. Uniform challenges
in the proofs are quantified by exact counting over finite lists. The
mathematical objects do not inherit their distribution from the test RNG.

## Rebuild the paper

The diagrams are included. Use Typst 0.15.1 with its bundled fonts.

```sh
typst compile --jobs 2 main.typ hankel-challenges.pdf
```

Only redrawing the illustrations needs ReportLab. In a Python environment
with the optional package in `requirements.txt`, run `python3 figure.py`
before running Typst. Creation of the paper, code and numerical checks
involved AI assistance. The paper reports the formal and empirical scopes
separately.

The software includes material from the Dsig and Dreggference components.
Their respective MIT and Apache-2.0 notices are included in the archive.

## Within the workshop checkout

Run `scripts/check-smallwood` to use warm imports. The local packaging command
`python3 docs/papers/hankel/deposit.py` builds the PDF and source archive
under `output/pdf/hankel-challenges-v0.1.0/`. It performs no upload.
