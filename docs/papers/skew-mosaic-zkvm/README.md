# Region Programs and Virtual Witness Layouts on a Binary-Field Prover

Ember Arlynx (ember@ember.software, ORCID 0009-0002-3750-9516). Predominantly
AI-generated work; the paper's last section has the disclosure.

The article source is `main.tex`. The statements of its Appendix A come from
`generated_theorems.tex`. The published inputs to Table 1 are in
`benchmarks.tsv`. The metadata in `hexagon_meta.json` is a draft. No
confirmation or publication action is implied by the sponsor or license fields.

The witness layout follows Magnetar (Setty, Cryptology ePrint Archive 2026/2423,
Sections 5.2 to 5.4: MosaicPCS, Virtual Spartan, BinaryRouter). The composition
of passes with mismatched boundaries follows `Towers.Skew.Composition`
(Rideau, arXiv:2612.24412, github.com/fare/towers). The division of an
execution into segments proved in data-parallel circuits is that of Ceno
(Liu et al., Cryptology ePrint Archive 2024/387).

## Reproduce the paper

Work in a clean checkout of the paper revision. The package uses Lean 4.37.1,
the existing projects and the package directory of `solana-lift/lean`.
Build on a Lean build host with access to the repositories pinned in
`lake-manifest.json`. Python 3.10 or later and a TeX distribution with
newtx and csvsimple-l3 are sufficient for the remaining steps.

```sh
cd docs/papers/skew-mosaic-zkvm
python3 verify_paper_claims.py
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
python3 verify_paper_claims.py --offline --tex-log main.log
```

On a fresh host, fetch the pinned Lake packages first with `lake build
extract-theorems`. No toolchain binaries or compiled Lean modules are stored
in the paper directory. If the checkout has newer dependency sources than
the article, check out the commit that introduced the current
`generated_theorems.tex` to reproduce that version.

The default audit compares the inventory, printed macros, source hashes
and package files with HEAD, builds the explicit import roots, and
compares the complete output of the extractor with the saved bytes. It
rejects declarations owned by a different module, non-theorems and
transitive axioms beyond the three listed in the paper. An imported source
in a Git dependency is checked at the revision named by the committed Lake
manifest. The Lean distribution itself is pinned by `lean-toolchain`.
As with any Lake build, use a trusted compiler and build cache.

`--offline` skips Lake and requires the pinned dependency checkouts locally.
It checks recorded evidence, not a fresh proof build. `--replay-only` is
the complementary operation for a build service that overlays source files
on an older Git checkout. Run both parts against the same sources.
`--rev COMMIT` selects the Git tree for comparison. `--tex-log` checks the
one-per-box expansion markers. Inspect the rendered document as well.

To update quotations, change the single inventory in `ExtractTheorems.lean`.
Keep the imports of `PaperImports.lean` in sync with that list. This registered
module runs in the normal frontend so that all extensions load before
pretty printing. From the package directory on a build host, regenerate the TeX with

```sh
python3 -B - <<'PY'
import subprocess
import verify_paper_claims as v
targets = v.inventory()
subprocess.run(["lake", "build", *sorted({"+" + m for _, m, _ in targets})], check=True)
data = subprocess.check_output(["lake", "exe", "extract-theorems"])
v.parse(data.decode(), targets)
v.TEX.write_bytes(data)
PY
python3 verify_paper_claims.py --replay-only
```

Run the complete audit on the resulting commit. A changed hypothesis
requires editorial review even when the extractor succeeds.

## Reproduce the measurements

Use the same revision for the binaries and fixtures. Run the repository's
artifact emitter before building test binaries. The following commands
describe preparation on the corresponding Linux build hosts, outside any
timed interval. Use the repository's build service where applicable.

```sh
scripts/emit-all rvlift/cfg-wit0 rvlift/cfg-wit1 rvlift/cfg-wit2 solift/sbpf-cfg panzk/sbpf-zk-exec
cargo test --locked --profile measure -p dsig-slab --lib --test rv_cfg --test sbpf_cfg --no-run
cargo build --locked --profile measure -p dsig-vulkan --example binpcs_gpu_bench
(cd dsig-v2/crates/dsig-solana-sbf && cargo build-sbf --arch v3 -- --locked)
cargo test --manifest-path dsig-v2/crates/dsig-solana-sbf/Cargo.toml --locked --release --test sbpf_zk_settlement_cu --no-run
```

The Vulkan example is needed on the two GPU hosts. The last two commands
are specific to the settlement test. The default lookup accepts one
matching executable per test in the corresponding profile. Set
`SLAB_TEST`, `RV_TEST`, `SBPF_TEST`, `GPU_BENCH`, `SBF_TEST` and
`DSIG_SOLANA_SBF_SO` to explicit paths when using separate build outputs.
Use a clean tree and retain the build logs. The runner records the Git
checkout and each executable's SHA-256 separately. A digest identifies a
file and does not establish how it was built.

On each host, run from the repository root, retaining standard error for
the raw records. Use `--host` with the logical host name if needed.
The script checks the reported GPU and requires exact CPU/GPU parity.
Locke uses a Linux environment with the RTX 3080 exposed to Vulkan.
A software adapter or a missing Vulkan device fails the run. On persvati
use an isolated core 2 with `bench-mode` on PATH or set `BENCH_MODE`.
The runner sets one thread and counts user instructions and cycles for
the entire test process. The RV process includes all three inputs,
other profiles and refusal controls. Direct and Virtual share one process
whose counters appear on the Virtual row.

```sh
paper=docs/papers/skew-mosaic-zkvm
"$paper/run_benchmarks.sh" --self-test
"$paper/run_benchmarks.sh" > "$paper/live.tsv" 2> "$paper/measurements.log"
```

For a single suite pass `--suite mosaic`, `rv`, `sbpf`, `l1` or `gpu`.
Append additional successful runs with just one TSV header. Rebuild the
article with the new `live.tsv` alongside it. Remove it to recover the
original table. If many samples are needed, typeset a single trial at a
time. No rows are written on a failed command. The first two time columns
mean prove/verify for Interest, prove only for Settle and commit/open for
GPU and PCS. All are milliseconds. A dash is missing or inapplicable.

The `source_fields` column names counts inferred from the fixture and its
assertions rather than sampled during execution. For revision `14cda3bff`
the evidence is in `dsig-v2/crates/dsig-slab/src/virtual_mosaic.rs`,
`src/skew_mosaic.rs`, `tests/rv_cfg.rs`, `tests/sbpf_cfg.rs` and
`solana-lift/lean/SolanaLift/Cfg/Interest.lean`. Recheck these counts when
changing the fixtures. The archived calibration inputs come from
`dsig-v2/lean/Dsig/Cost/Timing.lean` (runHead) and `Cost/Solana.lean`
(run16). The archived RV measurements below were read from one successful
`cfg_torture_one_elf` run at that revision. The prover draws fresh randomness.

```text
43 regions, steps [114, 148, 144], 512 RAM slots
input 0: 9 public bytes, 667688 proof bytes
input 1: 10 public bytes, 670592 proof bytes
input 2: 11 public bytes, 667272 proof bytes
```

The Interest row is a second test-profile observation from a five-test
sBPF run against 335176772 with 54 files overlaid. It is not a clean
checkout timing. Its captured lines were

    interest active_twist=40 stack=37 capacity=64 final_reads=2
    SbpfCfg Hiding(Everyday80) cu=264 committed_words=16384 proof_bytes=205432 prover=154.477436ms verifier=23.815644ms

The table rounds those times to three decimal places. Direct and Virtual count the packed direct table before any further PCS
padding, excluding separate owner tables. Stitch counts allocated words.
