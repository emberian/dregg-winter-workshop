# Region Programs and Virtual Witness Layouts on a Binary-Field Prover

Ember Arlynx · ember@ember.software · ORCID 0009-0002-3750-9516

The manuscript is predominantly AI-generated. The submission metadata is a draft.
The standalone archive contains the article, the complete Lean source closure,
the C byte primitives used by the ELF loader, two executable images, four
recorded mapped invocations, three RV64IMC inputs and the record used to
generate the tables and theorem statements.

## Reproduce from the standalone archive

Use a Linux build host with Lean 4.37.1 installed under the exact toolchain name
in "lean-toolchain", a C compiler with system headers, Python 3.10 or later,
pdfLaTeX with newtx, microtype, titlesec and booktabs, and Poppler's pdftotext.
Extract into an empty directory. No Git checkout or Lake dependency fetch is
needed. A first build compiles the proof dependencies from source.

~~~sh
mkdir replay
python3 -m zipfile -e skew-mosaic-zkvm.zip replay
cd replay/skew-mosaic-zkvm
sha256sum -c SHA256SUMS
lake build +PaperImports
python3 -B check.py
~~~

The explicit Lake command is optional. The checker starts with that same target.
The extractor and benchmark driver are both registered library roots.
Use the following pair of commands when only the build host has Lean.
Copy the resulting JSON to the typesetting host, which needs the unpacked
archive or the matching paper sources.

~~~sh
python3 -B check.py --lean-only --out build
python3 -B check.py --typeset-from build/replay.json --out typeset
~~~

A successful cold replay compares the complete recomputed record, including
the key and witness digests, with the archived JSON. It checks the generated
TSV and TeX files byte for byte. The typesetting command reads that record
without invoking Lean. Three passes resolve references. The final log must
list every theorem exactly once and have no warnings, missing glyphs or box
diagnostics. The PDF check rejects clashes detected with pdftotext -bbox.
The rebuilt PDF is in the output directory. TeX distributions can differ in
the bytes of their PDF output.

## Evidence and units

* PaperImports.lean imports ExtractTheorems and the theories of Appendix A.
  Each quoted declaration must be a theorem in its named module. Lean prints
  its signature and collects its transitive axioms. Only propext,
  Classical.choice and Quot.sound are admitted.
* PaperBench.lean executes the three registrations. It emits whole countdowns
  at 0, 3 and 250 ticks and segments of 100, 100 and 50 ticks. The checked
  fixture executes the emitted Surface ELF and exercises early and late exits.
* The sBPF guest is the mapped v3 call and memory program. All four input
  records must contain the registered image. The driver replays their steps,
  checks the post-state and region equations and verifies the encoded key.
* RV64IMC runs each input under both schedules of a single registration.
  Expanding visits must give identical instruction rows. Each trace passes the
  machine replay check before its witness is encoded.
* Each group in replay.json gives active visits, 64-bit words per visit,
  AND rows per visit and multiplication rows per visit. The checker derives
  benchmarks.tsv and all three TeX inputs for the costs from these groups and
  the encoded byte lengths. RAM counts operations. A dash means the metric
  does not apply. SHA-256 covers the complete encoded files. The replay
  measures structural costs. It does not use a timer.

## Regenerate in the source repository

Run on a build host from a clean checkout with the pinned packages in
solana-lift/lean/.lake/packages. If the executable inputs are absent, generate
the corresponding jobs from the repository root first.

~~~sh
scripts/emit-all solift/sbpf-cfg
scripts/emit-all rvlift/cfg-guest
cd docs/papers/skew-mosaic-zkvm
lake build +PaperImports
python3 -B check.py --out build --bundle skew-mosaic-zkvm.zip
~~~

To produce only a fresh record for an editorial change, run
"python3 -B check.py --extract --out build" on the build host.
Use "python3 -B check.py --typeset-from build/replay.json --refresh" to
update the tracked appendix and TSV in the source project. Review the
measurement changes before updating the text. Packaging requires every
source and input to match the build record, including the pinned dependency
files and the generated guest images. The archive places the loaded Lean
modules in a single source tree and retains the Trjitt package name for
its native interpreter symbols. It carries no compiled Lean modules.

"bash run_benchmarks.sh" is the proof and measurement check without TeX.
"python3 -B verify_paper_claims.py --offline --record build/replay.json"
checks a saved record against all source and input digests and the generated
files. In a checkout it also checks the tracked sources against HEAD or
the revision given by --rev. Supply --tex-log with a finished main.log
to include the TeX checks.

The source repository also contains separate prover integration tests.
After generating their inputs, run these from its root.

~~~sh
cargo test --locked -p dsig-slab --test surface_programs surface_tick_walk_proves_under_one_key
cargo test --locked -p dsig-slab --test sbpf_cfg sbpf_cfg_four_mapped_paths
cargo test --locked -p dsig-slab --test rv_cfg cfg_torture_one_elf
~~~

The independent material on accumulation, masking, specialisation and
hardware calibration is preserved in the earlier source archive at
revision 6fc844a174. The current tables use only the executions listed above.
