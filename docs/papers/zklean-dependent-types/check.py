#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the article and optionally write a standalone, reproducible source ZIP."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PAPER = HERE.relative_to(ROOT)
FILES = """
README.md PLAN.md TERMS.md check.py verify_paper_claims.py summarise.py
main.tex appendix.tex numbers.tex generated_theorems.tex refs.bib abbrvunsrt.bst
figures/preamble.tex figures/collapse.tex figures/pipeline.tex
data/before.tsv data/declarations.tsv.gz data/init_total.txt data/proofs.tsv
data/reference.tsv data/riscv.tsv data/rvlift.tsv data/samples.tsv data/zkpi.tsv
ExtractTheorems.lean PaperImports.lean lakefile.lean lean-toolchain
""".split()
CONTEXT = """
LICENSE
panzk/benchmarks/zklean_reproducible/measure_paper.py
rvlift/guests/src/bin/lean_prop.rs
dsig-v2/crates/dsig-slab/tests/rv_key.rs
panzk/benchmarks/zklean_reproducible/CensusImports.lean
panzk/benchmarks/zklean_reproducible/ExportLean4.lean
panzk/crates/panzk-zkvm/examples/zklean_reproducible_bench.rs
""".split()


def sources():
    # Preserve the import paths printed by Lean. Only these two libraries occur
    # in this paper, so the extracted projects need no other Lake dependencies.
    files = {str(PAPER / name): (HERE / name).read_bytes() for name in FILES}
    files.update({name: (ROOT / name).read_bytes() for name in CONTEXT})
    for package, lib, deps in (("dsig-v2", "Dsig", ""),
                               ("panzk", "PanZk", '\n[[require]]\nname = "dsig"\npath = "../../dsig-v2/lean"\n')):
        prefix = package + "/lean/"
        config = f'name = "{lib.lower()}"\n\n[[lean_lib]]\nname = "{lib}"\n{deps}'
        files[prefix + "lakefile.toml"] = config.encode()
        files[prefix + "lean-toolchain"] = files[str(PAPER / "lean-toolchain")]
    boxes = files[str(PAPER / "generated_theorems.tex")].decode()
    paths = re.findall(r"^% source (\S+) ([0-9a-f]{40})$", boxes, re.M)
    if not paths or len(paths) != len(set(p for p, _ in paths)):
        raise ValueError("missing or duplicate source inventory")
    for path, expected in paths:
        if not path.startswith(("dsig-v2/lean/Dsig/", "panzk/lean/PanZk/")) or ".." in Path(path).parts:
            raise ValueError(f"unmapped import {path}")
        data = (ROOT / path).read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data, usedforsecurity=False)
        if blob.hexdigest() != expected:
            raise ValueError(f"{path} differs from the source pinned by the extractor")
        files[path] = data
    for path, data in files.items():
        if re.search(rb"-[x]bus|dregg-[b]urst|/[U]sers/", data):
            raise ValueError(f"{path} names a private path")
    files["README.md"] = (f"# Succinct Checking of Lean 4 Proofs\n\n"
                          f"Run `cd {PAPER}` and follow the README there. "
                          "Use `python3 check.py` for the full check.\n").encode()
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(files[p]).hexdigest()}  {p}\n"
                                  for p in sorted(files)).encode()
    print(f"Bundling {len(paths)} Lean dependencies")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, metavar="ZIP")
    args = parser.parse_args()
    subprocess.run([sys.executable, "verify_paper_claims.py"], cwd=HERE, check=True)
    if args.bundle:
        files = sources()
        with zipfile.ZipFile(args.bundle, "w") as out:
            for name, data in sorted(files.items()):
                info = zipfile.ZipInfo("succinct-lean4-checking/" + name)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                out.writestr(info, data, zipfile.ZIP_DEFLATED)
        print(f"Wrote {args.bundle}")


if __name__ == "__main__":
    main()
