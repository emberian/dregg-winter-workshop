"""Run the HOL DAG census on the seven public articles from math-hol.md.

Link the in-tree checker directly with rustc. Reuse the example's exact article
parser and slice builder, omitting its unrelated proving and CLI branches.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CRATE = ROOT / "panzk/crates/panzk-zkvm"
NAMES = "add mult factorial divides divides-gcd prime fibonacci".split()


def source():
    sample = (CRATE / "examples/hol_library.rs").read_text()
    parser = sample[sample.index("#[derive(Clone, Debug)]\nenum O"):sample.index("fn main()")]
    files = sample[sample.index("    for file in files {"):sample.index("        for line in article.lines()")]
    files = files[:files.index("        if !queries.is_empty()")]
    lines = sample[sample.index("        for line in article.lines()"):sample.index("        assert!(s.is_empty());")]
    slicer = sample[sample.index("struct Slice<'a>"):sample.index("fn slice(d: &Dag")]
    return (Path(__file__).with_suffix(".rs").read_text()
            .replace("@CHECKER@", str(CRATE / "src/zkhol.rs"))
            .replace("// @ARTICLE@", parser + slicer)
            .replace("// @REPLAY@", files + lines + "assert!(s.is_empty()); }"))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--theories", type=Path, default=Path.home() / "dev/opentheory/data/theories")
    opt = cli.parse_args()
    files = [opt.theories / f"natural-{n}-thm/natural-{n}-thm.art" for n in NAMES]
    with tempfile.TemporaryDirectory() as folder:
        main = Path(folder) / "math_sharing.rs"
        exe = main.with_suffix("")
        main.write_text(source())
        flags = []
        if "pub use incremental::CheckedDag;" in (CRATE / "src/zkhol.rs").read_text():
            flags = ["--cfg", "checked_dag"]
        subprocess.run(["rustc", "--edition=2024", "-C", "codegen-units=1", "-O",
                        *flags, str(main), "-o", str(exe)], check=True)
        subprocess.run([str(exe), *map(str, files)], check=True)
