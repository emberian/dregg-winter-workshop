"""Replay the same seven public inputs as math_sharing.py with a compact FSUB table."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "dreggference/scripts"))
from math_sharing import NAMES, source


def main():
    # Reuse the local OpenTheory reader and the same in-tree Rust kernel.
    sample = source()
    header = sample[:sample.index("struct Slice<'a>")]
    start = sample.index("fn main() {") + len("fn main() {")
    reader = sample[start:sample.index("    let d = b.finish();", start)]
    probe = Path(__file__).with_suffix(".rs").read_text()
    theories = Path.home() / "dev/opentheory/data/theories"
    files = sys.argv[1:] or [theories / f"natural-{n}-thm/natural-{n}-thm.art" for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        main = Path(tmp) / "hol_support.rs"
        exe = main.with_suffix("")
        main.write_text(header + probe.replace("// @READER@", reader))
        subprocess.run(["rustc", "--edition=2024", "-Aunused-imports", "-Ccodegen-units=2", "-O",
                        str(main), "-o", str(exe)], check=True)
        subprocess.run([str(exe), *files], check=True, env=dict(os.environ, DSIG_THREADS="2"))


if __name__ == "__main__":
    main()
