"""Collect exactly the transitive Lean sources needed to reproduce the paper."""
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / "dsig-v2/lean"

def collect(out):
    names = []
    def visit(name):
        if name in names:
            return
        src = LEAN / (name + ".lean")
        for dep in re.findall(r"^import (Dsig\.[\w.]+)",src.read_text(),re.M):
            visit(dep.replace(".", "/"))
        dest = out / "lean" / (name + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
        names.append(name)
    visit("Dsig/Crypto/SmallWoodSampling")
    (out / "modules.txt").write_text("\n".join(names)+"\n")
    for path in ["check.py", "expected.txt", "README.md", "main.typ", "figure.py", "hankel.svg", "costs.svg", "requirements.txt"]:
        if (HERE/path).exists():
            shutil.copyfile(HERE/path, out/path)
    shutil.copyfile(LEAN/"lean-toolchain", out/"lean/lean-toolchain")
    shutil.copyfile(ROOT/"scripts/SmallWoodVectors.lean", out/"lean/SmallWoodVectors.lean")
    for path in ["exit_smallwood.py", "hankel_schedule.py"]:
        shutil.copyfile(ROOT/"dreggference/scripts"/path, out/path)
    for package in ["dsig-v2","dreggference"]:
        for license in ["LICENSE-MIT","LICENSE-APACHE"]:
            shutil.copyfile(ROOT/package/license, out/(package+"-"+license))

if __name__ == "__main__":
    collect(Path(sys.argv[1]))
