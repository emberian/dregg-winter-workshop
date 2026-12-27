#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check that the paper says what its sources give.

  python3 verify_paper_claims.py              statements from the compiled Lean modules, and the numbers
  python3 verify_paper_claims.py --offline    the numbers and the source text alone (no Lean)
  python3 verify_paper_claims.py --write      extract the statements anew

The Lean part builds the modules and the printer, extracts every statement and compares the result byte for byte with
generated_theorems.tex. No mode repeats a measurement.
"""
import re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def need(ok, why):
    if not ok:
        sys.exit("FAILED: " + why)


subprocess.run([sys.executable, "summarise.py", "--check"], cwd=HERE, check=True)
boxes = (HERE / "generated_theorems.tex").read_text()
if "--offline" not in sys.argv:
    mods = re.findall(r"`(PanZk\.ZkLean\.\w+), `", (HERE / "ExtractTheorems.lean").read_text())
    subprocess.run(["lake", "build", *dict.fromkeys(mods)], cwd=HERE / "../../../panzk/lean", check=True)
    subprocess.run(["lake", "build", "extract-theorems"], cwd=HERE, check=True)
    new = subprocess.check_output(["lake", "exe", "extract-theorems"], cwd=HERE).decode("utf-8")
    if "--write" in sys.argv:
        (HERE / "generated_theorems.tex").write_text(new)
        boxes = new
    need(new == boxes, "generated_theorems.tex differs from the compiled modules; --write replaces it")
listed = re.findall(r"^% theorem (\w+) (\S+) (\S+) \[(.*)\]$", boxes, re.M)
need(len(listed) == 34, f"{len(listed)} statements, expected 34")
need(len({label for label, *_ in listed}) == len({name for _, _, name, _ in listed}) == len(listed),
     "duplicate theorem or box label")
for _, _, name, axioms in listed:
    need(set(axioms.split(",")) <= {"", "propext", "Classical.choice", "Quot.sound"}, f"{name} uses {axioms}")
appendix, main = (HERE / "appendix.tex").read_text(), (HERE / "main.tex").read_text()
calls = re.findall(r"\\Lean(\w+)", re.sub(r"%.*", "", appendix))
commands = re.findall(r"^\\newcommand\{\\Lean(\w+)\}\{\\begin\{leanbox\}\n.*?^\\end\{leanbox\}((?:\\Lean\w+)*)\}$",
                      boxes, re.M | re.S)
labels = [label for label, *_ in listed]
need([label for label, _ in commands] == labels, "box definitions differ from the theorem inventory")
more = {label: re.findall(r"\\Lean(\w+)", tail) for label, tail in commands}
need(all(k in more and not more[k] for tail in more.values() for k in tail), "invalid nested appendix box")
need([k for label in calls for k in [label, *more.get(label, [])]] == labels,
     "the appendix does not print every statement once, in order")
last = {n.split(".")[-1] for _, _, n, _ in listed}
table = main[main.index("\\label{tab:results}"):main.index("\\end{table*}", main.index("\\label{tab:results}"))]
for n in re.findall(r"\\lean\{([^}]*)\}", table):
    need(n.replace("\\_", "_") in last, f"the table of results names {n}, which the appendix lacks")
abstract = main[main.index("\\textbf{Abstract.}"):main.index("\\section{Introduction}")]
print(f"{len(listed)} statements; abstract about {len(re.sub(chr(92)*2 + '[A-Za-z]+', ' x ', abstract).split())} words")
