#!/usr/bin/env python3
"""Rebuild the Lean proofs, check the measurements and typeset the article."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
STANDALONE = (ROOT / "Dsig").is_dir()
LEAN = ROOT if STANDALONE else ROOT.parents[2] / "dsig-v2" / "lean"
BENCH = ROOT / "bench"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
NAME = "well-founded-certificates"


def require(condition, why):
    if not condition:
        raise SystemExit(why)


def run(command, cwd=ROOT):
    p = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8")
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(f"{command[0]} failed ({p.returncode})")
    return p.stdout


def csv_rows(name):
    with (BENCH / (name + ".csv")).open(encoding="utf-8", newline="") as f:
        return list(csv.reader(f))[1:]


def validate_data():
    require(csv_rows("census") == [["41449", "373041", "41449"]], "wrong census")
    samples = {}
    for *case, method, sample, reps, ns in csv_rows("time"):
        key = (*case, method)
        series = samples.setdefault(key, {})
        require(sample not in series and int(reps) > 0 and int(ns) > 0, f"bad sample {key}")
        series[sample] = int(ns) / int(reps) / 1000
    cases = {(family, str(n)) for family in ["chain", "cycle", "mixed"]
             for n in (64, 256, 1024, 4096)} | {("cycle", "16384"), ("cycle", "65536")}
    for row in csv_rows("median"):
        case, times = row[:5], row[5:]
        require(tuple(case[:2]) in cases and len(times) == 4, f"bad case {case}")
        cases.remove(tuple(case[:2]))
        for method, t in zip(["one", "two", "three", "direct"], times):
            key = (*case, method)
            series = samples.pop(key, {})
            require(set(series) == set("1234567") and f"{median(series.values()):.3f}" == t,
                    f"wrong samples or median {key}")
    require(not cases and not samples, "missing or unreported cases")
    print("Recomputed 56 medians from 392 samples.")
    by_input = {}
    for family, n, sample, reps, ns in csv_rows("generation"):
        values = by_input.setdefault((family, n), {})
        require(sample not in values and int(reps) > 0 and int(ns) > 0, "bad conversion sample")
        values[sample] = int(ns) / int(reps) / 1000
    require(set(by_input) == {(f, str(n)) for f in ("chain", "cycle", "mixed")
                              for n in (64, 256, 1024, 4096)}, "missing generation data")
    for case, series in by_input.items():
        require(set(series) == set("1234567"), f"bad conversion samples for {case}")
        if case[1] == "4096":
            print(f"Conversion, {case[0]}, {case[1]} atoms: {median(series.values()):.3f} us")
    check_tables(by_input)


def check_tables(by_input):
    """Check the article's rounded cells against the archived unrounded columns."""
    def table(name):
        for line in (ROOT / name).read_text(encoding="utf-8").splitlines():
            if " & " in line:
                yield [c.strip().replace(",", "") for c in line.split(chr(92) * 2)[0].split("&")]

    if not (ROOT / "tab-time.tex").exists():
        require(not (ROOT / "main.tex").exists(), "missing timing table")
        return
    times = list(table("tab-time.tex"))
    data = csv_rows("median")
    require(len(times) == len(data), "timing row count")
    for cells, row in zip(times, data):
        family, n, m, literals, rounds, *us = row
        visits = 2 * int(n) + int(m) + int(literals)
        require(cells[:6] == [family, n, m, literals, str(visits), rounds], f"wrong case {row}")
        one, two, three, direct = map(float, us)
        expected = [one, 1000 * one / visits, two, three, direct, direct / one]
        require(len(cells) == 12, "timing column count")
        for cell, value in zip(cells[6:], expected):
            half_unit = 0.5 * 10 ** (-len(cell.partition(".")[2]))
            require(abs(float(cell) - value) <= half_unit + 1e-6, f"{row}: {cell} vs {value}")

    counts = {}
    example = (BENCH / "example.txt").read_text(encoding="utf-8").splitlines()
    rows = [line.split(",")[1:] for line in example if line.startswith("size,")]
    for family, n, _, _, method, words, public, gates, reads in rows + csv_rows("size"):
        require(int(reads) == int(public) == 2 * int(n), "public words or reads")
        counts.setdefault((family, n), {})[method] = [words, gates]
    sizes = list(table("tab-size.tex"))
    require(len(sizes) == len(counts), "size row count")
    for cells in sizes:
        key = ("example" if cells[0].startswith("program") else cells[0], cells[1])
        values = counts.pop(key)
        require(cells[2:] == values["one"] + values["two"] + values["three"], f"size for {key}")
    generated = list(table("measurements.tex"))
    require(len(generated) == 5, "conversion row count")
    for n, *entries in generated[1:]:
        expected = [f"{median(by_input[f, n].values()):.3f}" for f in ("chain", "cycle", "mixed")]
        require(entries == expected, f"conversion for {n}")
    ones = {(row[0], row[1]): float(row[5]) for row in data}
    ratios = [median(series.values()) / ones[case] for case, series in by_input.items()]
    prose = " ".join((ROOT / "measurements.tex").read_text(encoding="utf-8").split())
    require(f"range from {min(ratios):.0f} (" in prose and f") to {max(ratios):.0f} (" in prose,
            "range of conversion time over checking time")
    print("Article timing and circuit size tables agree with the data.")


def proof_files():
    for name in ["Tooth", "Tactics/StdAxioms", "Compiler/SlabCircuit", "Compiler/SlabGadgets",
                 "Certs/RankedReasonsZk", "Certs/RankedReasonsSlabEmit"]:
        yield LEAN / "Dsig" / (name + ".lean")
    for name in ["Complete", "CompleteBlock", "CompleteDefs", "CompleteRules", "Compress",
                 "DualRank", "Rounds", "SingleCheck", "SingleCircuit", "SingleExamples", "SingleProof",
                 "SingleRank", "SingleSize", "SingleSpec", "Worked"]:
        yield LEAN / "Dsig" / "Logic" / ("Wfs" + name + ".lean")


def digest():
    h = hashlib.sha256()
    for path in [*proof_files(), ROOT / "lean-toolchain", ROOT / "ExtractTheorems.lean",
                 BENCH / "WfsBench.lean"]:
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def rebuild():
    print("Building the proofs and the native benchmark.", flush=True)
    log = run(["lake", "build", "Dsig.Logic.WfsWorked", "wfs-bench"])
    require("declaration uses 'sorry'" not in log, "incomplete proof")
    output = run(["lake", "env", "lean", "ExtractTheorems.lean"])
    records = [l[len("WFS_THEOREMS "):] for l in output.splitlines() if l.startswith("WFS_THEOREMS ")]
    require(len(records) == 1, f"unexpected extractor output: {output[:400]}")
    rows = json.loads(records[0])
    exe = str(ROOT / ".lake" / "build" / "bin" / "wfs-bench")
    require(run([exe, "--example"]) == (BENCH / "example.txt").read_text(encoding="utf-8"),
            "worked example or emitted sizes changed")
    lines = list(csv.reader(io.StringIO(run([exe, "--quick"]))))
    require([r[1:] for r in lines if r[0] == "census"] == csv_rows("census"), "census mismatch")
    require([r[1:] for r in lines if r[0] == "size"] == [r for r in csv_rows("size") if r[1] == "64"],
            "circuit dimensions changed")
    print("Worked example and 373,041 existential decisions reproduced.")
    return {"sha256": digest(), "theorems": rows}


MATH = dict(zip("¬∧≤∃↔→∀", ["neg", "land", "leq", "exists", "leftrightarrow", "to", "forall"]))
LIGATING = {"<": r"\textless{}", ">": r"\textgreater{}", "-": "-{}", ",": ",{}", "'": "'{}", "`": "`{}"}


def tex(text):
    out = []
    for c in text:
        if c in MATH:
            out.append("\\ensuremath{\\" + MATH[c] + "}")
        elif c in "_{}#%&$":
            out.append("\\" + c)
        elif c == "^":
            out.append(r"\textasciicircum{}")
        elif c in LIGATING:
            # T1 typewriter fonts join << and >> into guillemets, and pairs of these into dashes and quotes.
            out.append(LIGATING[c])
        elif c == " ":
            out.append(r"\ ")
        elif c == "\n":
            out.append("\\\\\n")
        elif ord(c) < 128 and c not in "~\\":
            out.append(c)
        else:
            raise ValueError(f"unhandled character {c!r}")
    return "".join(out)


def appendix(record):
    require(record["sha256"] == digest(), "theorems.json is stale for these sources")
    provenance = ROOT / "provenance.tex"
    if provenance.is_file():
        require(record["sha256"] in provenance.read_text(encoding="utf-8"), "article digest mismatch")
    rows = record["theorems"]
    require(len({r["name"] for r in rows}) == len(rows) == 46, "wrong theorem inventory")
    chunks = [r"% Extracted from the compiled Lean environment",
              r"\begingroup\raggedright\setlength{\parindent}{0pt}"]
    last = None
    for r in rows:
        require(set(r["axioms"]) <= ALLOWED, f"unexpected axiom for {r['name']}")
        module = r["module"]
        chunks.append(r"\par\smallskip\noindent\begin{minipage}{\linewidth}\raggedright")
        if last != module:
            chunks.append(r"\smallskip{\small\bfseries\texttt{" + tex(module) +
                          r"}}\par\vskip 3pt\hrule height .4pt\vskip 4pt")
        chunks.append(r"{\fontsize{8.2}{9.5}\selectfont\ttfamily " + tex(r["signature"]) + r"}\par")
        chunks.append(r"{\fontsize{7.2}{8.5}\selectfont\itshape Axioms\quad " +
                      ", ".join(r["axioms"]) + r"}\end{minipage}\par")
        last = module
    chunks.append(r"\endgroup")
    return "\n".join(chunks) + "\n"


def typeset(out):
    for path in paper_sources():
        dest = out / path.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(path.read_bytes())
    pdflatex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error",
                "-recorder", "main.tex"]
    run(pdflatex, out)
    if r"\bibdata" in (out / "main.aux").read_text(encoding="utf-8"):
        log = run(["bibtex", "main"], out)
        require("Warning--I didn't find" not in log, log)
    run(pdflatex, out)
    log = run(pdflatex, out)
    bad = [l for l in log.splitlines() if re.search(
        r"(Over|Under)full \\[hv]box|Warning|undefined (references|citations)|multiply defined|"
        r"Missing character:", l)]
    require(not bad, "\n".join(bad))
    if shutil.which("pdftotext"):
        # The appendix claims to be Lean's output, so its operators have to survive the font.
        printed = run(["pdftotext", "-layout", "main.pdf", "-"], out)
        source = "".join(r["signature"] for r in json.loads(
            (out / "theorems.json").read_text(encoding="utf-8"))["theorems"])
        for token in (">>>", "<<<"):
            require(printed.count(token) == source.count(token), f"{token} is not printed as typed")
        require(not set("«»„") & set(printed), "a typewriter ligature replaced Lean's characters")
    print("Article built:", out / "main.pdf")


def paper_sources():
    yield ROOT / "main.tex"
    for pattern in ["*.tex", "*.bib", "*.bst", "*.sty", "figures/*.tex"]:
        yield from (p for p in sorted(ROOT.glob(pattern)) if p.name not in ("main.tex", "theorems.tex"))


def bundle(out, path):
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in (
        *paper_sources(), ROOT / "ExtractTheorems.lean", ROOT / "check.py", ROOT / "README.md",
        ROOT / "lean-toolchain", *(p for p in sorted(BENCH.iterdir()) if p.is_file()
            and p.suffix in {".txt", ".csv", ".md", ".lean", ".py", ".in"}))}
    files.update({p.relative_to(LEAN).as_posix(): p.read_bytes() for p in proof_files()})
    files["LICENSE"] = ((ROOT if STANDALONE else ROOT.parents[2]) / "LICENSE").read_bytes()
    lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    if not STANDALONE:
        lake = lake.split("[[require]]")[0] + '[[lean_lib]]\nname = "Dsig"\n'
    files["lakefile.toml"] = lake.encode()
    for name in ["theorems.json", "theorems.tex", "main.pdf"]:
        files[name] = (out / name).read_bytes()
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                                  for name, data in sorted(files.items())).encode()
    with zipfile.ZipFile(path, "w") as z:
        for name, data in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(NAME + "/" + name), data, compress_type=zipfile.ZIP_DEFLATED)
    print("Standalone archive:", path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "paper")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean-only", action="store_true", help="proofs and census without TeX")
    mode.add_argument("--typeset-from", type=Path, help="use previously extracted theorems.json")
    parser.add_argument("--bundle", type=Path, help="also write a self-contained source and PDF zip")
    args = parser.parse_args()
    out = args.out.resolve()
    require(out != ROOT, "use a separate output directory")
    require(not (args.bundle and args.lean_only), "the bundle includes the typeset paper")
    out.mkdir(parents=True, exist_ok=True)
    validate_data()
    record = (json.loads(args.typeset_from.read_text(encoding="utf-8"))
              if args.typeset_from else rebuild())
    body = appendix(record)
    (out / "theorems.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf-8")
    (out / "theorems.tex").write_text(body, encoding="utf-8")
    print(f"{len(record['theorems'])} statements in {out / 'theorems.tex'}")
    if not args.lean_only:
        typeset(out)
    if args.bundle:
        bundle(out, args.bundle)


if __name__ == "__main__":
    main()
