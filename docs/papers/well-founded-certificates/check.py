#!/usr/bin/env python3
"""Verify the Lean results, untimed fixtures and quiet-run data. Generate a standalone proof archive."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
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


FAMILIES = ("chain", "cycle", "singleSccChain", "mixed")
METHODS = ("one", "whole", "scc", "certify", "buckets")


def dimensions(family, n):
    """Return m, positive and negative occurrences, whole rounds, SCCs, local rounds."""
    k = n // 4
    return {
        "chain": (n, 0, n - 1, n // 2 + 1, n, n),
        "cycle": (n, n, 0, 1, 1, 1),
        "singleSccChain": (2 * n, n + 2, n - 1, n // 2 + 1, 1, n // 2 + 1),
        "mixed": (6 * k, 5 * k, 4 * k - 1, k // 2 + 1, 2 * k + 1, 2 * k + 2),
    }[family]


def sizes(family, n, method):
    m, pos, neg, *_ = dimensions(family, n)
    bits = max(1, (m - 1).bit_length())
    arena = 1 << bits
    return (10*n + arena + 2*m + 7*pos + 5*neg,
            11*n + 6*m + 11*pos + 8*neg + arena - m)


def validate_data(binary=None):
    cases = {(f, n) for f in FAMILIES for n in (64, 256, 1024, 4096)}
    samples = {}
    bucket_rows = []
    for *case, method, sample, reps, ns in csv_rows("time"):
        key = (*case, method)
        series = samples.setdefault(key, {})
        require(sample not in series and 1 <= int(reps) <= 5000 and int(ns) > 0, f"bad sample {key}")
        series[sample] = int(ns) / int(reps) / 1000
        if method == "buckets":
            bucket_rows.append(case[:2] + [sample, reps, ns])
    require(bucket_rows == csv_rows("generation"), "generation differs from the solver bucket samples")
    for row in csv_rows("median"):
        family, n, *dims = row[:7]
        n = int(n)
        require((family, n) in cases and len(row) == 7 + len(METHODS), f"unexpected row {row}")
        cases.remove((family, n))
        m, pos, neg, *counts = dimensions(family, n)
        require(list(map(int, dims)) == [m, pos + neg, *counts], f"incorrect dimensions {row}")
        for method, value in zip(METHODS, row[7:]):
            series = samples.pop((*row[:7], method), {})
            require(set(series) == set("1234567") and f"{median(series.values()):.3f}" == value,
                    f"wrong samples or median {family}/{n}/{method}")
    require(not cases and not samples, "missing or extra timing cases")
    expected = {(f, n, method) for f in FAMILIES for n in (64, 256) for method in METHODS[:1]}
    for f, n, m, literals, method, words, public, gates, reads in csv_rows("size"):
        n = int(n)
        expected.remove((f, n, method))
        rules, pos, neg, *_ = dimensions(f, n)
        require((int(m), int(literals)) == (rules, pos + neg), f"circuit shape {f}/{n}")
        require(int(public) == int(reads) == 2 * n and (int(words), int(gates)) == sizes(f, n, method),
                f"wrong emitted dimensions {f}/{n}/{method}")
    require(not expected, "missing circuit sizes")
    expected = {(f, "4096", method) for f in FAMILIES for method in METHODS}
    expected.update((f, "512", m) for f in ("win", "access") for m in ("solve", "buckets", "check"))
    expected.update((f, "4096", "check") for f in ("game", "dung"))
    for f, n, method, reps, ns, inst, cycles in csv_rows("perf"):
        expected.remove((f, n, method))
        require(min(map(int, (reps, ns, inst, cycles))) > 0, "empty perf batch")
    require(not expected, "missing hardware counters")
    expected = {(f, n, m) for f in ("win", "access") for n in (64, 128, 256, 512)
                for m in ("solve", "check", "buckets")}
    expected.update((f, n, "check") for f in ("game", "dung") for n in (1024, 4096))
    series = {}
    for *case, sample, reps, ns in csv_rows("applications"):
        times = series.setdefault(tuple(case), {})
        require(sample not in times and 0 < int(reps) <= 10000 and int(ns) > 0, f"bad batch {case}")
        times[sample] = int(ns) / int(reps) / 1000
    for *case, value in csv_rows("applications-median"):
        f, n, *dims, method = case
        n = int(n)
        expected.remove((f, n, method))
        hb, per, total, db, active, joins, edges, components, rounds = map(int, dims)
        actual = [hb, per, total, db, active, joins, edges]
        shapes = {"win": [n*n+n, n*n, n*n, n-1, 2*n-2, n-1, 0],
                  "access": [5*n*n, n**3, 2*n**3, 3*n, 5*n, 2*n, 0],
                  "game": [0, 0, 0, 0, n, 0, n], "dung": [0, 0, 0, 0, n, 0, n]}
        require(actual == shapes[f] and components > 0 and rounds > 0, f"bad dimensions {case}")
        if edges:
            require(components == 2 and rounds == n//2 + (2 if f == "game" else 1), f"guarded rounds {case}")
        times = series.pop(tuple(case), {})
        require(set(times) == set("1234567") and f"{median(times.values()):.3f}" == value,
                f"application samples or median {case}")
    require(not expected and not series, "missing or extra application cases")
    require(csv_rows("census") == [["41449", "373041", "41449"]], "unexpected census")
    env = json.loads((BENCH / "environment.json").read_text())
    require(env["os"].startswith("Linux") and re.fullmatch("[0-9a-f]{64}", env["benchmark_sha256"]),
            "missing Linux binary provenance")
    if binary:
        require(hashlib.sha256(binary.read_bytes()).hexdigest() == env["benchmark_sha256"],
                "binary differs from measured executable")
    require(env["affinity"] == [env["cpu"]] and env["perf"], "missing pinning or perf")
    require(set(env["loads"]) == {"start", "timing", "counters", "finish"}, "missing load boundary")
    loads = [row[0] for row in env["loads"].values()] + env["load_samples"]
    require(env["load_samples"] and 0 <= min(loads) <= max(loads) < env["max_load"] <= 2,
            "one-minute load did not stay below cutoff")
    require(env["driver_sha256"] == hashlib.sha256((BENCH / "run.py").read_bytes()).hexdigest(),
            "measurement driver changed")
    files = {"applications.csv", "applications-median.csv", "time.csv", "generation.csv",
             "size.csv", "census.csv", "median.csv", "perf.csv", "example.txt"}
    require(set(env["files"]) == files, "run inventory mismatch")
    for name, sha in env["files"].items():
        require(hashlib.sha256((BENCH / name).read_bytes()).hexdigest() == sha,
                f"measurement digest mismatch for {name}")


def proof_files():
    """Transitive local imports, including the standard-axiom command."""
    pending = [ROOT / "ExtractTheorems.lean", BENCH / "WfsBench.lean"]
    seen = set()
    while pending:
        text = pending.pop().read_text(encoding="utf-8")
        for module in re.findall(r"^import (Dsig\.[\w.]+)", text, re.M):
            path = LEAN / (module.replace(".", "/") + ".lean")
            if path not in seen:
                seen.add(path)
                pending.append(path)
    return sorted(seen)


def digest():
    h = hashlib.sha256()
    for path in [*proof_files(), ROOT / "lean-toolchain", ROOT / "ExtractTheorems.lean",
                 BENCH / "WfsBench.lean"]:
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def rebuild():
    print("Building the proofs and the native benchmark.", flush=True)
    log = run(["lake", "build", "ExtractTheorems", "wfs-bench"])
    require("declaration uses 'sorry'" not in log, "incomplete proof")
    output = run(["lake", "env", "lean", "ExtractTheorems.lean"])
    records = [l[len("WFS_THEOREMS "):] for l in output.splitlines() if l.startswith("WFS_THEOREMS ")]
    require(len(records) == 1, f"unexpected extractor output: {output[:400]}")
    rows = json.loads(records[0])
    exe = str(ROOT / ".lake" / "build" / "bin" / "wfs-bench")
    require(run([exe, "--example"]) == (BENCH / "example.txt").read_text(encoding="utf-8"),
            "worked example or emitted sizes changed")
    lines = list(csv.reader(io.StringIO(run([exe, "--fixtures"]))))
    require([r[1:] for r in lines if r[0] == "census"] == csv_rows("census"), "census mismatch")
    print("Worked example and 373,041 existential decisions reproduced.")
    return {"sha256": digest(), "theorems": rows}


MATH = dict(zip("¬∧≤∃↔→∀", ["neg", "land", "leq", "exists", "leftrightarrow", "to", "forall"]))
MATH.update({"✝": "dagger", "⊆": "subseteq", "∈": "in", "×": "times", "≥": "geq",
             "≠": "neq", "∨": "lor", "∉": "notin", "ℕ": "mathbb{N}", "∘": "circ",
             "⟨": "langle", "⟩": "rangle", "↦": "mapsto", "⋯": "cdots"})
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
    rows = record["theorems"]
    require(len({r["name"] for r in rows}) == len(rows) == 119, "wrong theorem inventory")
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


def bundle(out, path):
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in (
        ROOT / "ExtractTheorems.lean", ROOT / "check.py", ROOT / "lean-toolchain",
        *(p for p in sorted(BENCH.glob("*")) if p.is_file()
          and p.suffix in {".txt", ".csv", ".md", ".lean", ".py", ".in", ".json"}))}
    files.update({p.relative_to(LEAN).as_posix(): p.read_bytes() for p in proof_files()})
    files["LICENSE"] = ((ROOT if STANDALONE else ROOT.parents[2]) / "LICENSE").read_bytes()
    lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    if not STANDALONE:
        lake = lake.split("[[require]]")[0] + '[[lean_lib]]\nname = "Dsig"\n'
    require('name = "ExtractTheorems"' in lake and 'name = "wfs-bench"' in lake, "missing build target")
    files["lakefile.toml"] = lake.encode()
    for name in ["theorems.json", "theorems.tex"]:
        files[name] = (out / name).read_bytes()
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                                  for name, data in sorted(files.items())).encode()
    with zipfile.ZipFile(path, "w") as z:
        for name, data in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(NAME + "/" + name), data, compress_type=zipfile.ZIP_DEFLATED)
    print("Standalone proof archive", path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "paper")
    parser.add_argument("--lean-only", action="store_true", help="rebuild Lean and run untimed fixtures (default)")
    parser.add_argument("--binary", type=Path, help="also verify the exact measured binary")
    parser.add_argument("--bundle", type=Path, help="write the self-contained technical archive")
    parser.add_argument("--data-only", action="store_true", help="check measurements without a rebuild")
    args = parser.parse_args()
    validate_data(args.binary)
    if args.data_only:
        require(not (args.lean_only or args.bundle), "data-only mode skips the Lean rebuild")
        return
    out = args.out.resolve()
    require(out != ROOT, "use a separate output directory")
    out.mkdir(parents=True, exist_ok=True)
    record = rebuild()
    write_record(out, record)
    if args.bundle:
        bundle(out, args.bundle)


def write_record(out, record):
    body = appendix(record)
    (out / "theorems.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf-8")
    (out / "theorems.tex").write_text(body, encoding="utf-8")
    print(f"{len(record['theorems'])} statements in {out / 'theorems.tex'}")


if __name__ == "__main__":
    main()
