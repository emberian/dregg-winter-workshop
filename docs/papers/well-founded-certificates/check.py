#!/usr/bin/env python3
"""Rebuild the Lean proofs, check the measurements and typeset the article."""
import argparse
import csv
import hashlib
import io
import json
from math import log2, log10
import os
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


def run(command, cwd=ROOT, env=None):
    p = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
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
    print("Medians, dimensions, loads and digests of the measurements agree.")
    check_article()


PROGRAMS = {"chain": "chain", "cycle": "cycle", "singleSccChain": "guarded chain", "mixed": "mixed"}


def micros(value):
    """Three significant digits, or all digits of the integer part."""
    x = float(value)
    return f"{x:,.0f}" if x >= 99.95 else f"{x:.1f}" if x >= 9.995 else f"{x:.2f}"


def raw_medians(name):
    """Medians of the samples themselves. The published CSV medians are rounded, and rounding them again is wrong."""
    series = {}
    for *case, _, reps, ns in csv_rows(name):
        series.setdefault(tuple(case), []).append(int(ns) / int(reps) / 1000)
    return {case: median(values) for case, values in series.items()}


def ground_rows():
    names = ("n", "m", "L", "rounds", "components", "local", *METHODS)
    raw = raw_medians("time")
    return {(r[0], int(r[1])): dict(zip(names, [*map(int, r[1:7]), *(raw[(*r[:7], m)] for m in METHODS)]))
            for r in csv_rows("median")}


def application_rows():
    """Dimensions and the median of each method, by program and size."""
    out = {}
    names = ("base", "per", "instances", "edb", "active", "joins", "edges", "components", "rounds")
    for (f, n, *dims, method), value in raw_medians("applications").items():
        row = out.setdefault((f, int(n)), dict(zip(names, map(int, dims))))
        row[method] = value
    return out


def tables():
    """Render every table body and plotted series of the article from the CSV files."""
    end, gap = " " + chr(92) * 2, chr(92) + "addlinespace[2pt]"

    def macro(name, lines):
        return "\\newcommand{\\" + name + "}{%\n" + "\n".join(lines) + "}\n"

    def body(groups):
        lines = []
        for group in groups:
            lines += ([gap] if lines else []) + [" & ".join(cells) + end for cells in group]
        return lines

    ground, apps = ground_rows(), application_rows()
    time = [[[PROGRAMS[f], *(f"{int(ground[f, n][k]):,}" for k in ("n", "m", "L", "components", "rounds")),
              *(micros(ground[f, n][k]) for k in ("whole", "scc", "buckets", "certify", "one")),
              micros(ground[f, n]["certify"] / ground[f, n]["one"])] for f in PROGRAMS]
            for n in (64, 256, 1024, 4096)]
    datalog = [[[chr(92) + "emph{" + f + "}", str(n),
                 *(f"{apps[f, n][k]:,}" for k in ("base", "instances", "edb", "active", "joins")),
                 *(micros(apps[f, n][k]) for k in ("solve", "buckets", "check"))]
                for n in (64, 128, 256, 512)] for f in ("win", "access")]

    def series(name, column, style):
        """The points in the figure's units: binary logarithm of n, decimal logarithm of the time."""
        points = " ".join(f"({log2(n):.4f},{log10(row[column]):.4f})"
                          for (f, n), row in ground.items() if f == "singleSccChain")
        return macro(name, ["\\draw[" + style + "] plot coordinates {" + points + "};"])

    top = ground["singleSccChain", 4096]
    ratio = f"{top['certify'] / top['one']:,.0f}".replace(",", "{,}")
    return {"tab-time.tex": macro("TabTimeRows", body(time)),
            "tab-apps.tex": macro("TabDatalogRows", body(datalog)),
            "tab-growth.tex": series("GrowSolve", "certify", "scc") + series("GrowCheck", "one", "one")
            + series("GrowRank", "buckets", "buckets") + macro("GrowRatio", [ratio])}


def check_article():
    """The tables are the rendered data, and the figures quoted in the text follow from it."""
    if not (ROOT / "main.tex").exists():
        return
    for name, text in tables().items():
        require((ROOT / name).read_text(encoding="utf-8") == text, f"{name} differs from the data")
    rows, apps = ground_rows(), application_rows()
    perf = {(f, method): int(inst) / int(reps) for f, _, method, reps, _, inst, _ in csv_rows("perf")}
    top, before = rows["singleSccChain", 4096], rows["singleSccChain", 1024]
    unit = [1000 * r["one"] / (r["n"] + r["m"] + r["L"]) for r in rows.values()]
    rank = [1000 * r["buckets"] / r["n"] for r in rows.values()]
    access = apps["access", 512]
    growth = [apps[f, 2 * n]["check"] / apps[f, n]["check"] for f in ("win", "access") for n in (64, 128, 256)]
    words, _ = sizes("singleSccChain", 4096, "one")
    unrolled = 2 * int(top["rounds"]) * int(top["n"] + top["m"] + top["L"])
    env = json.loads((BENCH / "environment.json").read_text(encoding="utf-8"))
    loads = [row[0] for row in env["loads"].values()] + env["load_samples"]

    require(max(r["certify"] / r["scc"] for r in rows.values()) < 1.205 and top["certify"] <= top["scc"],
            "the overhead of certifying differs from the text")

    def prose(name):
        text = (ROOT / name).read_text(encoding="utf-8")
        for old, new in (("{,}", ","), ("~", " "), (chr(92) + ",", " "), (chr(92) + "textmu s", "us")):
            text = text.replace(old, new)
        return " ".join(text.split())

    facts = {"costs.tex": [
        f"between {min(loads):.3f} and {max(loads):.3f}",
        f"by a factor of about {top['certify'] / before['certify']:.0f} from 1,024", f"reaches {top['certify'] / 1000:.1f} ms",
        f"takes {top['one']:.1f} us", f"factor of {top['certify'] / top['one']:,.0f} in time",
        f"factor of {perf['singleSccChain', 'certify'] / perf['singleSccChain', 'one']:,.0f} in instructions",
        f"at least {int(10 * min(r['certify'] / r['one'] for r in rows.values())) / 10:.1f} times",
        f"between {min(unit):.1f} and {max(unit):.1f} ns per atom, rule", f"between {min(rank):.1f} and {max(rank):.1f} ns",
        "less than 20.5 percent",
        f"{access['base']:,} facts", f"{access['instances']:,} instances", f"{access['active']:,} facts and {access['joins']:,} joins",
        f"solver takes {access['solve'] / 1000:.2f} ms", f"{access['buckets']:.1f} us", f"takes {access['check'] / 1000:.3f} ms",
        f"a factor between {min(growth):.2f} and {max(growth):.2f}",
        f"{apps['game', 4096]['check']:.1f} us for the game", f"{apps['dung', 4096]['check']:.1f} us for the framework"],
        "main.tex": [f"{unrolled:,} gates and {words:,} words"],
        "abstract.tex": [f"takes {top['certify'] / 1000:.0f} ms", f"{top['one'] / 1000:.2f} ms", f"{access['check'] / 1000:.2f} ms",
                         f"${access['instances'] / 1e8:.1f} " + chr(92) + "times 10^8$"]}
    for name, wanted in facts.items():
        text = prose(name)
        for fact in wanted:
            require(fact in text, f"{name} does not say: {fact}")
    print("Article tables and quoted figures agree with the data.")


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
    if (ROOT / "main.tex").is_file():
        require(record["sha256"] in (ROOT / "measurements.tex").read_text(encoding="utf-8"), "article digest mismatch")
        mapped = (ROOT / "tab-status.tex").read_text(encoding="utf-8").replace(chr(92), "")
        mapped = re.findall(r"tl{([A-Za-z0-9_.]+)}", mapped.split("begin{tabularx}")[1].split("end{tabularx}")[0])
        mapped = [m for m in mapped if not re.fullmatch("Wfs[A-Za-z]+", m)]
        names = [r["name"] for r in rows]
        lost = [x for x in names if sum(x.endswith("." + m) for m in mapped) != 1]
        extra = [m for m in mapped if sum(x.endswith("." + m) for x in names) != 1]
        require(not lost and not extra, f"declarations and results differ: {lost} {extra}")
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


def revision():
    """The article names the commit that holds its Lean sources."""
    rev = (ROOT / "REVISION").read_text(encoding="utf-8").strip()
    require(re.fullmatch("[0-9a-f]{40}", rev), "invalid source revision")
    require(rev in (ROOT / "measurements.tex").read_text(encoding="utf-8"), "article names another revision")


def paper_sources():
    for pattern in ["*.tex", "*.bib", "*.bst", "figures/*.tex"]:
        yield from (p for p in sorted(ROOT.glob(pattern)) if p.name != "theorems.tex")


def typeset(out):
    revision()
    for path in paper_sources():
        dest = out / path.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(path.read_bytes())
    # Fixed dates make the PDF a function of its sources and the TeX distribution.
    env = {**os.environ, "SOURCE_DATE_EPOCH": "1798243200", "FORCE_SOURCE_DATE": "1"}
    pdflatex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", "-recorder", "main.tex"]
    run(pdflatex, out, env)
    log = run(["bibtex", "main"], out)
    require("Warning--" not in log, log)
    run(pdflatex, out, env)
    run(pdflatex, out, env)
    log = run(pdflatex, out, env)
    bad = [l for l in log.splitlines() if re.search(
        r"(Over|Under)full \\[hv]box|Warning|undefined (references|citations)|multiply defined|Missing character:", l)]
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


def bundle(out, path):
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in (
        *paper_sources(), ROOT / "README.md", ROOT / "REVISION", ROOT / "ExtractTheorems.lean", ROOT / "check.py", ROOT / "lean-toolchain",
        *(p for p in sorted(BENCH.glob("*")) if p.is_file()
          and p.suffix in {".txt", ".csv", ".md", ".lean", ".py", ".in", ".json"}))}
    files.update({p.relative_to(LEAN).as_posix(): p.read_bytes() for p in proof_files()})
    files["LICENSE"] = ((ROOT if STANDALONE else ROOT.parents[2]) / "LICENSE").read_bytes()
    lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    if not STANDALONE:
        lake = lake.split("[[require]]")[0] + '[[lean_lib]]\nname = "Dsig"\n'
    require('name = "ExtractTheorems"' in lake and 'name = "wfs-bench"' in lake, "missing build target")
    files["lakefile.toml"] = lake.encode()
    for name in ["theorems.json", "theorems.tex", "main.pdf"]:
        files[name] = (out / name).read_bytes()
    files["SHA256SUMS"] = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                                  for name, data in sorted(files.items())).encode()
    with zipfile.ZipFile(path, "w") as z:
        for name, data in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(NAME + "/" + name), data, compress_type=zipfile.ZIP_DEFLATED)
    print("Standalone archive", path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "paper")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean-only", action="store_true", help="rebuild the proofs and run the untimed fixtures without TeX")
    mode.add_argument("--data-only", action="store_true", help="check the measurements and quoted figures without a rebuild")
    mode.add_argument("--tables", action="store_true", help="write the article's tables from the CSV files")
    mode.add_argument("--typeset-from", type=Path, help="use a previously extracted theorems.json")
    parser.add_argument("--binary", type=Path, help="also verify the exact measured binary")
    parser.add_argument("--bundle", type=Path, help="also write the self-contained archive of sources, proofs and PDF")
    args = parser.parse_args()
    if args.tables:
        for name, text in tables().items():
            (ROOT / name).write_text(text, encoding="utf-8")
        return
    require(not (args.bundle and (args.lean_only or args.data_only)), "the bundle includes the typeset article")
    validate_data(args.binary)
    if args.data_only:
        return
    out = args.out.resolve()
    require(out != ROOT, "use a separate output directory")
    out.mkdir(parents=True, exist_ok=True)
    record = json.loads(args.typeset_from.read_text(encoding="utf-8")) if args.typeset_from else rebuild()
    write_record(out, record)
    if not args.lean_only:
        typeset(out)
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
