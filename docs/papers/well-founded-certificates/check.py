#!/usr/bin/env python3
"""Rebuild the Lean proofs, check the measurements and typeset the article."""
import argparse
import csv
import hashlib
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
NAME = "fixpoint-certificates"
RESULTS = 18


def require(condition, why):
    if not condition:
        raise SystemExit(why)


def run(command, cwd=ROOT, env=None):
    p = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8", errors="replace")
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(f"{command[0]} failed ({p.returncode})")
    return p.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ---- measurements

def rows(name):
    with (BENCH / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


KEY = ("pillar", "family", "n", "dim1", "dim2", "dim3", "method")


def medians():
    """The published medians, recomputed from the samples. Values are microseconds."""
    samples = {}
    for r in rows("raw_samples.tsv"):
        value = int(r["elapsed_ns"]) / int(r["reps"]) / 1000
        samples.setdefault(tuple(r[k] for k in KEY), []).append(value)
    out = {}
    for r in rows("medians.tsv"):
        case = samples.pop(tuple(r[k] for k in KEY))
        require(len(case) == int(r["samples"]) == 9, f"wrong sample count {r}")
        for column, value in (("median_us", median(case)), ("min_us", min(case)), ("max_us", max(case))):
            require(abs(value - float(r[column])) < 0.0011, f"{column} differs from the samples: {r}")
        out[r["family"], int(r["n"]), r["method"]] = dict(r, median=median(case), low=min(case), high=max(case))
    require(not samples, "samples without a median")
    return out


def sizes():
    out = {}
    for r in rows("sizes.tsv"):
        notes = dict(x.split("=", 1) for x in r["notes"].split(",") if "=" in x)
        out[r["family"], int(r["n"])] = dict(r, **notes)
    return out


def validate_data():
    env = json.loads((BENCH / "environment.json").read_text(encoding="utf-8"))
    for name, digest in env["files"].items():
        require(sha(BENCH / name) == digest, f"measurement digest mismatch for {name}")
    require(env["driver_sha256"] == sha(BENCH / "run.py"), "the measurement driver changed")
    require(env["affinity"] == [env["cpu"]] and env["samples_per_method"] == 9, "missing pinning or samples")
    m, s = medians(), sizes()
    for (f, n), r in s.items():
        v = int(r["cert_val"])
        if f in ("singleSccChain", "agg_multilayer", "deepLadder", "jurdzinskiLadder", "modal_mu_fairness"):
            require(v == 2 * n, f"certificate words {f}/{n}")
        if f in ("agg_multilayer", "agg_quorum"):
            row = m[f, n, "check_agg_flat"]
            total = 2 * n + int(row["dim1"]) + int(row["dim2"])
            require(int(r.get("visits", r["baseline_val"])) == total, f"visits {f}/{n}")
        if f in ("deepLadder", "jurdzinskiLadder"):
            require(int(r["baseline_val"]) == n * n // 2, f"tuple entries {f}/{n}")
            require(int(r["check_ops"]) <= 5 * n + 2 * int(r["m"]), f"operations {f}/{n}")
        if f == "sparse_guarded_access":
            require((v, int(r["baseline_val"])) == (4 * n - 1, n * n + 3 * n - 1), f"rows {n}")
        if f == "singleSccChain":
            require(int(r["rounds"]) == n // 2 + 1, f"rounds {n}")
    print("Medians, sizes, bounds and digests of the measurements agree.")
    return env, m, s


def micros(x):
    """Three significant digits, or all digits of the integer part."""
    return f"{x:,.0f}" if x >= 99.95 else f"{x:.1f}" if x >= 9.995 else f"{x:.2f}"


def tables(env, m, s):
    """Every table body, plotted series and number of the article, from the data."""
    end, gap = " \\\\", "\\addlinespace[2pt]"
    t = lambda f, n, k: m[f, n, k]["median"]

    def macro(name, value):
        return "\\newcommand{\\" + name + "}{" + value + "}\n"

    def body(name, groups):
        lines = []
        for g in groups:
            lines += ([gap] if lines else []) + [" & ".join(c) + end for c in g]
        return macro(name, "%\n" + "\n".join(lines))

    plan = [("singleSccChain", "guarded chain", (64, 1024, 4096), "solve_certify", "check_single"),
            ("agg_multilayer", "threshold network", (64, 1024, 4096), "solve_agg_fast", "check_agg_flat"),
            ("agg_quorum", "quorum", (65, 1025, 4097), "solve_agg_fast", "check_agg_flat"),
            ("deepLadder", "ladder, one player", (64, 1024, 4096), "solve_parity_fast", "check_single_perm"),
            ("jurdzinskiLadder", "ladder, two players", (64, 1024, 4096), "solve_parity_fast", "check_single_perm"),
            ("modal_mu_fairness", "fairness formula", (576, 2304, 4608), "solve_parity_fast", "check_single_perm")]
    groups = []
    for f, label, ns, solve, check in plan:
        g = []
        for n in ns:
            r, z = m[f, n, check], s[f, n]
            edges = int(r["dim1"]) + (int(r["dim2"]) if f.startswith(("agg", "single")) else 0)
            level = {"singleSccChain": lambda: int(z["rounds"]), "agg_multilayer": lambda: int(z["rounds"]),
                     "agg_quorum": lambda: int(r["dim3"]), "deepLadder": lambda: n, "jurdzinskiLadder": lambda: n,
                     "modal_mu_fairness": lambda: 3}[f]()
            a, b = t(f, n, solve), t(f, n, check)
            g.append([label if n == ns[0] else "", f"{n:,}", f"{edges:,}", f"{level:,}", f"{2 * n:,}",
                      micros(a), micros(b), micros(a / b)])
        groups.append(g)
    text = body("TabCheckRows", groups)

    join = []
    for f, label in (("loglinear_win", "win"), ("loglinear_policy", "access")):
        join.append([[label if n == 64 else "", f"{n:,}", f"{int(s[f, n]['cert_val']):,}", f"{int(s[f, n]['baseline_val']):,}",
                      micros(t(f, n, "solve_nonground")), micros(t(f, n, "check_loglinear"))] for n in (64, 256, 1024)])
    text += body("TabJoinRows", join)
    sparse = [[f"{n:,}", f"{int(s['sparse_guarded_access', n]['cert_val']):,}",
               f"{int(s['sparse_guarded_access', n]['baseline_val']):,}", micros(t("sparse_guarded_access", n, "check_sparse_guarded")),
               micros(t("sparse_guarded_access", n, "check_full_envelope")) if n <= 256 else "--"] for n in (64, 128, 256, 512, 1024)]
    text += body("TabSparseRows", [sparse])
    paste = [[str(int(m["openfix_hcomp", n, "check_pasted"]["dim1"])), f"{n:,}",
              *(micros(t("openfix_hcomp", n, k)) for k in ("monolithic_solve", "openfix_paste_k", "check_pasted"))]
             for n in (128, 512, 2048, 4096)]
    text += body("TabPasteRows", [paste])
    names = {"singleSccChain": "guarded chain", "agg_quorum": "quorum", "agg_multilayer": "threshold network",
             "deepLadder": "ladder, one player", "jurdzinskiLadder": "ladder, two players", "modal_mu_fairness": "fairness formula",
             "openfix_hcomp": "chained modules", "cartesian_decompile": "decompilation", "loglinear_win": "win",
             "loglinear_policy": "access", "sparse_guarded_access": "sparse access"}
    full = [[names[f], f"{n:,}", "\\tl{" + k.replace("_", "\\_") + "}", micros(r["median"]), micros(r["low"]), micros(r["high"])]
            for (f, n, k), r in m.items()]
    text += body("TabAllRows", [full])

    def series(name, f, k, style):
        points = " ".join(f"({log2(n):.4f},{log10(r['median']):.4f})" for (g, n, j), r in m.items() if (g, j) == (f, k))
        return macro(name, "\\draw[" + style + "] plot coordinates {" + points + "};")

    for name, f, solve, check in (("A", "singleSccChain", "solve_certify", "check_single"),
                                  ("B", "agg_multilayer", "solve_agg_fast", "check_agg_flat"),
                                  ("C", "jurdzinskiLadder", "solve_parity_fast", "check_single_perm")):
        text += series("Grow" + name + "Solve", f, solve, "solve") + series("Grow" + name + "Check", f, check, "check")
    ratio = lambda f, n, a, b: micros(t(f, n, a) / t(f, n, b))
    loads = [x[0] for x in [*env["loads"].values(), *env["load_samples"]]]
    unit = [r["median"] / (int(s[f, n]["check_ops"]) / 1000) for (f, n, k), r in m.items()
            if k == "check_single_perm" and "check_ops" in s[f, n]]
    unit2 = [1000 * r["median"] / (2 * n + int(r["dim1"]) + int(r["dim2"])) for (f, n, k), r in m.items() if k == "check_agg_flat"]
    facts = {
        "ChainSolve": f"{t('singleSccChain', 4096, 'solve_certify') / 1000:.0f}",
        "ChainCheck": f"{t('singleSccChain', 4096, 'check_single') / 1000:.2f}",
        "ChainRatio": ratio("singleSccChain", 4096, "solve_certify", "check_single"),
        "NetRatio": ratio("agg_multilayer", 4096, "solve_agg_fast", "check_agg_flat"),
        "LadderRatio": ratio("jurdzinskiLadder", 4096, "solve_parity_fast", "check_single_perm"),
        "FairRatio": ratio("modal_mu_fairness", 4608, "solve_parity_fast", "check_single_perm"),
        "LadderCheck": f"{t('jurdzinskiLadder', 4096, 'check_single_perm') / 1000:.2f}",
        "JoinLow": micros(min(t(f, n, "solve_nonground") / t(f, n, "check_loglinear")
                              for f in ("loglinear_win", "loglinear_policy") for n in (64, 128, 256, 512, 1024))),
        "JoinHigh": micros(max(t(f, n, "solve_nonground") / t(f, n, "check_loglinear")
                               for f in ("loglinear_win", "loglinear_policy") for n in (64, 128, 256, 512, 1024))),
        "SparseTime": f"{t('sparse_guarded_access', 1024, 'check_sparse_guarded') / 1000:.2f}",
        "SparseMid": f"{t('sparse_guarded_access', 256, 'check_sparse_guarded') / 1000:.2f}",
        "FullMid": f"{t('sparse_guarded_access', 256, 'check_full_envelope') / 1000:.0f}",
        "SparseRatio": ratio("sparse_guarded_access", 256, "check_full_envelope", "check_sparse_guarded"),
        "PasteRatio": ratio("openfix_hcomp", 4096, "monolithic_solve", "openfix_paste_k"),
        "PasteTime": micros(t("openfix_hcomp", 4096, "openfix_paste_k")),
        "PasteSolve": f"{t('openfix_hcomp', 4096, 'monolithic_solve') / 1000:.1f}",
        "PasteCheck": f"{t('openfix_hcomp', 4096, 'check_pasted') / 1000:.2f}",
        "TermTime": f"{t('cartesian_decompile', 2048, 'shunting_yard_2n') / 1000:.2f}",
        "TermSlow": f"{t('cartesian_decompile', 2048, 'argmax_tree_quad') / 1000:.1f}",
        "OpLow": f"{min(unit):.0f}", "OpHigh": f"{max(unit):.0f}",
        "VisitLow": f"{min(unit2):.0f}", "VisitHigh": f"{max(unit2):.0f}",
        "LoadLow": f"{min(loads):.0f}", "LoadHigh": f"{max(loads):.0f}", "Threads": str(env["ncpu_online"]),
        "Processor": env["processor"].replace(" Processor", "").replace("EPYC-Milan", "EPYC ``Milan''"), "RunId": env["run"], "BinaryDigest": env["benchmark_sha256"]}
    return text + "".join(macro("N" + k, v.replace(",", "{,}")) for k, v in facts.items())


# ---- Lean

def proof_files():
    """The local modules that the extractor and the benchmark import, transitively."""
    pending, seen = [ROOT / "ExtractTheorems.lean", BENCH / "FixCertBench.lean"], set()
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
    for path in [*proof_files(), ROOT / "lean-toolchain", ROOT / "ExtractTheorems.lean", BENCH / "FixCertBench.lean"]:
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def read_records(output):
    records = [l[len("THEOREMS "):] for l in output.splitlines() if l.startswith("THEOREMS ")]
    require(len(records) == 1, f"unexpected extractor output: {output[:400]}")
    return {"sha256": digest(), "theorems": json.loads(records[0])}


def rebuild():
    print("Building the proofs and the native benchmark.", flush=True)
    log = run(["lake", "build", "ExtractTheorems", "fixcert-bench"])
    require("declaration uses 'sorry'" not in log and "declaration uses `sorry`" not in log, "incomplete proof")
    record = read_records(run(["lake", "env", "lean", "ExtractTheorems.lean"]))
    # Every workload checks its certificate, refuses an altered one and stops on a disagreement.
    out = run([str(ROOT / ".lake" / "build" / "bin" / "fixcert-bench"), "--quick", "--samples", "1", "--target-ns", "1000"])
    require("all_pillars_verified_and_timed_ok" in out, "a workload did not finish")
    print("The checkers accept every certificate of the small workloads and refuse the altered ones.")
    return record


MATH = dict(zip("¬∧≤∃↔→∀", ["neg", "land", "leq", "exists", "leftrightarrow", "to", "forall"]))
MATH.update({"✝": "dagger", "⊆": "subseteq", "∈": "in", "×": "times", "≥": "geq", "≠": "neq", "∨": "lor", "∉": "notin",
             "∘": "circ", "⟨": "langle", "⟩": "rangle", "↦": "mapsto", "⋯": "cdots", "⊕": "oplus", "⊗": "otimes",
             "↑": "uparrow", "Γ": "Gamma", "Φ": "Phi", "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "π": "pi",
             "ρ": "rho", "σ": "sigma", "τ": "tau", "φ": "varphi", "ψ": "psi", "Δ": "Delta"})
MATH.update({c: f"{{}}_{i}" for i, c in enumerate("₀₁₂₃₄")})
MATH.update({"ₚ": "{}_p", "ₛ": "{}_s"})
LIGATING = {"<": r"\textless{}", ">": r"\textgreater{}", "-": "-{}", ",": ",{}", "'": "'{}", "`": "`{}"}


def tex(text):
    out = []
    for c in text:
        if c in MATH:
            command = MATH[c]
            out.append("\\ensuremath{" + (command if command.startswith("{") else "\\" + command) + "}")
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
    """Appendix A and the table of declarations, checked against the results section."""
    require(record["sha256"] == digest(), "theorems.json is stale for these sources")
    items = record["theorems"]
    require(len({r["name"] for r in items}) == len(items), "a declaration is listed twice")
    require({r["result"] for r in items} == set(range(1, RESULTS + 1)), "a result has no declaration")
    results = (ROOT / "results.tex").read_text(encoding="utf-8")
    titles = re.findall(r"\\begin{res}\[([^]]+)\]\\label{([^}]+)}", results)
    require(len(titles) == RESULTS, f"{len(titles)} results in the text")
    blocks = results.split(r"\begin{res}")[1:]
    chunks = [r"\begingroup\raggedright\setlength{\parindent}{0pt}"]
    status = []
    for k, ((title, label), block) in enumerate(zip(titles, blocks), 1):
        mine = [r for r in items if r["result"] == k]
        shorts = [r["short"] for r in mine]
        for name in re.findall(r"\\lean{([^}]+)}", block.split(r"\leanpart", 1)[1].split("\n")[0]):
            require(name.replace("\\", "") in shorts, f"result {k} names {name}, which is not extracted for it")
        modules = sorted({r["module"].rsplit(".", 1)[1] for r in mine})
        status.append(f"\\ref{{{label}}} & {title} & " + ", ".join("\\tl{" + x.replace("_", "\\_") + "}" for x in modules)
                      + f" & {len(mine)}" + " \\\\")
        chunks.append(r"\par\medskip\noindent{\bfseries Result~\ref{" + label + "}: " + title + r"}\par\nobreak\vskip 2pt\hrule height .4pt\nobreak\vskip 3pt")
        for r in mine:
            require(set(r["axioms"]) <= ALLOWED, f"unexpected axiom for {r['name']}")
            chunks.append(r"\par\noindent\begin{minipage}[t]{\linewidth}\raggedright{\fontsize{7.8}{9.1}\selectfont\ttfamily "
                          + tex(r["signature"]) + r"}\par{\fontsize{7}{8.2}\selectfont\itshape " + tex(r["module"]) + r". Axioms: "
                          + (", ".join(r["axioms"]) or "none") + r".}\end{minipage}\par\vskip 4pt")
    chunks.append(r"\endgroup")
    lean = r"\newcommand{\NTheorems}{" + str(len(items)) + "}\n" + r"\newcommand{\NModules}{" + str(len(proof_files())) + "}\n" \
        + r"\newcommand{\NSources}{" + record["sha256"] + "}\n" + r"\newcommand{\NRevision}{" + revision() + "}\n"
    return "\n".join(chunks) + "\n", lean + "\\newcommand{\\TabStatusRows}{%\n" + "\n".join(status) + "}\n"


def revision():
    rev = (ROOT / "REVISION").read_text(encoding="utf-8").strip()
    require(re.fullmatch("[0-9a-f]{40}", rev), "invalid source revision")
    return rev


# ---- article

GENERATED = {"theorems.tex", "declarations.tex"}


def paper_sources():
    for pattern in ["*.tex", "*.bib", "*.bst", "figures/*.tex"]:
        yield from (p for p in sorted(ROOT.glob(pattern)) if p.name not in GENERATED)


def overprinted(pdf):
    """Lines whose letters lie on those of another line. TeX does not report them."""
    page, lines, found = 0, [], []
    for tag, x0, y0, x1, y1, text in re.findall(
            r'<(page|word)(?: xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" yMax="([\d.]+)">([^<]*))?', run(["pdftotext", "-bbox", str(pdf), "-"])):
        if tag == "page":
            page, lines = page + 1, []
        elif len(text) > 2:
            box = tuple(map(float, (x0, y0, x1, y1)))
            for other, seen in lines:
                wide = min(box[2], other[2]) - max(box[0], other[0])
                high = min(box[3], other[3]) - max(box[1], other[1])
                if wide > 2 and high > 0.1 * min(box[3] - box[1], other[3] - other[1]):
                    found.append(f"page {page}: {seen} / {text}")
            lines.append((box, text))
    return found


def typeset(out):
    for path in paper_sources():
        dest = out / path.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(path.read_bytes())
    # Fixed dates make the PDF a function of its sources and the TeX distribution.
    env = {**os.environ, "SOURCE_DATE_EPOCH": "1798329600", "FORCE_SOURCE_DATE": "1"}
    pdflatex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", "-recorder", "main.tex"]
    run(pdflatex, out, env)
    log = run(["bibtex", "main"], out)
    require("Warning--" not in log, log)
    for _ in range(3):
        log = run(pdflatex, out, env)
    bad = [l for l in log.splitlines() if re.search(
        r"(Over|Under)full \\[hv]box|Warning|undefined (references|citations)|multiply defined|Missing character:", l)]
    require(not bad, "\n".join(bad))
    if shutil.which("pdftotext"):
        printed = run(["pdftotext", "-layout", "main.pdf", "-"], out)
        require(not set("«»„") & set(printed), "a typewriter ligature replaced Lean's characters")
        require("??" not in printed, "an unresolved reference")
        clash = overprinted(out / "main.pdf")
        require(not clash, "overprinted text:\n" + "\n".join(clash[:20]))
    print("Article built:", out / "main.pdf")


def bundle(out, path):
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in (
        *paper_sources(), *(ROOT / n for n in ("README.md", "REVISION", "ExtractTheorems.lean", "check.py", "lean-toolchain")),
        *(p for p in sorted(BENCH.glob("*")) if p.is_file() and p.suffix in {".txt", ".tsv", ".md", ".lean", ".py", ".json"}))}
    files.update({p.relative_to(LEAN).as_posix(): p.read_bytes() for p in proof_files()})
    files["LICENSE"] = ((ROOT if STANDALONE else ROOT.parents[2]) / "LICENSE").read_bytes()
    lake = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    if not STANDALONE:
        lake = lake.split("[[require]]")[0] + '[[lean_lib]]\nname = "Dsig"\n'
    files["lakefile.toml"] = lake.encode()
    for name in ["theorems.json", *sorted(GENERATED), "main.pdf"]:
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
    mode.add_argument("--lean-only", action="store_true", help="rebuild the proofs and run the small workloads without TeX")
    mode.add_argument("--data-only", action="store_true", help="check the measurements and the generated numbers without a rebuild")
    mode.add_argument("--tables", action="store_true", help="write numbers.tex from the measurements")
    mode.add_argument("--typeset-from", type=Path, help="use a previously extracted theorems.json or extractor output")
    parser.add_argument("--bundle", type=Path, help="also write the self-contained archive of sources, proofs and PDF")
    args = parser.parse_args()
    numbers = tables(*validate_data())
    if args.tables:
        (ROOT / "numbers.tex").write_text(numbers, encoding="utf-8")
        return
    require((ROOT / "numbers.tex").read_text(encoding="utf-8") == numbers, "numbers.tex differs from the data")
    print("The article's tables and numbers agree with the data.")
    if args.data_only:
        return
    require(not (args.bundle and args.lean_only), "the bundle includes the typeset article")
    out = args.out.resolve()
    require(out != ROOT, "use a separate output directory")
    out.mkdir(parents=True, exist_ok=True)
    if args.typeset_from:
        text = args.typeset_from.read_text(encoding="utf-8")
        record = json.loads(text) if text.startswith("{") else read_records(text)
    else:
        record = rebuild()
    body, declarations = appendix(record)
    (out / "theorems.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (out / "theorems.tex").write_text(body, encoding="utf-8")
    (out / "declarations.tex").write_text(declarations, encoding="utf-8")
    print(f"{len(record['theorems'])} declarations for {RESULTS} results in {out / 'theorems.tex'}")
    if not args.lean_only:
        typeset(out)
    if args.bundle:
        bundle(out, args.bundle)


if __name__ == "__main__":
    main()
