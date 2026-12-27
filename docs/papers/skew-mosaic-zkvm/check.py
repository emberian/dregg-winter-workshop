#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Rebuild the paper from Lean, or typeset a checked record on a separate host."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
BUNDLED = (HERE / "src" / "Dsig").is_dir()
ROOT = HERE if BUNDLED else HERE.parents[2]
NAME = "skew-mosaic-zkvm"
DRIVERS = ("ExtractTheorems.lean", "PaperBench.lean", "PaperImports.lean", "lean-toolchain")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CASES = {"surface": ["whole0", "whole3", "whole250", "part0", "part1", "part2"],
         "sbpf": [f"mapped{i}" for i in range(4)],
         "rv": [f"{mode}{i}" for i in range(3) for mode in ("blocks", "steps")]}
PACKAGES = ROOT / "solana-lift/lean/.lake/packages"
LIBS = {"Dsig": ROOT / "dsig-v2/lean", "PanZk": ROOT / "panzk/lean",
        "SolanaLift": ROOT / "solana-lift/lean", "RvLift": ROOT / "rvlift/lean",
        "Svm": PACKAGES / "svm", **dict.fromkeys(("Trjitt", "Arm", "ZellicX86", "Specs", "Tactics"),
                                                  PACKAGES / "trjitt")}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def command(args, cwd=HERE, **env):
    proc = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace", env={**os.environ, **env})
    require(proc.returncode == 0, f"{args} exited {proc.returncode}\n{proc.stdout[-4000:]}")
    return proc.stdout


def inputs():
    if BUNDLED:
        return {p.name: p for p in (HERE / "inputs").iterdir() if p.is_file()}
    s = ROOT / "solana-lift/artifacts/sbpf_cfg/torture"
    v = ROOT / "rvlift/guests"
    return {"program.so": s / "program.so", **{f"run{i}.bin": s / f"run{i}.bin" for i in range(4)},
            "guest.elf": v / "elf/rv64/cfg_torture",
            **{f"input{i}.bin": v / f"inputs/cfg_torture_{i}.bin" for i in range(3)}}


def sources(modules):
    """Use Lean's loaded module set, including plugins and transitive imports."""
    files = {n: HERE / n for n in DRIVERS}
    for mod in modules:
        root = mod.split(".")[0]
        require(root in LIBS and re.fullmatch(r"[\w.']+", mod) and ".." not in mod, f"unknown module {mod}")
        rel = mod.replace(".", "/") + ".lean"
        files["src/" + rel] = (HERE / "src" if BUNDLED else LIBS[root]) / rel
    # SolanaLift.Transfer includes this data file relative to its own source.
    files["programs/SHA256SUMS"] = (HERE if BUNDLED else ROOT / "solana-lift") / "programs/SHA256SUMS"
    # Use the interpreter bindings shipped with the pinned ELF loader.
    for rel in ("tests/lean_ffi.c", "ffi/trjitt_ffi.c", "ffi/fast_mem.h", "include/lean_svm_jit.h",
                "include/trjitt_host.h", "include/trjitt_wx_internal.h"):
        files["trjitt/" + rel] = (HERE if BUNDLED else PACKAGES) / "trjitt" / rel
    files.update({"inputs/" + name: path for name, path in inputs().items()})
    return files


def fingerprints(modules):
    return {k: sha(p.read_bytes()) for k, p in sources(modules).items()}


def inventory():
    code = (HERE / DRIVERS[0]).read_text().split("Name × Name) := #[\n", 1)[1].split("\n]", 1)[0]
    targets = []
    for line in code.splitlines():
        m = re.fullmatch(r'  \("([A-Za-z]+)", `([\w.]+), `([\w.]+)\),?', line)
        require(m, f"invalid theorem entry {line!r}")
        targets.append(m.groups())
    require(targets and all(len({t[i] for t in targets}) == len(targets) for i in [0, 2]),
            "empty or duplicate inventory")
    imports = re.findall(r"^import ([\w.]+)$", (HERE / DRIVERS[2]).read_text(), re.M)
    require(imports == ["ExtractTheorems", "PaperBench"] + sorted({t[1] for t in targets}), "wrong imports")
    return targets


def extract(out):
    print("Building +PaperImports and executing the lifters", flush=True)
    log = command(["lake", "--log-level=error", "build", "+PaperImports"])
    require("declaration uses" not in log, "incomplete proof")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp = Path(tmp)
        src, dest = tmp / "inputs", tmp / "runs"
        src.mkdir()
        for name, path in inputs().items():
            shutil.copyfile(path, src / name)
        base = (HERE if BUNDLED else PACKAGES) / "trjitt"
        prefix = Path(command(["lake", "env", "lean", "--print-prefix"]).strip())
        lib = tmp / "ffi.so"
        flags = ["-undefined", "dynamic_lookup"] if sys.platform == "darwin" else ["-Wl,-z,undefs"]
        command([os.getenv("CC", "cc"), "-shared", "-fPIC", "-O1", "-I", str(prefix / "include"),
                 "-I", str(base / "include"), "-I", str(base / "ffi"), *flags, "-o", str(lib),
                 str(base / "tests/lean_ffi.c"), str(base / "ffi/trjitt_ffi.c")])
        # Reuse the exact import maps of the two Lake targets. In the source
        # tree RvLift is provided by two libraries in different packages.
        lean = ["lake", "env", "lean", "--setup"]
        raw = command([*lean, ".lake/build/ir/PaperImports.setup.json", "PaperImports.lean"])
        command([*lean, ".lake/build/ir/PaperBench.setup.json", "--load-dynlib=" + str(lib),
                 "PaperBench.lean"], MOSAIC_INPUT=str(src), MOSAIC_OUTPUT=str(dest))
        return records(raw, dest)


def records(raw, dest):
    lines = [line.removeprefix("THEOREMS ") for line in raw.splitlines() if line.startswith("THEOREMS ")]
    require(len(lines) == 1, "expected exactly one extraction")
    r = json.loads(lines[0])
    r["sources"] = fingerprints(r["modules"])
    r["keys"], r["runs"] = {}, []
    for family, names in CASES.items():
        key = (dest / (family + ".key")).read_bytes()
        r["keys"][family] = {"bytes": len(key), "sha256": sha(key)}
        for name in names:
            row = json.loads((dest / (name + ".json")).read_text())
            w = (dest / (name + ".wit")).read_bytes()
            require((row["name"], row["family"]) == (name, family), f"mislabeled run {name}")
            if family == "sbpf":
                require(w[12:12 + len(key)] == key, "embedded registration mismatch")
            r["runs"].append(dict(row, bytes=len(w), sha256=sha(w)))
    r["descriptor"] = sha((dest / "rv.mosvk").read_bytes())
    return r


def check_record(r):
    mods = r["modules"]
    require(mods == sorted(set(mods)) and mods, "bad module inventory")
    targets = inventory()
    require([(a["label"], a["module"], a["name"]) for a in r["theorems"]] == targets,
            "theorem inventory does not match Lean")
    for a in r["theorems"]:
        require(a["module"] in mods and a["axioms"] == sorted(set(a["axioms"]))
                and set(a["axioms"]) <= ALLOWED, f"bad module or axioms for {a['name']}")
        require(not any(c in a["signature"] for c in "⋯…"), "truncated signature")
        require(re.match("theorem " + re.escape(a["name"]) + r"(?:\s|\.\{)", a["signature"]),
                f"bad signature for {a['name']}")
    require(set(r["sources"]) == set(sources(mods)), "source inventory mismatch")
    for n in DRIVERS:
        require(r["sources"][n] == sha((HERE / n).read_bytes()), f"stale driver {n}")
    require(set(r["keys"]) == set(CASES), "wrong set of registrations")
    names = [(f, n) for f in CASES for n in CASES[f]]
    require([(a["family"], a["name"]) for a in r["runs"]] == names, "incomplete or duplicate runs")
    runs = {a["name"]: a for a in r["runs"]}
    for key in [*r["keys"].values(), *r["runs"]]:
        require(key["bytes"] > 0 and re.fullmatch("[0-9a-f]{64}", key["sha256"]), "bad measurement")
    for f, cases in CASES.items():
        spec = [g[1:] for g in runs[cases[0]]["groups"]]
        for case in cases:
            a = runs[case]
            groups = a["groups"]
            require([g[1:] for g in groups] == spec and all(len(g) == 4 and g[1] > 0
                    and all(type(x) is int and x >= 0 for x in g) for g in groups), f"changed circuits in {case}")
            require(a["bytes"] > sum(n * w * 8 for n, w, _, _ in groups), f"short witness {case}")
    for name, k, start, stop, left in [("whole0", 0, 1, 1, 0), ("whole3", 3, 1, 1, 0),
                                      ("whole250", 250, 1, 1, 0), ("part0", 100, 1, 0, 150),
                                      ("part1", 100, 0, 0, 50), ("part2", 50, 0, 1, 0)]:
        a = runs[name]
        ticks = int(name[5:]) if name.startswith("whole") else 250 - left
        require([g[0] for g in a["groups"]] == [start, k, stop]
                and a["output"] == [left, 1000 + 7*ticks] and a["ram"] is None
                and a["bytes"] == 48 + 8 * sum(n * (w+1) for n, w, _, _ in a["groups"]), name)
    parts = [runs[f"part{i}"] for i in range(3)]
    require(sum(a["bytes"] for a in parts) - runs["whole250"]["bytes"] == 96, "extra headers")
    require(runs["whole250"]["output"] == parts[-1]["output"], "segmentation changed the result")
    require(r["keys"]["sbpf"]["bytes"] == 63186, "mapped key length")
    for i, k in enumerate((3, 7, 19, 37)):
        a = runs[f"mapped{i}"]
        require([g[0] for g in a["groups"]] == [1, k, 13] and a["instructions"] == 43 + 5*k
                and a["ram"] == 49 and a["groups"][1][1:] == [41, 70, 0] and a["bytes"] == 76278 + 330*k
                and int.from_bytes(bytes(a["output"]), "little") == (0x0102030405060708 + k) ^ 0x55,
                f"mapped call {i}")
    for i in range(3):
        a, b = runs[f"blocks{i}"], runs[f"steps{i}"]
        require(a["output"] == b["output"] and len(a["output"]) == 9+i
                and a["instructions"] == b["instructions"] and a["groups"][-1][0] > 0
                and any(g[0] for g in a["groups"][:-1]) and not any(g[0] for g in b["groups"][:-1]),
                f"RV schedules for input {i}")
    a, b = runs["blocks1"], runs["steps1"]
    require([a["instructions"], a["ram"], b["ram"], a["groups"][-1]] ==
            [845, 454, 520, [41, 1561, 1523, 6]], "RV worked example")
    require(re.fullmatch("[0-9a-f]{64}", r["descriptor"]), "bad descriptor")
    return runs


# A typewriter font with ligatures disabled at the individual character
# boundaries. Preserve the pretty printer's indentation and line breaks.
MATH = dict(zip("∀∃→↔∧∨¬≤≥≠∈∉×⟨⟩∘↦↑⊕⊆∩∪⋯⋅·✝",
                "forall exists to leftrightarrow land lor neg leq geq neq in notin times langle rangle circ mapsto uparrow oplus subseteq cap cup cdots cdot cdot dagger".split()))
MATH.update(dict(zip("αβγδεκλνρστφψΔΓΦ", "alpha beta gamma delta epsilon kappa lambda nu rho sigma tau varphi psi Delta Gamma Phi".split())))
ESC = {"<": r"\textless{}", ">": r"\textgreater{}", "^": r"\textasciicircum{}",
       "~": r"\textasciitilde{}", "\\": r"\textbackslash{}", " ": r"\ ", "\n": "\\\\\n"}
ESC.update({c: "\\" + c for c in "_{}#%&$"})
ESC.update({c: c + "{}" for c in "-',`"})
ESC.update({c: "\\ensuremath{\\" + cmd + "}" for c, cmd in MATH.items()})
ESC.update({c: r"\ensuremath{{}_" + str(i) + "}" for i, c in enumerate("₀₁₂₃₄₅₆₇₈₉")})


def tex(s):
    for c in s:
        require(c in ESC or (c.isascii() and c.isprintable()), f"unmapped Lean character {c!r}")
    return "".join(ESC.get(c, c) for c in s)


def appendix(record):
    digest = sha(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())
    out = ["% SHA-256 of the replay record " + digest]
    for row in record["theorems"]:
        tag = row["label"]
        out.append(r"\begin{leanbox}{" + tag + "}{" + tex(row["module"]) + "}{"
                   + ", ".join(row["axioms"] or ["none"]) + "}")
        # Only the longest signature needs more than one page. Preserve
        # every printed line, continuing the same statement number.
        lines = row["signature"].split("\n")
        parts = (len(lines) + 51) // 52
        stride = (len(lines) + parts - 1) // parts
        for i in range(0, len(lines), stride):
            if i:
                out.append(r"\end{leanbox}")
                out.append(r"\begin{leanbox}{}{" + tex(row["module"]) + r"}{continued}")
            out.append(tex("\n".join(lines[i:i+stride])))
        out.append(r"\end{leanbox}")
    return "\n".join(out) + "\n"


def measurements(record):
    tsv = ["family case regions key_bytes key_sha256 instructions instances last_region ram_ops words and_rows mul_rows witness_bytes witness_sha256".replace(" ", "\t")]
    rows, sizes, regs = [], {}, []
    for f, cases in CASES.items():
        sample = next(a for a in record["runs"] if a["name"] == cases[0])
        shape = sample["groups"]
        key = record["keys"][f]
        label = {"surface": "Surface", "sbpf": "sBPF", "rv": "RV64IMC"}[f]
        regs.append([label, len(shape), key["bytes"], *[sum(g[j] for g in shape) for j in (1, 2, 3)]])
    for a in record["runs"]:
        f, name, groups = a["family"], a["name"], a["groups"]
        k = record["keys"][f]
        words, ands, muls = (sum(g[0] * g[j] for g in groups) for j in (1, 2, 3))
        count = sum(g[0] for g in groups)
        cols = [a["instructions"], count, groups[-1][0], a["ram"], words, ands, muls, a["bytes"]]
        tsv.append("\t".join(str(x) if x is not None else "-" for x in
                             [f, name, len(groups), k["bytes"], k["sha256"], *cols, a["sha256"]]))
        if f == "surface":
            title = ("Whole " + name[5:]) if name.startswith("whole") else ("Part " + str(int(name[-1])+1))
        elif f == "sbpf":
            title = "Mapped " + str(groups[1][0])
        else:
            title = ("Blocks " if name.startswith("blocks") else "Single ") + name[-1]
        rows.append([title, *cols])
        sizes[name] = a["bytes"]

    def table(data):
        return "\n".join(" & ".join(f"{x:,}" if isinstance(x, int) else x or "--" for x in line)
                         + r" \\" for line in data) + "\n"

    parts = [sizes["part" + str(i)] for i in range(3)]
    nums = {"FullBytes": sizes["whole250"], "MaxPart": max(parts), "AllParts": sum(parts),
            "ExtraBytes": sum(parts) - sizes["whole250"],
            "NRecords": len(record["theorems"]), "NModules": len(record["modules"])}
    macros = "".join("\\newcommand{\\" + key + "}{" + f"{n:,}" + "}\n" for key, n in nums.items())
    return {"benchmarks.tsv": "\n".join(tsv) + "\n", "numbers.tex": macros,
            "registration.tex": table(regs) + "\\bottomrule\n", "costs.tex": table(rows[:6]) + "\\midrule\n"
            + table(rows[6:10]) + "\\midrule\n" + table(rows[10:]) + "\\bottomrule\n"}


def overprinted(pdf):
    """Check all multi-character words on the same page, including adjacent lines."""
    from xml.etree import ElementTree as ET
    doc = ET.fromstring(command(["pdftotext", "-bbox", str(pdf), "-"]))
    clashes, pages = [], doc.findall(".//{*}page")
    require(pages, "pdftotext found no pages")
    for page, elem in enumerate(pages, 1):
        seen = []
        for word in elem.findall(".//{*}word"):
            s = word.text or ""
            if len(s) < 3:
                continue
            l, t, r, b = [float(word.attrib[k]) for k in ("xMin", "yMin", "xMax", "yMax")]
            for x, y, u, v, text in seen:
                if min(r, u) - max(l, x) > 2 and min(b, v) - max(t, y) > .1 * min(b - t, v - y):
                    clashes.append(f"p. {page} {text} / {s}")
            seen.append((l, t, r, b, s))
        require(seen, f"blank page {page}")
    return clashes


def manuscript():
    main = (HERE / "main.tex").read_text()
    meta = json.loads((HERE / "hexagon_meta.json").read_text())
    plain = " ".join(main.split())
    require(not re.search(r"(?i)\b(?:lane|wave)\b|dregg|SolanaSquared|SSQBDEC1",
                          plain + json.dumps(meta)), "internal name in the article")
    require(meta["title"] in plain and meta["abstract"] in plain, "metadata and manuscript differ")
    require(r"\begin{leanbox}" not in main and main.count(r"\input{generated_theorems}") == 1,
            "theorem boxes must come from Lean")
    for path in ("registration", "costs", "numbers"):
        require(main.count(r"\input{" + path + "}") == 1, f"missing or repeated {path}")
    labels = re.findall(r"\\(?:ref|pageref)\{stmt:([A-Za-z]+)\}", main)
    require(set(labels) == {t[0] for t in inventory()}, "not all statements are cited")


def check_log(log):
    require(re.findall(r"^MosaicBox-([A-Za-z]+)$", log, re.M) == [t[0] for t in inventory()],
            "wrong order or multiplicity of printed boxes")
    bad = [s for s in log.splitlines() if re.search(
        r"(Over|Under)full \\[hv]box|Warning|undefined (references|citations)|multiply defined|Missing character:", s)]
    require(not bad, "\n".join(bad[:25]))


def typeset(out):
    shutil.copyfile(HERE / "main.tex", out / "main.tex")
    for _ in range(3):
        command(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                 "-file-line-error", "main.tex"], out, SOURCE_DATE_EPOCH="1798329600", FORCE_SOURCE_DATE="1")
    check_log((out / "main.log").read_text(errors="replace"))
    pdf = out / "main.pdf"
    text = command(["pdftotext", "-layout", str(pdf), "-"])
    require(not set("«»„") & set(text) and "??" not in text, "ligature or unresolved reference")
    require(not re.search(r"(?i)\b(?:lane|wave)\b|dregg|SolanaSquared|SSQBDEC1", text),
            "internal name in typeset paper")
    clash = overprinted(pdf)
    require(not clash, "overprint\n" + "\n".join(clash[:30]))
    print("PDF checked, zero clashes", pdf)


def standalone_config(modules):
    libs = "".join(f'lean_lib {root} where\n  srcDir := "src"\n' for root in
                   sorted({mod.split(".")[0] for mod in modules}))
    # Keep the package prefix that tests/lean_ffi.c exports.
    return ("import Lake\nopen Lake DSL\npackage trjitt\n\n" + libs +
            "lean_lib ExtractTheorems\nlean_lib PaperBench\n@[default_target]\nlean_lib PaperImports\n").encode()


def bundle(path, r, out):
    files = {name: p.read_bytes() for name, p in sources(r["modules"]).items()}
    for name, data in files.items():
        require(sha(data) == r["sources"][name], f"wrong source or input for archive {name}")
    files["lakefile.lean"] = standalone_config(r["modules"])
    licenses = {"LICENSE": ROOT / "LICENSE"}
    for dep in ("trjitt", "svm"):
        name = "licenses/" + dep + ".txt"
        licenses[name] = HERE / name if BUNDLED else PACKAGES / dep / "LICENSE"
    files.update({n: p.read_bytes() for n, p in licenses.items()})
    for name in ("main.tex", "hexagon_meta.json", "README.md", "check.py", "verify_paper_claims.py",
                 "run_benchmarks.sh"):
        files[name] = (HERE / name).read_bytes()
    for name in ("replay.json", "benchmarks.tsv", "generated_theorems.tex",
                 "numbers.tex", "costs.tex", "registration.tex", "main.pdf"):
        files[name] = (out / name).read_bytes()
    files["SHA256SUMS"] = "".join(f"{sha(data)}  {n}\n" for n, data in sorted(files.items())).encode()
    with zipfile.ZipFile(path, "w") as z:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(NAME + "/" + name)
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            z.writestr(info, data, zipfile.ZIP_DEFLATED, compresslevel=9)
    print(f"Archived {len(files)} files in {path}")


def verify_bundle():
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(sha((HERE / name).read_bytes()) == digest, f"changed archive member {name}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=HERE / ".lake" / "paper")
    p.add_argument("--bundle", type=Path, help="write a self-contained source and PDF archive")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--typeset-from", type=Path, help="replay.json from the build host, without running Lean")
    mode.add_argument("--lean-only", action="store_true", help="check the proofs and measurements without TeX")
    mode.add_argument("--extract", action="store_true", help="produce a new replay.json for editorial review")
    p.add_argument("--refresh", action="store_true", help="update the two checked-in quotations and data files")
    args = p.parse_args()
    out = args.out.resolve()
    require(out != HERE, "choose a separate output directory")
    require(not args.bundle or not (args.lean_only or args.extract), "the archive needs a PDF")
    require(not args.refresh or not (BUNDLED or args.extract), "refresh in the source project only")
    if BUNDLED:
        verify_bundle()
    out.mkdir(parents=True, exist_ok=True)
    r = json.loads(args.typeset_from.read_text()) if args.typeset_from else extract(out)
    check_record(r)
    if BUNDLED:
        require(r == json.loads((HERE / "replay.json").read_text()), "replay differs from the archive")
    (out / "replay.json").write_text(json.dumps(r, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    print(len(r["modules"]), "modules,", len(r["theorems"]), "theorems,", len(r["runs"]), "executions")
    if args.extract:
        return
    manuscript()
    generated = measurements(r)
    generated["generated_theorems.tex"] = appendix(r)
    for name, data in generated.items():
        (out / name).write_text(data)
        if name in ("benchmarks.tsv", "generated_theorems.tex") or BUNDLED:
            if args.refresh:
                (HERE / name).write_text(data)
            require((HERE / name).read_text() == data, f"{name} differs from the replay")
    if not args.lean_only:
        typeset(out)
    if args.bundle:
        bundle(args.bundle, r, out)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError) as e:
        sys.exit(f"paper check failed: {e}")
