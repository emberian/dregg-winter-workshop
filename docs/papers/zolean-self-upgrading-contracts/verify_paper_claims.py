#!/usr/bin/env python3
"""Check the theorem boxes, abstract, and captured upgrade measurements.

Run with --write after a fresh checkout to generate the TeX include. By default
the verifier builds the named modules and compares the include byte for byte
against a fresh extraction. --no-lake checks only text and source identities.
No mode repeats the measurements or verifies the prose interpreting a theorem.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DOCS = HERE.parents[1]
ROOT = DOCS.parent
EXE = "zolean-paper-theorems"
BOXES = DOCS / ".lake/build/zolean-theorems.tex"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def extract(write):
    def lake(*args, capture=False):
        return subprocess.run(
            ["lake", *args], cwd=DOCS, text=True, check=True,
            stdout=subprocess.PIPE if capture else None,
        ).stdout

    modules = lake("-q", "exe", EXE, "--modules", capture=True).splitlines()
    require(modules and all(re.fullmatch(r"PanZk\.[A-Za-z0-9_.]+", m) for m in modules),
            f"unexpected module list {modules}")
    lake("-q", "build", *("+" + m for m in modules))
    lake("exe", EXE, *([] if write else ["--check"]), str(BOXES))


def check_boxes(tex, body):
    require(re.search(r"\\input\{\.\./\.\./\.lake/build/zolean-theorems\.tex\}", tex),
            "missing generated theorem include")
    boxes = BOXES.read_text()
    records = re.findall(r"^% declaration (\w+) ([\w.]+) ([\w.']+)$", boxes, re.M)
    require(records, "no declarations found")
    labels = [label for label, _, _ in records]
    require(len(set(labels)) == len(labels), "duplicate theorem labels")
    macros = re.findall(r"\\newcommand\{\\Lean([A-Za-z]+)\}\{\\begin\{leanbox\}", boxes)
    require(macros == labels, "extraction index differs from box definitions")
    uses = re.findall(r"\\Lean([A-Za-z]+)\b", body)
    require(Counter(uses) == Counter(labels),
            f"each theorem box must appear once, got {Counter(uses)} for {labels}")
    sources = re.findall(r"^% source ([\w./-]+) ([a-f0-9]{40})$", boxes, re.M)
    expected = {"panzk/lean/" + mod.replace(".", "/") + ".lean" for _, mod, _ in records}
    require({p for p, _ in sources} == expected, "module list differs from source list")
    for path, expected_id in sources:
        data = (ROOT / path).read_bytes()
        actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        require(actual == expected_id, f"source changed, regenerate the boxes for {path}")
    print(f"{len(labels)} boxes in the paper, {len(sources)} module sources match")


def plain(s):
    s = re.sub(r"\\(?:texttt|textbf|emph|textit|textsf|mbox)\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\\([&#%_$])", r"\1", s)
    s = s.replace("~", " ").replace("\\,", " ").replace("$", "")
    return " ".join(s.split())


def check_meta(tex, body):
    meta = json.loads((HERE / "hexagon_meta.json").read_text())
    require(plain(meta["title"]) and plain(meta["title"]) in plain(tex),
            "metadata title absent from the paper")
    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, re.S)
    if not abstract:
        abstract = re.search(r"\\textbf\{Abstract\.\}\s*\\quad(.*?)\\par\b", body, re.S)
    require(abstract and plain(abstract[1]) == plain(meta["abstract"]),
            "abstract differs from hexagon_meta.json")
    require(re.search(r"\\documentclass\[[^\]]*10pt,[^\]]*twocolumn[^\]]*\]\{article\}", tex)
            and "newtxtext" in tex and "newtxmath" in tex, "paper format changed")
    print("title and abstract match Hexagon metadata")


def result(log, label):
    rows = re.findall(rf"^{label} (.+)$", log, re.M)
    require(len(rows) == 1, f"expected one {label} row in benchmark.txt")
    pairs = re.findall(r"\b(\w+)=(\S+)", rows[0])
    require(len(dict(pairs)) == len(pairs), f"duplicate keys in {label}")
    return dict(pairs)


def check_measurements(tex, body):
    log = (HERE / "benchmark.txt").read_text()
    row = result(log, "ESCROW_RESULT")
    factory = result(log, "ESCROW_FACTORY")
    genesis = result(log, "ESCROW_GENESIS")
    offer = result(log, "ESCROW_DEFER")
    isolated = result(log, "Isolated ESCROW_RESULT")
    baseline = result(log, "Baseline ESCROW_FACTORY")
    prior = re.findall(r"^hidden wallet VmHWM:\s+(\d+) kB$", log, re.M)
    require(len(prior) == 1, "missing earlier holder measurement")
    require(row["certified"] == "true" and genesis["shards"] == "2" and
            row["shards"] == offer["shards"] == "8", "wrong certificate coverage")
    require(isolated["certified"] == "false" and isolated["shards"] == "0",
            "isolated test includes an offer")
    require(factory["source"] == "checked-files" and factory["constructed"] == baseline["constructed"] == "0",
            "preparation sample did not reuse checked files")
    for sample in (row, factory, isolated):
        require(0 < int(sample["vmhwm_kib"]) * 1024 < 10**9, "peak must be below one decimal GB")
    require(round(int(prior[0]) / 1024, 1) == 59.1, "previous holder peak changed")
    require(int(row["old_steps"]) - int(row["new_steps"]) == 4, "different verifier costs")
    for sample in (row, offer):
        require(0 < int(sample["proof_bytes"]) < int(sample["leg_bytes"]), "invalid payload size")
    values = {
        "Certified": "yes", "Shards": row["shards"], "PeakKiB": row["vmhwm_kib"],
        "ProofBytes": row["proof_bytes"], "VerifyUS": row["verify_us"], "Leg": row["leg_bytes"],
        "ProveUS": row["prove_us"], "OldSteps": row["old_steps"], "NewSteps": row["new_steps"],
        "DeferBytes": offer["proof_bytes"], "DeferUS": offer["verify_us"], "DeferLeg": offer["leg_bytes"],
        "GenesisBytes": genesis["proof_bytes"], "GenesisUS": genesis["verify_us"],
        "FactoryKiB": factory["vmhwm_kib"], "PrepareUS": factory["prepare_us"],
        "BaselineKiB": baseline["vmhwm_kib"], "BaselineUS": baseline["prepare_us"],
        "IsolatedKiB": isolated["vmhwm_kib"], "PriorKiB": prior[0],
    }
    for key, value in values.items():
        macro = "Run" + key
        if key not in {"Shards", "Certified"}:
            require(int(value) > 0, f"invalid measurement for {macro}")
        actual = re.findall(r"\\newcommand\{\\" + macro + r"\}\{([^{}]*)\}", tex)
        require(actual == [str(value)], f"expected {macro} = {value}, got {actual}")
        require(re.search(r"\\" + macro + r"\b", body), f"{macro} missing in the paper")
    print(f"{len(values)} measurement fields match the recorded runs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the TeX include")
    mode.add_argument("--no-lake", action="store_true", help="only compare existing files")
    args = parser.parse_args()
    tex = re.sub(r"(?<!\\)%.*", "", (HERE / "main.tex").read_text())
    body = tex.split(r"\begin{document}", 1)[-1].split(r"\end{document}", 1)[0]
    check_meta(tex, body)
    check_measurements(tex, body)
    if args.no_lake:
        print("Skipping .olean replay. Theorem text and axioms are unchecked.")
    else:
        extract(args.write)
    check_boxes(tex, body)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"paper check failed: {exc}")
