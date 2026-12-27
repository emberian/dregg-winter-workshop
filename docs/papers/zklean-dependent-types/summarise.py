#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compute coverage and cost summaries from data/ and the published projection rates.

  python3 summarise.py            write numbers.tex
  python3 summarise.py --check    fail if numbers.tex is not what data/ gives

data/samples.tsv       the requested names: which sample, whether Lean 4.37.1 has them, kind, universe parameters
data/declarations.tsv.gz  one row for each #DEF/#THM of both samples and all they use (rows `decl`), and one for each requested
                       name with the outcome of its dependency cone (rows `target`)
data/proofs.tsv        one row for each attempted argument
data/before.tsv        the same check with projections rewritten in values only
data/reference.tsv     the two reference theorems, three arguments each in one process
data/riscv.tsv         instructions executed by the RV64 build of nanoda
data/rvlift.tsv        measured lean_prop guest, fresh hiding proofs under one checked RvLift key
data/zkpi.tsv          zkPi's published Lean 4 library results (name, success, times in seconds)
"""
import csv, gzip, re, statistics as st, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Magnetar's proving time in seconds by the base-2 logarithm of the trace length (ePrint 2026/2423, Table 6). Longer executions
# are taken as separate traces of 2^22 cycles, with nothing for joining them.
MAGNETAR = {16: 0.035, 18: 0.059, 20: 0.157, 22: 0.547}


def projected(cycles):
    whole, rest = divmod(cycles, 1 << 22)
    return whole * MAGNETAR[22] + (min(t for k, t in MAGNETAR.items() if rest <= 1 << k) if rest else 0)



def rows(name):
    opener = gzip.open if name.endswith(".gz") else open
    with opener(HERE / "data" / name, "rt", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


CAUSES = [   # pattern in the reason, cause, kind
    (r"count exceeds 16-bit lane", "more than 65,535 expressions or facts", "size"),
    (r"cut table|cut fact|log_k|capacity|exceeds", "another table is full", "size"),
    (r"unary NatLit", "arithmetic on numerals other than $+$ and $\\times$", "calculus"),
    (r"string literals", "string literal", "calculus"),
    (r"raw Proj|projection", "projection not rewritten", "calculus"),
    (r"not definitionally equal|def-eq failure", "conversion not found, $\\eta$ for structures included", "both"),
    (r"typing of a conversion depends", "type of a conversion step not found", "search"),
    (r"over budget", "stopped at the limit on memory or time", "search"),
]


def cause(reason):
    for pat, c, k in CAUSES:
        if re.search(pat, reason):
            return c, k
    return "other", "--"


def q(v, p):
    v = sorted(v)
    return v[min(int(len(v) * p), len(v) - 1)]


def num(x, d=0):
    s = f"{x:,.{d}f}"
    return s.replace(",", "{,}")


def sig(x):
    return num(x, 0 if x >= 100 else 1 if x >= 10 else 2)


def main():
    out = {}
    samples, decls, proofs = rows("samples.tsv"), rows("declarations.tsv.gz"), rows("proofs.tsv")
    decl = {r["name"]: r for r in decls if r["row"] == "decl"}
    target = {r["name"]: r for r in decls if r["row"] == "target"}
    proved = {r["name"]: r for r in proofs if r["status"] == "ok"}
    if len(decl) + len(target) != len(decls) or len(proved) != len(proofs):
        sys.exit("expected unique declaration and target rows and one verified argument per name")
    if any(r["threads"] != "8" for r in proofs):
        sys.exit("Table 4 requires eight threads per measured argument")
    zk = {}
    for r in rows("zkpi.tsv"):
        zk[r["name"]] = zk.get(r["name"], False) or r["success"] == "1"
    names = list(dict.fromkeys(r["name"] for r in samples if r["source"] == "names"))
    here = {r["name"]: r for r in samples if r["source"] == "names" and r["status"] == "present"}
    init = {r["name"]: r for r in samples if r["source"] != "names"}
    out["ZkpiListed"], out["ZkpiPresent"] = num(len(names)), num(len(here))
    out["ZkpiOpaque"] = str(sum(r["kind"] == "opaque" for r in here.values()))
    out["InitSample"], out["InitTotal"] = num(len(init)), num(int((HERE / "data/init_total.txt").read_text()))
    for tag, sample in (("Zkpi", here), ("Init", init)):
        body = [n for n in sample if n in decl]
        cert = [n for n in body if decl[n]["status"] == "ok" or decl[n]["stage"] in ("witness", "goal")]
        own = [n for n in body if decl[n]["status"] == "ok"]
        prov = [n for n in own if n in proved]
        cone = [n for n in own if int(target[n]["facts"]) == 0]
        out[tag + "Checked"] = num(len(body))
        for k, v in (("Cert", cert), ("Own", own), ("Proved", prov), ("Cone", cone)):
            out[tag + k] = num(len(v))
            out[tag + k + "Pct"] = f"{100 * len(v) / len(body):.1f}"
        if tag == "Zkpi":
            t = sum(zk.get(n, False) for n in body)
            out["ZkpiTheirs"], out["ZkpiTheirsPct"] = num(t), f"{100 * t / len(body):.1f}"
            both = sum(zk.get(n, False) for n in cone)
            out["ZkpiBoth"], out["ZkpiOnlyTheirs"] = num(both), num(t - both)
    both = {n for n in list(here) + list(init) if n in decl}
    if set(proved) != {n for n in both if decl[n]["status"] == "ok"}:
        sys.exit("the cost sample must match the accepted sample declarations")
    out["Overlap"] = num(len(here.keys() & init.keys() & decl.keys()))
    out["PolyShare"] = f"{100 * sum(int(decl[n]['lparams']) > 0 for n in both) / len(both):.0f}"
    out["ConeDecls"] = num(len(decl))
    out["ConeOkPct"] = f"{100 * sum(r['status'] == 'ok' for r in decl.values()) / len(decl):.1f}"
    old = {r["name"]: r for r in rows("before.tsv")}
    out["OldOwn"] = num(sum(old[n]["status"] == "ok" for n in both))
    out["NewOwn"] = num(sum(decl[n]["status"] == "ok" for n in both))

    count = {}
    for r in decl.values():
        if r["status"] != "ok":
            c = cause(r["reason"])
            count[c] = count.get(c, 0) + 1
    out["FailureRows"] = " \\\\\n".join(f"{c} & {k} & {num(n)}" for (c, k), n in sorted(count.items(), key=lambda x: -x[1])) + " \\\\"

    P = [proved[n] for n in both if n in proved]
    out["ProvedN"] = num(len(P))
    load = [float(r["load1"]) for r in P]
    out["CostLoadMin"], out["CostLoadMed"], out["CostLoadMax"] = (num(x, 1) for x in (min(load), st.median(load), max(load)))
    f = lambda k, s=1.0: [float(r[k]) * s for r in P]
    lines = [("Facts", f("facts"), num), ("Procedure calls", f("acts"), num), ("Committed 64-bit words ($10^6$)", f("words", 1e-6), sig),
             ("Prove (s)", f("prove_ms", 1e-3), sig), ("Verify (ms)", f("verify_ms"), sig), ("Argument (kB)", f("proof_bytes", 1e-3), num),
             ("Peak memory (GB)", f("peak_rss_kb", 1.024e-6), sig)]
    out["CostRows"] = " \\\\\n".join(f"{l} & " + " & ".join(g(x) for x in (st.median(v), q(v, .9), q(v, .95), max(v))) for l, v, g in lines) + " \\\\"
    out["ProveMed"], out["VerifyMed"], out["BytesMed"] = sig(st.median(f("prove_ms", 1e-3))), num(st.median(f("verify_ms"))), num(st.median(f("proof_bytes", 1e-3)))
    small = [r for r in P if int(r["facts"]) <= 100]
    out["SmallN"] = num(len(small))
    out["SmallFacts"], out["SmallProve"] = "100", sig(st.median([float(r["prove_ms"]) / 1e3 for r in small]))

    ok = [r for r in rows("zkpi.tsv") if r["success"] == "1"]
    out["ZkpiRows"] = num(len(rows("zkpi.tsv")))
    out["ZkpiUniqueOk"] = num(sum(zk.values()))
    out["ZkpiTheirsAll"] = num(len(ok))
    out["ZkpiProveMed"], out["ZkpiSetupMed"] = num(st.median(float(r["prove_s"]) for r in ok)), num(st.median(float(r["setup_s"]) for r in ok))

    ref = rows("reference.tsv")
    by = {}
    for r in ref:
        by.setdefault(r["name"], []).append(r)
    one, rt = by["ZkLeanBench.one_add_one"], by["ZkLeanBench.u64_roundtrip"]
    s = lambda r: float(r["prove_ms"]) / 1e3
    out["ColdRow"] = f"three arguments for $1 + 1 = 2$ made one after the other in a fresh process take {sig(s(one[0]))}, {sig(s(one[1]))} and {sig(s(one[2]))}\\,s"
    load = [float(r["load1"]) for r in ref]
    out["RefLoadMin"], out["RefLoadMax"] = num(min(load), 1), num(max(load), 1)
    out["RoundFacts"] = num(int(rt[0]["facts"]))
    out["RoundDirect"] = sig(st.median(map(s, rt)))
    out["RoundMem"] = sig(max(float(r["peak_rss_kb"]) for r in rt) * 1.024e-6)
    rv = {r["name"]: r for r in rows("riscv.tsv")}
    tot = lambda n: int(rv[n]["total"])
    chk = lambda n: int(rv[n]["total"]) - int(rv[n]["parse"])
    out["RoundRv"] = sig(projected(tot("ZkLeanBench.u64_roundtrip")))
    direct = {n: float(r["prove_ms"]) / 1e3 for n, r in proved.items()}
    direct |= {n: st.median(map(s, v)) for n, v in by.items()}
    sample = [n for n in rv if not n.startswith("ZkLeanBench.")]
    out["RvN"] = num(len(sample))
    out["RvCheckShare"] = f"{100 * st.median(chk(n) / tot(n) for n in sample):.0f}"
    paired = sorted((n for n in sample if n in direct), key=tot)
    ratio = [direct[n] / projected(tot(n)) for n in paired]
    out["RvPaired"] = num(len(paired))
    wins = sum(x > 1 for x in ratio)
    out["RvRatioText"] = (f"the shorter one for {wins} of the {len(paired)} declarations that both routes handled; "
                          f"the ratio of direct to projected time is {st.median(ratio):.1f} at the median and ranges from {min(ratio):.1f} to {max(ratio):.0f}")
    pick = [paired[int(p * (len(paired) - 1))] for p in (0, .25, .5, .75, 1)]
    shown = pick + ["ZkLeanBench.one_add_one", "ZkLeanBench.u64_roundtrip"]
    short = lambda n: "\\texttt{" + ".".join(n.replace("ZkLeanBench.", "").split(".")[-2:]).replace("_", "\\_") + "}"
    out["RvRows"] = " \\\\\n".join((("\\midrule\n" if i == len(pick) else "") + f"{short(n)} & {sig(tot(n) / 1e6)} & {sig(chk(n) / 1e6)} & "
                                   f"{sig(projected(tot(n)))} & {sig(direct[n])}") for i, n in enumerate(shown)) + " \\\\"
    # The small implication guest has its own checker, workload and host load.
    # Never use its time as a rate for nanoda or add it to the paired ratios.
    runs = rows("rvlift.tsv")
    if len(runs) < 3 or [int(r["iter"]) for r in runs] != list(range(1, len(runs) + 1)):
        sys.exit("expected at least three consecutive RvLift trials")
    for k in ("elf_sha256", "instructions", "key_bytes", "words", "threads"):
        if len({r[k] for r in runs}) != 1:
            sys.exit(f"inconsistent RvLift {k}")
    if len({r["proof_sha256"] for r in runs}) != len(runs):
        sys.exit("repeated RvLift proof")
    for r in runs:
        if not all(re.fullmatch("[a-f0-9]{64}", r[k]) for k in ("proof_sha256", "elf_sha256")):
            sys.exit("invalid RvLift digest")
        if not 0 <= float(r["load1"]) < float("inf") or not all(
                0 < float(r[k]) < float("inf") for k in ("prove_ms", "verify_ms", "warm_verify_ms",
                    "witness_ms", "instructions", "key_bytes", "words", "threads", "proof_bytes")):
            sys.exit("invalid RvLift measurement")
    out["RvLiftTrials"] = num(len(runs))
    out["RvLiftInstructions"] = num(int(runs[0]["instructions"]))
    out["RvLiftThreads"] = num(int(runs[0]["threads"]))
    out["RvLiftKeyBytes"] = num(int(runs[0]["key_bytes"]))
    out["RvLiftLoad"] = num(st.median(float(r["load1"]) for r in runs), 1)
    out["RvLiftRows"] = " \\\\\n".join(
        f"{label} & " + " & ".join(g(x) for x in (st.median(v), min(v), max(v)))
        for label, k, g in (("Witness (ms)", "witness_ms", sig), ("Prove (ms)", "prove_ms", sig),
                            ("Verify, first (ms)", "verify_ms", sig), ("Verify, repeated (ms)", "warm_verify_ms", sig),
                            ("Argument (bytes)", "proof_bytes", num))
        for v in [[float(r[k]) for r in runs]]) + " \\\\"
    out["Machine"] = "48 threads of an AMD EPYC ``Milan''"
    tex = "% Written by summarise.py from data/. Do not edit.\n" + "".join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k, v in out.items())
    path = HERE / "numbers.tex"
    if "--check" in sys.argv:
        if path.read_text() != tex:
            sys.exit("numbers.tex is not what data/ gives")
        print("numbers.tex agrees with data/")
    else:
        path.write_text(tex)
        print(tex)


main()
