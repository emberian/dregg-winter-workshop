#!/usr/bin/env python3
"""Check selected workshop statements against local receipts and explicit cost models."""
from collections import Counter
from pathlib import Path
import argparse
import json
import re
import sys
from fractions import Fraction
from math import comb

HERE = Path(__file__).resolve().parent


def number(s):
    return int(s.replace(",", "").replace("−", "-"))


def table(text, first_column):
    rows = iter(text.splitlines())
    header = next(row for row in rows if row.startswith("| " + first_column + " |"))
    split = lambda s: [x.strip() for x in s.strip("|").split("|")]
    fields = split(header)
    next(rows)
    for row in rows:
        if not row.startswith("|"):
            break
        yield dict(zip(fields, split(row), strict=True))


def check(equalities):
    failed = []
    counts = Counter()
    for name, actual, expected in equalities:
        counts[name.split()[0]] += 1
        if actual != expected:
            failed.append(f"{name} reports {actual}, expected {expected}")
    return counts, failed


def transport(data, report):
    # Exercise the actual offline call encoders. Pin the selector so this
    # remains a pure checkout check without cast, Anvil or any RPC calls.
    sys.path.insert(0, str(HERE.parents[1] / "dreggference/scripts"))
    try:
        import cost_host as host
        import settlement_budget
        import spend_price
    finally:
        sys.path.pop(0)
    name = "smoke_and_row_evmunique80"
    excluded, = (row for row in data["excluded"] if row["name"] == name)
    meta = json.loads((host.FIX / f"{name}.json").read_text())
    vk = bytes.fromhex((host.FIX / "smoke_and_row.vk.hex").read_text())
    proof = bytes.fromhex((host.FIX / f"{name}.proof.hex").read_text())
    payload = host.num(len(vk), 4) + vk + proof
    call = bytes.fromhex("1cde29ca") + host.args(
        bytes.fromhex(meta["vk_digest"] + meta["statements_root"]), (host.blob(payload),))
    yield "Osaka excluded transport", {k: v for k, v in excluded.items() if k != "model"}, host.at_osaka_cap(name, call)
    yield "Osaka excluded from accepted rows", any(row["name"] == name for row in data["rows"]), False
    total, = re.findall(r"modeled ([\d,]+)-gas transaction", report)
    model = excluded["model"]
    yield "Osaka independent model", model["total"], number(total)
    intrinsic, floor, modeled = settlement_budget.costs(call, model["execution_derived_from_total_minus_intrinsic"])
    yield "Osaka transaction", (excluded["intrinsic"], excluded["floor"], model["total"]), (intrinsic, floor, modeled)
    yield "Osaka cap exceeded", model["total"] > excluded["cap"] == 2**24, True

    report = (HERE / "workshop-floors.md").read_text()
    archive = json.loads((HERE / "direct-p3-payment.json").read_text())
    totals = {label.replace(" · ", ", "): bill for name,label,bill in spend_price.direct_catalog(archive)
              if name == "Transfer through recipient exit"}
    for row in table(report, "Browser run"):
        label = row["Browser run"]
        bill = totals[label]
        actual = tuple(number(row[k]) for k in ("Calls through exit", "Gas", "Calldata bytes"))
        yield f"DirectP3 {label} bill", actual, (bill["tx"], bill["gas"], bill["data"])
        yield f"DirectP3 {label} proving time", row["Browser proving time"], f'{bill["browser_prove_ms"]/1000:.2f} s'
    first, second = (totals[f"Folded, log inverse rate {r}"] for r in (5, 8))
    saving, = re.findall(r"rate 8 saved ([\d,]+) gas", report)
    extra, = re.findall(r"adding ([\d.]+) seconds of proving", report)
    yield "DirectP3 gas saved", number(saving), first["gas"] - second["gas"]
    yield "DirectP3 proving delta", extra, f'{(second["browser_prove_ms"] - first["browser_prove_ms"])/1000:.2f}'

    report = (HERE / "seal-budgets.md").read_text()
    seeded, = re.findall(r"\[([\d,]+)-byte proposed call\]", report)
    peak, = re.findall(r"needs \*\*([\d,]+) bytes\*\* for the call", report)
    samples, = (row["Proof bytes for seeds 23, 24, 25"] for row in table(report, "Slab profile")
                if row["Slab profile"] == "Standard128")
    call, proof = settlement_budget.immediate_call()
    yield "Quarter seeded call", number(seeded), len(call)
    sizes = list(map(number, samples.split(" / ")))
    yield "Quarter seeded proof", sizes[0], len(proof)
    padded = lambda n: n + (-n % 32)
    yield "Quarter largest observed call", number(peak), len(call) - padded(len(proof)) + padded(max(sizes))


def placement():
    text = (HERE / "guest-capacity.md").read_text()
    capacity, = re.findall(r"q32 layout has ([\d,]+) usable words", text)
    records = {}
    for row in table(text, "Registration bytes"):
        book, tiled, masks, padding, slack = map(number, row.values())
        records[book] = (tiled, masks, slack)
        yield f"Placement {book} padding", padding, -(5 * masks) % 256
        yield f"Placement {book} slack", slack, number(capacity) - tiled - 5 * masks - padding
    summary, = re.findall(r"The ([\d,]+)-byte book.*?charges ([\d,]+) words.*?slack is ([\d,]+) words after ([\d,]+) masks", text, re.S)
    book, tiled, slack, masks = map(number, summary)
    yield "Placement summary", (tiled, masks, slack), records[book]


def claims():
    # Select the receipt by name AND scope. A deployment is a one-off charge.
    data = json.loads((HERE / "verification-costs.json").read_text())
    deployment, = (r for r in data["rows"] if (r["name"], r["scope"]) == ("CostBatch", "deployment"))
    text = (HERE / "verification-costs.md").read_text()
    gas, = re.findall(r"one-time helper deployment cost ([\d,]+) gas", text)
    yield "CostBatch deployment gas", number(gas), deployment["gas"]

    yield from transport(data, text)
    yield from placement()

    # These are paper bounds under the all-nonzero assumption, not VM receipts.
    text = (HERE / "p3-binary-whir.md").read_text()
    for row in table(text, "Goal"):
        if row["Goal"] not in ("2M", "8M"):
            continue
        cap = int(row["Goal"][:-1]) * 10**6
        size = number(row["Maximum nonzero bytes"])
        work = number(row["Execution left at that maximum"])
        yield f"Floor {cap} max bytes", size, (cap - 21000) // 40
        yield f"Floor {cap} work", work, cap - 21000 - 16 * size
        yield f"Floor {cap} total", max(21000 + size * 40, 21000 + size * 16 + work), cap

    text = (HERE.parent / "foundations/ethereum-settlement-critique.md").read_text()
    for row in table(text, "Transfers"):
        n = number(row["Transfers"])
        batch = number(row["With 512 B per transfer"])
        room = row["Room for all checkpoint calls at $5 each"]
        yield f"Effects {n} headroom", room, f"{(n * 4711373 - batch) / 1e6:.2f}M"

    text = (HERE / "solana-invoice.md").read_text()
    key = "Actual lamports over five spends"
    rows = {r[key]: r for r in table(text, key)}
    for policy in ("Paid exits", "Subsidized exits"):
        amount = lambda label: number(rows[label][policy])
        margin = amount("Service fees") - amount("Signature fees including stale retry") - amount("Durable account balances")
        yield f"Invoice {policy} margin", amount("Operator margin"), margin

    # Compact uses one segment bit and Quarter two. The common capacity
    # gives six instance bits in each case. See dsig-keccak-gkr/src/proof.rs.
    text = (HERE.parent / "papers/keccak-bridge/main.typ").read_text()
    for name, rounds, bits, pattern in [
        ("Compact", 12, 1, r"12\(14\+36\)\+22\+4=(\d+)"),
        ("Quarter", 6, 2, r"6\(2\(m\+2\)\+36\)\+30=(\d+)"),
    ]:
        reported, = re.findall(pattern, text)
        yield f"Keccak {name} elements", int(reported), rounds * (2 * (6 + bits) + 36) + 22 + (2 << bits)

    # Check only the numerical counterexample and the advertised ratio.
    # This does not validate the probability model or prove completeness.
    text = (HERE.parent / "foundations/norm-batch.md").read_text()
    if "233/27.37 < 256/30" not in text or "1.087 · 2⁻¹²⁸" not in text:
        raise ValueError("Review changed norm parameters")
    mass = (Fraction(comb(256, 29), 2) + comb(256, 30) * Fraction(
        sum(comb(60, j) for j in range(28)), 2**60)) / 2**256
    yield "Norm tail exceeds target", mass > Fraction(1087, 1000 * 2**128), True
    yield "Norm revised cutoff preserves ratio", Fraction(23300, 2737) < Fraction(256, 30), True

    # Stress the upper edge of every discrete bin, including negative knots.
    text = (HERE / "softmax-buckets.md").read_text()
    for literal in ["spacing h = 1/16", "τ = 2⁻¹⁶", "C = 2(J+1) + 1/1024"]:
        if literal not in text:
            raise ValueError("Update the model for changed parameters: " + literal)
    h, tau = Fraction(1, 16), Fraction(1, 65536)
    for n in range(-2048, 2048):
        k = n * h
        shift = 2 * (k // 2 + 1) + Fraction(1, 1024)
        yield f"Softmax knot {n} upper bound", k + h + 2 * tau <= shift, True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true", help="fail on any reported discrepancy")
    args = parser.parse_args()
    tests = list(claims())
    counts, failed = check(tests)
    required = {"Softmax": 4096, "Effects": 7, "Invoice": 2, "Keccak": 2,
                "Floor": 6, "Norm": 2, "CostBatch": 1, "Osaka": 5, "Quarter": 3, "Placement": 5, "DirectP3": 10}
    if counts != required:
        raise ValueError(f"incomplete coverage, found {len(tests)} checks")
    print(dict(counts))
    for mismatch in failed:
        print(mismatch)
    print(f"{len(failed)} mismatches in {len(tests)} checks")
    raise SystemExit(int(args.strict and bool(failed)))
