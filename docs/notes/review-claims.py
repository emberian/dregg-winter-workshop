#!/usr/bin/env python3
"""Check selected workshop statements against local receipts and explicit cost models."""
from collections import Counter
from pathlib import Path
import argparse
import json
import re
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


def claims():
    # Select the receipt by name AND scope. A deployment is a one-off charge.
    data = json.loads((HERE / "verification-costs.json").read_text())
    deployment, = (r for r in data["rows"] if (r["name"], r["scope"]) == ("CostBatch", "deployment"))
    text = (HERE / "verification-costs.md").read_text()
    gas, = re.findall(r"one-time helper deployment cost ([\d,]+) gas", text)
    yield "CostBatch deployment gas", number(gas), deployment["gas"]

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
                "Floor": 6, "Norm": 2, "CostBatch": 1}
    if counts != required:
        raise ValueError(f"incomplete coverage, found {len(tests)} checks")
    print(dict(counts))
    for mismatch in failed:
        print(mismatch)
    print(f"{len(failed)} mismatches in {len(tests)} checks")
    raise SystemExit(int(args.strict and bool(failed)))
