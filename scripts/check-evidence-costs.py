#!/usr/bin/env python3
"""Cross-check local measurement tables and reject oversize proof-call plans.

Checks arithmetic on the recorded samples only. No chain access or proof execution.
"""
from argparse import ArgumentParser
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / "docs/notes"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(note, heading):
    lines = (NOTES / (note + ".md")).read_text().splitlines()
    at, = (i for i, s in enumerate(lines) if s.startswith("| " + heading + " |"))
    rows = []
    for s in lines[at+2:]:
        if not s.startswith("|"):
            break
        cells = [c.strip().replace("**", "") for c in s.strip("|").split("|")]
        row = [int(c.replace(",", "")) if re.fullmatch(r"\d[\d,]*", c) else c for c in cells]
        require(len(row) == lines[at].count("|") - 1, f"bad row {s}")
        rows.append(row)
    require(rows, f"empty table {note}")
    return rows


def capacity():
    helper = ROOT / "dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean"
    source = helper.read_text()
    cap, = re.findall(r"def vaultMaxProofBytes : Nat := (\w+)", source)
    require("(eLe (getVar 37) (pushNat vaultMaxProofBytes))" in source, "review proof limit")
    return int(cap, 0)


def excess(proof, frame, limit):
    require(min(proof, frame) >= 0 and limit > 0, "invalid lengths")
    # verifyReceipt(bytes32,bytes32,bytes) selector, three arguments, dynamic length.
    wire = 132 + ((proof + 31) // 32) * 32 + frame
    return max(0, proof - capacity()), max(0, wire - limit)


def proof_budgets():
    # The import order is part of the HOL example. A plan hash is no evidence
    # that the four corresponding local verifiers actually accepted.
    rows = table("hol-diamond", "Rank")
    require([(r[0], r[1]) for r in rows] == [(0, "None"), (1, 0), (2, 0), (3, "1, 2")],
            "HOL diamond imports")
    size = sum(row[-1] for row in rows)
    require(size == 1985808 and size-rows[0][-1]+543704 == 1987384, "HOL receipt sizes")

    # Independent arithmetic for the conditional bounds in CarryExact.lean.
    p = 2**61 - 2**54 + 1
    eps = Fraction(319, p**5)
    t = 2**64
    envelope = Fraction(1016071, 10**6) * (
        320*(t+65)*(t+64)*eps + Fraction(6380*t**3, 2**384))
    require(32*456*64 < 2**20 < p, "carry range")
    require(1 < eps * 2**297 < 2, "interactive bracket")
    require(1 < envelope * 2**161 < 2, "QROM bracket")
    require(envelope * 2**32 < Fraction(1, 2**128), "batch count")
    print("HOL receipt totals and conditional CarryExact brackets agree")


def receipts():
    cap = capacity()
    sections = dict(table("portal-recursion", "Section"))
    require(sum(sections.values()) == 997096, "SemVM section total")
    require(sum(v for k, v in sections.items() if "link" in k.lower()) == 249560,
            "link total")
    sample = {k: int(v[:-2].replace(",", "")) for k, v in
              table("portal-recursion", "Qrom148 sample") if v.endswith(" B") and "and" not in v}
    full = sample["Public receipt"]
    require(full == sample["Second fold SemVM"] + sample["Outer fields including six matrix groups"],
            "receipt framing")
    require(excess(cap, 0, cap) == (0, 132), "ABI overhead")
    require(excess(cap-160, 28, cap) == (0, 0) and excess(cap-160, 29, cap) == (0, 1),
            "exact framing boundary")
    print(f"Local proof limit {cap} B. Receipt {full} B exceeds by {full-cap} B. "
          f"Without opening, still {full-sample['Of which opening']-cap} B over.")


def floor(n, zeros):
    require(0 <= zeros <= n, "invalid zero count")
    return 21000 + 10*zeros + 40*(n-zeros)


def payments():
    rows = table("p3-wrapper", "Public input")
    require(len(rows) == 3, "WHIR sample count")
    for name, n, zeros, gas in rows:
        require(gas == floor(n, zeros), f"PCS-only floor {name}")
    # The other 1329 bytes are not characterized by the PCS-only measurement.
    extra = (39+15)*24 + 33
    quarter = (NOTES / "quarter-terminal.md").read_text()
    total = int(re.search(r"used ([0-9,]+) execution gas", quarter)[1].replace(",", ""))
    print(f"Quarter at recorded gas requires at least {(total + (1<<24)-1) >> 24} "
          "calls at a 2^24 cap even with free framing")
    print(f"Sweep partial argument {68892+extra} B, floor range "
          f"{floor(68892,182)+extra*10}..{floor(68892,182)+extra*40} before ABI.")
    data = json.loads((NOTES / "p3-settlement.json").read_text())["funded"]
    recorded = table("p3-settlement", "Input proof")
    for i, key in enumerate(("everyday", "standard")):
        run = data[key]
        require(run["settled"] and not run["conditional"] and run["paidWei"] == 150, key)
        transfer, exit_leg = run["transfer"], run["withdrawal"]
        for leg in (transfer, exit_leg):
            calls = leg["wire"]
            require(leg["transactions"] == len(calls) == 5 and leg["p3Residual"] == calls[2],
                    "wire call order")
            require(leg["joined"] and leg["swapRefused"], "recorded swap control")
            for c in calls:
                require(floor(c["bytes"], c["zeros"]) == c["floor"] <= c["gas"], leg["hash"])
            for metric in ("gas", "bytes"):
                require(sum(c[metric] for c in calls) == leg[metric], metric)
            require(max(c["gas"] for c in calls) == leg["peak"], "peak")
            print(f"{run['tier']} {leg['hash']} {leg['bytes']} B "
                  f"floor {sum(c['floor'] for c in calls)}, execution included {leg['gas']} gas")
        total = transfer["gas"] + run["publication"] + exit_leg["gas"]
        require(total == run["gas"] and recorded[i] == [
            run["tier"], transfer["gas"], run["publication"], exit_leg["gas"],
            total, max(transfer["peak"], exit_leg["peak"])], "funded hybrid totals")


def compute():
    rows = table("replay-costs", "Field")
    for col, n in enumerate((2, 1), start=1):
        fields = dict((r[0], r[col]) for r in rows)
        full = fields["DRGSTPL1"]
        replay = fields["DRGRPLY1"]
        require(sum(r[col] for r in rows[:9]) == replay, "DRGRPLY1 sum")
        require(fields["Output values y"] == 8*(9984*n+64), "legacy y")
        require(fields["Input values x omitted by replay"] == 8*(5120*n+256) == full-replay,
                "legacy x")
        opening = sum(r[col] for r in rows[4:7])
        print(f"Historical DRGRPLY1 T={n} opening {opening/replay:.1%}, residual {replay-opening} B")
    for n, elements, setup, online in table("nonlinear-confidential", "Frozen rows"):
        require(elements == 2*16*128*n and setup == 64*elements and online == 96*16*(128+n),
                "factor costs")
        print(f"T={n} minimum reads for setup amortization <= a counted read "
              f"{(setup+online-1)//online}")


def quote_mldsa(count, v1, packet_limit, cu_limit, overhead):
    """Price only the two measured v1 routes for one key, through cleanup."""
    require(count > 0 and min(packet_limit, cu_limit) > 0 and overhead >= 0, "bad profile")
    first, a, b, warm, close = table("solana-mldsa", "Action")
    quotes = {}
    for name, phases in (("first-use", [(first, count)]),
                         ("prepared", [(a, 1), (b, 1), (warm, count), (close, 1)])):
        if v1 and all(row[1]+overhead <= packet_limit and row[2] <= cu_limit
                      for row, _ in phases):
            quotes[name] = {
                "CU": sum(row[2]*n for row, n in phases),
                "bytes": sum((row[1]+overhead)*n for row, n in phases),
                "packets": sum(n for _, n in phases),
            }
    return quotes


def profiles():
    first, a, b, warm, close = table("solana-mldsa", "Action")
    for col, label in ((2, "CU"), (1, "bytes")):
        setup = sum(r[col] for r in (a, b, close))
        threshold = 1 + setup // (first[col]-warm[col])
        require(threshold == (2 if col == 2 else 3), "ML-DSA crossover")
        print(f"Prepared key wins on {label} at receipt {threshold}")
    print(f"First use leaves {4096-first[1]} B and {1400000-first[2]} CU on this sample")
    require(not quote_mldsa(2, False, 4096, 1400000, 0), "legacy route")
    require(not quote_mldsa(2, True, 1232, 1400000, 0), "small packet")
    require("first-use" in quote_mldsa(1, True, 4096, 1400000, 17), "exact fit")
    require(set(quote_mldsa(2, True, 4096, 1400000, 18)) == {"prepared"}, "one byte over")
    require(not quote_mldsa(2, True, 4096, 546399, 0), "preparation cost")
    driver = ROOT / "dreggference/crates/dreggference-node/src/chain"
    require("SIGNATURE_FEE: u64 = 5_000;" in (driver / "payword/risk.rs").read_text(), "fee")
    source = (driver / "payword.rs").read_text()
    require("Some(1_400_000)" in source and "bytes.len() > 4096" in source, "driver limits")
    for name, _, packets, _, peak, fee in table("solana-payword-rpc", "Path"):
        require(packets*5000 == fee and peak <= 1400000, name)
        print(f"{name} fee limit including one cleanup ticket {fee+5000} lamports")
    source = runpy.run_path(str(ROOT / "scripts/solana-terminal-costs"))
    runs = source["RUNS"]
    rows = table("solana-terminal", "Profile and scope")
    require(len(rows) == 3*len(runs), "Solana sample count")
    for i, name in enumerate(("Everyday80", "Standard128")):
        deposit, *legs = runs[name]
        for n in (1, 2, 3):
            label, packets, size, cu, peak, fee, reserve, stage = rows[i*3+n-1]
            lengths, wire, tx, cost, peaks = zip(*legs[:n])
            require((packets, size, cu, peak) == (sum(tx)+2*(n==3), sum(wire)+760*(n==3),
                    sum(cost)+deposit*(n==3), max(peaks)), label)
            dollars = Decimal("56.30") / 10**9
            permanent = (n*(176+128+2*(8+128))+(n==3)*(1600+128+2*(112+128)))*2575
            temporary = (max(lengths)+88+509+143896+128)*2575
            require([fee, reserve, stage] == [f"${dollars*packets*5000:.5f}",
                    f"${dollars*permanent:.5f}", f"${dollars*temporary:.2f}"],
                    f"priced row {name} {n}")
    peaks = re.search(r"Peak signed packets were\s+([\d,]+) and ([\d,]+) bytes",
                      (NOTES / "solana-terminal.md").read_text())
    require(peaks is not None, "missing signed packet peaks")
    headroom = [4096-int(v.replace(",", "")) for v in peaks.groups()]
    require(headroom[0] >= 8 and 0 <= headroom[1] < 8, "review bid packing")
    print(f"Six historical Solana cost rows agree. Packet headroom {headroom} B. "
          "Repack Standard128 for an eight-byte bid.")


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--mldsa-receipts", type=int, help="Use one recurring public key")
    parser.add_argument("--v1", action="store_true", help="Assume v1 with inline CU limits")
    parser.add_argument("--packet-limit", type=int, default=4096)
    parser.add_argument("--cu-limit", type=int, default=1400000)
    mode.add_argument("--proof-bytes", type=int, help="Check a verifyReceipt call")
    parser.add_argument("--extra-bytes", type=int, default=0, help="Additional measured framing")
    parser.add_argument("--limit", type=int, default=131072, help="Total modeled wire budget")
    args = parser.parse_args()
    if args.mldsa_receipts is not None:
        quotes = quote_mldsa(args.mldsa_receipts, args.v1, args.packet_limit,
                             args.cu_limit, args.extra_bytes)
        if not quotes:
            print("No measured direct route fits. Evaluate staged jobs separately.")
            return 1
        print("Historical samples only. Key-dependent CU can vary.")
        for name, quote in quotes.items():
            print(name, quote)
        return 0
    if args.proof_bytes is not None:
        local, wire = excess(args.proof_bytes, args.extra_bytes, args.limit)
        print(f"Over local proof limit by {local} B, modeled wire limit by {wire} B")
        return int(local > 0 or wire > 0)
    proof_budgets()
    receipts()
    payments()
    compute()
    profiles()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
