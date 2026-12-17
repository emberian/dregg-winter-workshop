#!/usr/bin/env python3
"""Recompute Syndropil tables from the bundled public measurements.

Run with Python 3.9+ from any directory. Add --directional to regenerate the
synthetic Walsh / GroupSort experiment. No network, model or build required.
These checks aggregate reported ranks, timings and outcomes. They cannot
recover the original error matrices, replay the trunk or verify a proof.
"""
import argparse
import csv
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[3]
NOTES = ROOT / "docs/notes"


def load(name):
    return json.loads((NOTES / name).read_text(encoding="utf-8"), parse_float=Fraction)


def projections(replay):
    with (NOTES / "trajectory-precision.csv").open(encoding="utf-8", newline="") as src:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(src)]
    summary = load("trajectory-precision.json")
    draws = len(replay["answer"])
    assert draws == 64 and len(rows) == 256 and summary["field"] == 2**31 - 1
    assert [r["index"] for r in rows] == list(range(len(rows)))
    # One integer scale per 128 trits in each output column.
    assert all(r["inputs"] % 128 == 0 for r in rows)
    columns = sum(r["outputs"] for r in rows)
    counts = dict(records=len(rows), column_count=columns, integer_dots=draws * columns,
                  changed_integer_dots=sum(r["nonzero"] for r in rows),
                  scale_groups=sum(r["outputs"] * (r["inputs"] // 128) for r in rows),
                  changed_scale_groups=sum(r["changed_groups"] for r in rows),
                  max_abs_error=max(r["max_abs"] for r in rows),
                  l1_error=sum(r["l1"] for r in rows))
    for k, value in counts.items():
        assert value == summary[k], (k, value, summary[k])
    for k in ("scale_groups", "integer_dots"):
        changed = counts["changed_" + k]
        print(f"Changed {k.replace('_', ' ')}  {changed:,} / {counts[k]:,}  "
              f"({100 * changed / counts[k]:.3f}%)")
    print(f"Integer errors  max {counts['max_abs_error']:,}  L1 {counts['l1_error']:,}")

    # Last prompt ID and all but the final answer ID are prediction inputs.
    distinct = len(set(replay["prompt"][-1:] + replay["answer"][:-1]))
    assert distinct == summary["controls"]["distinct_first_projection_inputs"] == 48
    assert rows[0]["rank_call_t64"] == distinct
    for c in ("1", "4", "16", "all"):
        for t in ("1", "4", "16", "64"):
            hist = Counter(str(r[f"rank_c{c}_t{t}"]) for r in rows)
            assert hist == summary["histograms_by_columns_draws_rank"][c][t]
            if c == "all" and t == "64":
                assert hist == {"48": 1, "64": 255}
            else:
                rank = int(t) if c == "all" else min(int(t), int(c))
                assert hist == {str(rank): len(rows)}
            if t == "64":
                print(f"64 draws, columns = {c:>3}  rank -> matrices  {dict(hist)}")
    return rows


def seam(replay, vocab):
    s = load("trajectory-seam.json")
    layers = s["per_layer"]
    n = len(layers["crossed_bad"])
    assert n == 64 and all(len(v) == n for v in layers.values())
    a, b = s["suffix_A"], s["suffix_B"]
    assert s["prompt_A"] == replay["prompt"]
    assert s["common_prefix"] + a == replay["answer"][:s["prefix_draws"] + len(a)]
    assert s["suffix_one"] == a and a[:-1] == b[:-1] and a[-1] != b[-1]
    assert s["full_changed_logits"] == len(a) * vocab
    assert s["one_changed_logits"] == 1_489_911
    for key in ("honest_a_bad", "honest_b_bad", "crossed_bad", "one_bad", "propagated"):
        assert set(layers[key]) <= {0, len(a)}
    bad = [i for i, x in enumerate(layers["one_bad"]) if x]
    affected = [i for i, x in enumerate(layers["propagated"]) if x]
    assert bad == [37] and affected == list(range(bad[0], n))
    assert not any(layers["honest_a_bad"] + layers["honest_b_bad"])
    assert all(layers["crossed_bad"])
    catch = 1 - Fraction(comb(n - len(bad), 8), comb(n, 8))
    times = layers["crossed_seconds"]
    assert catch == Fraction(1, 8)
    print(f"Single splice  invalid {bad}, {len(affected)} changed boundaries, "
          f"{s['one_changed_logits']:,} changed logits, {len(a)} unchanged IDs")
    print(f"Eight distinct checks catch it with probability {catch}")
    print(f"Full splice  {n} invalid layers, {s['full_changed_logits']:,} changed logits, "
          f"median {float(median(times)*1000):.3f} ms, "
          f"total {float(sum(times)):.6f} s")
    return n


def fifo(blocks, first, period, work, slots):
    """Independent producer and serial worker, zero extra delay and check time."""
    produced = 0
    accepted = []
    for i in range(blocks):
        if i >= slots:
            produced = max(produced, accepted[i - slots])
        produced += period if i else first
        accepted.append(max(produced, accepted[-1] if i else 0) + work)
    return produced, accepted[0], accepted[-1]


def schedule(replay, trial, rows, layers, vocab):
    draws = trial["draws"]
    runs = {r["width"]: r for r in trial["runs_in_order"] if r["packed"] and r["compared"]}
    assert {1, 8, 64} <= runs.keys()
    assert trial["rows"] == len(replay["prompt"]) - 1 + draws
    hidden, remainder = divmod(runs[1]["hidden"], trial["rows"] * layers)
    assert remainder == 0 and hidden == 5120
    boundary = (layers + 1) * hidden * 4  # binary32
    dots = sum(2 * r["inputs"] + 4 * r["outputs"] for r in rows)  # i16, i32
    assert dots == 19 * 2**20
    gpu = load("epoch27-vulkan-replay.json")
    native, = (r for r in gpu["measurements"] if r["draws"] == draws)
    times = {k: median(r[k] for r in native["trials"]) for k in native["medians"]}
    assert times == native["medians"]
    assert native["total_logits"] == draws * vocab and len(native["logit_rows"]) == draws
    assert sum(r["bit_changes"] for r in native["logit_rows"]) == native["changed_bits_logit_count"]
    assert all(r["serial"] == r["batch"] for r in native["logit_rows"])
    first = times["first_ms"]
    decode = (times["serial_ms"] - first) / (draws - 1)

    def native_bytes(n):
        prefill = (len(gpu["prompt"]) - 1) * layers * hidden * 4
        return prefill + n * (boundary + vocab * 4)

    for r in load("epoch27-vulkan-receipt.json")["measurements"]:
        assert native_bytes(r["draws"]) == r["layer_bytes"] + r["logit_bytes"]

    print(f"Native GPU  serial {float(times['serial_ms']):.3f} ms, "
          f"batched {float(times['replay_ms']):.3f} ms, first {float(first):.3f} ms, "
          f"mean decode {float(decode):.3f} ms")
    print(f"Native GPU  {native['changed_bits_logit_count']:,} / {native['total_logits']:,} "
          f"changed logit words, {draws} matching greedy IDs")
    print("Two slots, modeled times in seconds. CPU replay supplies a separate service scenario.")
    print(" T  budget_ms  seal_1  first_ok  last_ok   calls  cpu_s   gen_end  cpu_end  no_stall_slots"
          "    MiB(native, boundary, dots)")
    for width, run in sorted(runs.items()):
        blocks, rem = divmod(draws, width)
        assert not rem and run["calls"] == blocks * len(rows)
        period = width * decode
        seal = first + (width - 1) * decode
        produced, early, end = fifo(blocks, seal, period, period, 2)
        assert produced == times["serial_ms"] and end == produced + period
        work = run["elapsed_s"] * 1000 / blocks
        gen, _, done = fifo(blocks, seal, period, work, 2)
        slots = next(k for k in range(1, blocks + 1)
                     if fifo(blocks, seal, period, work, k)[0] == produced)
        assert fifo(blocks, seal, period, work, slots)[2] == done
        n = min(draws, 2 * width)
        positions = n + len(replay["prompt"]) - 1
        sizes = (native_bytes(n), positions * boundary, positions * dots)
        if width == 8:
            assert slots == 6 and sizes[-1] == 418 * 2**20
        print(f"{width:2}  {float(period):9.3f}  {float(seal/1000):6.3f}"
              f"  {float(early/1000):8.3f}  {float(end/1000):7.3f}"
              f"  {run['calls']:6}  {float(run['elapsed_s']):6.3f}  {float(gen/1000):7.3f}"
              f"  {float(done/1000):7.3f}  {slots:14}", *(f"{x/2**20:9.3f}" for x in sizes))


def receipts(draws):
    fixtures = load("syndropil/adapter-proof.json")
    assert set(fixtures) == {"v1", "v2"}
    print("Reranker column medians over three jobs, work times exclude graph construction")
    print("seed   T  rows/proof  total_bytes   issue_s  verify_s  recorded_rejections")
    for name, job in fixtures.items():
        assert len(job["output_ids"]) == draws
        assert len(set(job["rejected"])) == len(job["rejected"]) == 10
        assert set(job["runs"]) == set(job["median"]) == {"1", "8", "64"}
        for width, runs in sorted(job["runs"].items(), key=lambda item: int(item[0])):
            assert len(runs) == 3
            for run in runs:
                for key in ("rows_per_group", "bytes"):
                    assert run["issue"][key] == run["verify"][key]
            values = {stage: {k: median(r[stage][k] for r in runs) for k in runs[0][stage]}
                      for stage in ("issue", "verify")}
            assert values == job["median"][width], (name, width, values)
            issue, verify = values["issue"], values["verify"]
            print(f"{name:>4}  {width:>2}  {issue['rows_per_group']:10,}  {issue['bytes']:11,}"
                  f"  {float(issue['work_s']):8.6f}  {float(verify['work_s']):8.6f}"
                  f"  {len(job['rejected']):19}")


def directional(regenerate):
    data = load("syndropil/directional.json")
    if regenerate:
        script = ROOT / "scripts/epoch27/syndropil/directional.py"
        fresh = subprocess.check_output([sys.executable, "-B", str(script)])
        assert json.loads(fresh) == data, "regenerated directional results differ"
        print("Regenerated all directional results and matched every field.")
    n = data["examples"]
    print(f"Directional certificates, {n} examples  (stored counts)")
    print("bits  agree  energy  rounding  combined  directional  added  visits")
    for r in data["results"]:
        energy, rounding, either = r["energy"], r["rounding"], r["either"]
        certified, visits = r["directional"], r["backward_layers"]
        assert max(energy, rounding) <= either <= min(energy + rounding, certified)
        assert certified <= r["agree"] <= n
        assert n - either <= r["backward_contrasts"] <= visits <= data["depth"] * r["backward_contrasts"]
        print(f"{r['bits']:4}  {r['agree']:5}  {energy:6}  {rounding:8}  {either:8}  "
              f"{certified:11}  {certified-either:5}  {visits:6,}")
    high, = (r for r in data["results"] if r["bits"] == 8)
    assert (high["either"], high["directional"], high["backward_layers"]) == (124, 128, 51)


def exact_examples():
    # The two matrices have ranks one and two by inspection. Enumerate
    # both uniform vectors, including zero, to compare Ev and u^T Ev.
    p = 5
    vectors = list(product(range(p), repeat=2))
    for rank, matrix in enumerate((((1, 0), (2, 0)), ((1, 0), (0, 1))), start=1):
        residuals = [tuple((a*x + b*y) % p for a, b in matrix) for x, y in vectors]
        full = Fraction(residuals.count((0, 0)), len(vectors))
        misses = sum((a*x + b*y) % p == 0 for a, b in vectors for x, y in residuals)
        scalar = Fraction(misses, len(vectors)**2)
        assert full == Fraction(1, p**rank)
        assert scalar == full + (1 - full) / p
        print(f"F_{p}, rank {rank}  vector miss {full}, scalar miss {scalar}")

    # Relax a sorting gate by an outward displacement. Check the exact
    # defect identity and the resulting squared-distance bound locally.
    cases = 0
    for a, b, slack in product(range(-4, 5), range(-4, 5), range(5)):
        high = max(a, b) + slack
        low = a + b - high
        energy = high**2 + low**2 - a**2 - b**2
        assert energy == 2 * (high - a) * (high - b)
        assert (energy == 0) == (slack == 0)
        assert (high - max(a, b))**2 + (low - min(a, b))**2 <= energy
        cases += 1
    print(f"Sorting energy  {cases} exact integer cases")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directional", action="store_true", help="also rerun the synthetic experiment")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so assertions are active")
    replay = load("trajectory-replay.json")
    rows = projections(replay)
    draws = len(replay["answer"])
    trial, = (r for r in replay["differential_trials"] if r["draws"] == draws)
    vocab, rem = divmod(trial["runs_in_order"][0]["logits"], draws)
    assert not rem and vocab == 248_320
    layers = seam(replay, vocab)
    schedule(replay, trial, rows, layers, vocab)
    receipts(draws)
    directional(args.directional)
    live=load("syndropil/frequency-live.json")
    assert live['repeat_agrees_on_pins_counts_and_locations']
    loc=next(v for v in live['measurements'].values() if isinstance(v,dict) and v['changed_rows']==6)
    assert loc['changed_words']==30720 and loc['projected_rows']==6
    assert not loc['s4']['decoded'] and loc['s6']['matches_point'] and loc['s6']['matches_exact']
    assert sorted(map(tuple,loc['s6']['locations']))==[(i,37) for i in range(10,16)]
    assert loc['kernel_rejected']
    print('12 moments: live supports 10..15 at layer 37, alternative rejected')
    exact_examples()
    print("Passed aggregate and synthetic checks. No model replay or proof verification.")


if __name__ == "__main__":
    main()
