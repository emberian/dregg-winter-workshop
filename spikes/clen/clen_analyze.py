"""Reads the runs of clen_train.py (notes/clen-looped-core.md, section 3).

  clen_analyze.py pick <sweep dir>              best learning rate per arm (final validation bpb, 300 steps)
  clen_analyze.py read <main dir> [--data d] [--out f]
                                                the test read: seed means, seed range, paired bootstrap; with
                                                --data, a byte-bigram model on the same windows as a floor

A comparison is called only if the bootstrap 95% interval of the paired window-wise difference excludes zero
AND the difference of seed means exceeds the larger seed range of the two arms.
"""
import argparse, glob, json, os
from statistics import mean

import numpy as np

COMPARISONS = [  # (better-if-lower arm, other arm, claim)
    ("clen", "loop_noinj", "injection helps the loop"),
    ("clen", "loop_dense", "the router beats the dense mixer"),
    ("loop_noinj", "flat2", "looping beats matched parameters"),
    ("flat8", "loop_noinj", "untied blocks beat the loop at matched compute"),
    ("flat8", "flat8_dense", "the router beats the dense mixer (unlooped)"),
    ("flat8_norm", "flat8", "norms help the poly block"),
    ("ref", "flat8_norm", "the conventional transformer beats the poly block with norms"),
    ("loop_dense", "loop_dense_noinj", "injection helps the loop (dense)"),
    ("loop_dense_noinj", "flat2_dense", "looping beats matched parameters (dense)"),
    ("flat8_dense", "loop_dense_noinj", "untied blocks beat the loop at matched compute (dense)"),
]
# (matched-parameter arm, matched-compute arm, looped arms) for the gap-recovery ratio
LADDERS = [("flat2", "flat8", ("loop_noinj", "clen", "loop4x2", "loop1x8")),
           ("flat2_dense", "flat8_dense", ("loop_dense_noinj", "loop_dense"))]


def load(d):
    runs = {}
    for f in sorted(glob.glob(os.path.join(d, "*.json"))):
        try:
            with open(f) as fh:
                r = json.load(fh)
        except json.JSONDecodeError:
            print(f"{f}: not a result (cancelled or truncated); skipped")
            continue
        r["_file"] = f
        runs.setdefault(r["arm"], []).append(r)
    return runs


def pick(d):
    best = {}
    for arm, rs in load(d).items():
        scored = [(r["final_val_bpb"], r["args"]["lr"]) for r in rs if r.get("final_val_bpb") is not None
                  and not r.get("diverged_at") and not r.get("nonfinite_steps")]
        grid = sorted(r["args"]["lr"] for r in rs)
        if not scored:
            print(f"{arm:12s} every learning rate diverged: {grid}")
            continue
        bpb, lr = min(scored)
        edge = lr in (grid[0], grid[-1])
        best[arm] = lr
        print(f"{arm:12s} lr {lr:g}  val {bpb:.4f}  " + "  ".join(
            f"{r['args']['lr']:g}:{r['final_val_bpb'] if r.get('final_val_bpb') is None else round(r['final_val_bpb'], 4)}"
            for r in sorted(rs, key=lambda r: r["args"]["lr"])) + ("   AT GRID EDGE" if edge else ""))
    return best


def bigram(data_dir, T):
    """bpb of an add-one byte bigram fitted on the training bytes, on the scored half of each test window."""
    tr = np.fromfile(os.path.join(data_dir, "wt103_train.bin"), dtype=np.uint8).astype(np.int64)
    te = np.fromfile(os.path.join(data_dir, "wt103_test.bin"), dtype=np.uint8).astype(np.int64)
    c = np.bincount(tr[:-1] * 256 + tr[1:], minlength=65536).reshape(256, 256) + 1.0
    lp = np.log2(c / c.sum(1, keepdims=True))
    n = (len(te) - 1) // T
    x = np.stack([te[j * T:(j + 1) * T] for j in range(n)])[:, T // 2:]
    y = np.stack([te[j * T + 1:(j + 1) * T + 1] for j in range(n)])[:, T // 2:]
    return float(-lp[x, y].mean())


def read(d, out, data=None, boot=2000):
    runs = load(d)
    res = {"arms": {}, "comparisons": []}
    win = {}
    for arm, rs in sorted(runs.items()):
        seeds = [r["args"]["seed"] for r in rs]
        if len(seeds) != len(set(seeds)):
            raise SystemExit(f"{arm}: the same seed appears twice: {[r['_file'] for r in rs]}")
        bad = [r["args"]["seed"] for r in rs if r.get("nonfinite_steps") or r.get("diverged_at")]
        if bad:
            print(f"{arm}: seeds {bad} had non-finite steps; they are excluded")
        missing = [r["args"]["seed"] for r in rs if r.get("test_bpb") is None and r["args"]["seed"] not in bad]
        if missing:
            print(f"{arm}: seeds {missing} have no test read; they are excluded")
        rs = [r for r in rs if r.get("test_bpb") is not None and r["args"]["seed"] not in bad]
        if not rs:
            continue
        for key in ("T", "lr", "d", "h", "B"):
            vals = {r["args"][key] for r in rs}
            if len(vals) != 1:
                raise SystemExit(f"{arm}: runs with different {key} in one directory: {vals}")
        steps = {r["args"]["steps"] for r in rs}
        if len(steps) != 1:
            raise SystemExit(f"{arm}: runs of different lengths in one directory: {steps}")
        t = [r["test_bpb"] for r in rs]
        win[arm] = [mean(ws) for ws in zip(*(r["test_window_bpb"] for r in rs))]
        res["arms"][arm] = {"seeds": len(rs), "test_bpb_mean": mean(t), "seed_range": max(t) - min(t),
                            "test_bpb": t, "params": rs[0]["params"], "fhe_product_depth": rs[0]["fhe_product_depth"],
                            "lr": rs[0]["args"]["lr"], "steps": steps.pop(),
                            "residual_rms_per_application": [r.get("residual_rms_per_application") for r in rs]}
        a = res["arms"][arm]
        print(f"{arm:12s} seeds {a['seeds']}  test bpb {a['test_bpb_mean']:.4f}  range {a['seed_range']:.4f}  "
              f"params {a['params']:>9,}  depth {a['fhe_product_depth']}")
    for key in ("steps", "T"):
        vals = {r["args"][key] for rs in runs.values() for r in rs}
        if len(vals) > 1:
            raise SystemExit(f"runs with different {key} in one directory: {vals}")
    rng = np.random.default_rng(0)
    for x, y, claim in COMPARISONS:
        if x not in win or y not in win:
            continue
        dw = np.array(win[y]) - np.array(win[x])  # positive: x better
        bs = dw[rng.integers(0, len(dw), size=(boot, len(dw)))].mean(1)
        lo, hi = float(np.quantile(bs, 0.025)), float(np.quantile(bs, 0.975))
        diff = float(dw.mean())  # equals the difference of seed means: every window scores T/2 bytes
        rng_max = max(res["arms"][x]["seed_range"], res["arms"][y]["seed_range"])
        called = (lo > 0 or hi < 0) and abs(diff) > rng_max
        verdict = ("yes" if diff > 0 else "no, the reverse") if called else "no difference called"
        res["comparisons"].append({"claim": claim, "x": x, "y": y, "diff_bpb": diff, "boot95": [lo, hi],
                                   "max_seed_range": rng_max, "verdict": verdict})
        print(f"{claim:62s} {y} - {x} = {diff:+.4f} bpb, 95% [{lo:+.4f}, {hi:+.4f}], seed range {rng_max:.4f}: {verdict}")
    A = res["arms"]
    for lo, hi, loops in LADDERS:
        if lo not in A or hi not in A:
            continue
        gap = A[lo]["test_bpb_mean"] - A[hi]["test_bpb_mean"]
        for arm in loops:
            if arm in A:
                r = (A[lo]["test_bpb_mean"] - A[arm]["test_bpb_mean"]) / gap
                res.setdefault("gap_recovered", {})[arm] = {"ratio": r, "from": lo, "to": hi, "gap_bpb": gap}
                print(f"{arm:16s} recovers {100 * r:6.1f}% of the {lo} -> {hi} gap ({gap:+.4f} bpb)")
    if data:
        T = next(r["args"]["T"] for rs in runs.values() for r in rs)  # one T: checked above
        res["byte_bigram_test_bpb"] = bigram(data, T)
        print(f"byte bigram floor on the same windows: {res['byte_bigram_test_bpb']:.4f} bpb")
    if out:
        with open(out, "w") as f:
            json.dump(res, f, indent=1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["pick", "read"])
    ap.add_argument("dir")
    ap.add_argument("--out")
    ap.add_argument("--data", help="directory with wt103_{train,test}.bin, for the bigram floor")
    a = ap.parse_args()
    if a.cmd == "pick":
        best = pick(a.dir)
        if a.out:
            with open(a.out, "w") as f:
                json.dump(best, f, indent=1)
    else:
        read(a.dir, a.out, a.data)


if __name__ == "__main__":
    main()
