"""The TinyStories comparison of the Koopman, tree and attention cells, as Grok's design review asked for.

Seven cells at matched non-embedding parameters (791,680 within 2%, by MLP width or tree rank), d = 128,
4 layers (6 tree levels), T = 128:

  attn_swiglu_rms       softmax attention, SwiGLU, RMSNorm: the quality ceiling
  attn_bilin_rms        the same with the bilinear MLP (separates the MLP from the mixer)
  koopG_bilin_rms       LTI mixer with gate, bilinear MLP, RMSNorm
  koopG_bilin_static    the same with static (public, calibrated) scales: the FHE-legal form
  koop_literal_static   the outside note's cell: no gate, a bilinear MLP every second layer, static scales
  nomix_bilin_rms       the mixer removed (how much the mixer does at all)
  ttn6_lti_static       6-level residual bilinear tree, one gated LTI mixer, bilinear readout, static scales

Protocol: learning rate chosen per cell on the dev half of the validation split from short runs
(--sweep-steps) over --lrs, seed 0; then --seeds seeds at the chosen rate for --steps, reported on the test half.
A cell differs from the ceiling when its paired (same seed) test-loss gap exceeds the seed scatter.

usage: lm_cells.py --data DIR --out DIR [--parallel 3 --threads 4 --sweep-steps 2000 --steps 4000 --seeds 3]
"""
import argparse, concurrent.futures as cf, json, math, os, statistics, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
COMMON = ["--task", "lm", "--d", "128", "--layers", "4", "--T", "128", "--B", "16", "--eval-every", "500",
          "--eval-batches", "40"]
CELLS = {
    "attn_swiglu_rms": ["--arch", "attn", "--mlp", "swiglu", "--ffn", "344"],
    "attn_bilin_rms": ["--arch", "attn", "--mlp", "bilin", "--ffn", "344"],
    "koopG_bilin_rms": ["--arch", "koop", "--mlp", "bilin", "--ffn", "376"],
    "koopG_bilin_static": ["--arch", "koop", "--mlp", "bilin", "--ffn", "376", "--norm", "static"],
    "koop_literal_static": ["--arch", "koop", "--mlp", "bilin", "--ffn", "837", "--norm", "static", "--gate", "0",
                            "--mlp-every", "2"],
    "nomix_bilin_rms": ["--arch", "nomix", "--mlp", "bilin", "--ffn", "515"],
    "ttn6_lti_static": ["--arch", "ttn", "--layers", "6", "--rank", "263", "--ffn", "344", "--norm", "static"],
}
CEILING = "attn_swiglu_rms"
REF_PARAMS = 791_680


def run(a, name, args):
    out = os.path.join(a.out, name + ".json")
    if os.path.exists(out):
        return json.load(open(out))
    cmd = [sys.executable, os.path.join(HERE, "train.py"), *COMMON, *args, "--data", a.data,
           "--threads", str(a.threads), "--out", out]
    with open(os.path.join(a.out, name + ".log"), "w") as log:
        rc = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT).returncode
    if rc != 0 or not os.path.exists(out):
        return {"failed": rc}
    return json.load(open(out))


def ok(r):
    return r.get("completed") and r.get("final_dev_loss") is not None and math.isfinite(r["final_dev_loss"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--parallel", type=int, default=3)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--sweep-steps", type=int, default=2000)
    ap.add_argument("--steps", type=int, default=4000)
    ap.add_argument("--lrs", default="1e-3,3e-3,6e-3")
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--cells", default=",".join(CELLS))
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    cells = a.cells.split(",")
    lrs = a.lrs.split(",")
    pool = cf.ThreadPoolExecutor(a.parallel)
    sweep = {(c, lr): pool.submit(run, a, f"sweep_{c}_lr{lr}", CELLS[c] + ["--lr", lr, "--seed", "0",
                                                                           "--steps", str(a.sweep_steps)])
             for c in cells for lr in lrs}
    chosen, table = {}, {}
    for c in cells:
        rows = {lr: sweep[(c, lr)].result() for lr in lrs}
        table[c] = {lr: (r.get("final_dev_loss") if ok(r) else None) for lr, r in rows.items()}
        good = [lr for lr in lrs if ok(rows[lr])]
        if not good:
            print(f"{c}: no learning rate completed", flush=True)
            continue
        chosen[c] = min(good, key=lambda lr: rows[lr]["final_dev_loss"])
        p = rows[chosen[c]]["params_non_embedding"]
        if abs(p - REF_PARAMS) > 0.02 * REF_PARAMS:
            raise SystemExit(f"{c}: {p} non-embedding parameters, more than 2% from {REF_PARAMS}")
        print(f"{c}: dev loss by lr {table[c]} -> {chosen[c]}", flush=True)
    full = {(c, s): pool.submit(run, a, f"full_{c}_s{s}", CELLS[c] + ["--lr", chosen[c], "--seed", str(s),
                                                                     "--steps", str(a.steps)])
            for c in chosen for s in range(a.seeds)}
    summary = {"protocol": {k: getattr(a, k) for k in ("sweep_steps", "steps", "lrs", "seeds")},
               "common": COMMON, "cells": {}}
    for c in chosen:
        rs = [full[(c, s)].result() for s in range(a.seeds)]
        test = [r["test"]["loss"] if ok(r) and r.get("test") else None for r in rs]
        good = [v for v in test if v is not None]
        summary["cells"][c] = {
            "args": CELLS[c], "lr_sweep_dev_loss": table[c], "lr": chosen[c],
            "params_non_embedding": rs[0].get("params_non_embedding"), "fhe_counts": rs[0].get("fhe_counts"),
            "step0": [r.get("step0") for r in rs], "nonfinite_steps": [r.get("nonfinite_steps") for r in rs],
            "test_loss": test, "test_loss_mean": statistics.mean(good) if good else None,
            "test_loss_sd": statistics.stdev(good) if len(good) > 1 else None,
            "test_lti_quantised": [r.get("test_lti_quantised") for r in rs]}
    if CEILING in summary["cells"]:
        base = summary["cells"][CEILING]["test_loss"]
        for c, v in summary["cells"].items():
            gaps = [x - b for x, b in zip(v["test_loss"], base) if x is not None and b is not None]
            v["paired_gap_vs_ceiling"] = gaps
            v["paired_gap_mean"] = statistics.mean(gaps) if gaps else None
            v["paired_gap_sd"] = statistics.stdev(gaps) if len(gaps) > 1 else None
    json.dump(summary, open(os.path.join(a.out, "summary.json"), "w"), indent=1)
    for c, v in summary["cells"].items():
        print(f"{c:22s} lr {v['lr']:>6s} test {v['test_loss_mean']} sd {v['test_loss_sd']} "
              f"gap {v.get('paired_gap_mean')} sd {v.get('paired_gap_sd')}", flush=True)


if __name__ == "__main__":
    main()
