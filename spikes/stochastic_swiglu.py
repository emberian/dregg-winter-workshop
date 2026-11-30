#!/usr/bin/env python3
"""Cleartext falsifier (no cryptography) for the unbiased stochastic SwiGLU gate.

The proposal: `SiLU(g) = g * E_xi[1[g + xi > 0]]` with `xi ~ Logistic(0, 1)` (`P(xi < g) = sigma(g)`), so a
custodian pair that shares `xi` from a seed can replace the SiLU table by 1-bit sign tests of `g + xi`, and the
`down_proj` sum is supposed to average the estimator's noise away.

Estimators of `sigma(g)`, every one unbiased:

* `oneK1`: `1[g + xi > 0]`, one sign test;
* `antiK` (K even): the mean of `K / 2` antithetic pairs `1[g + xi > 0], 1[g - xi > 0]` with independent `xi`,
  K sign tests (`anti2` is the proposal);
* `stratK`: `xi_k = F^-1((k + U) / K)` for `k < K` with one uniform `U` per element; the mean of the `K`
  indicators is the unbiased stochastic rounding of `sigma(g)` to the grid `1/K` (`K - 1` informative thresholds).

Measurements, per MLP site, on WikiText-2 windows (`--mode noise`):

* `rel_out`: `||y~ - y|| / ||y||` for `y = down(silu(g) * u)` and `y~ = down(g * sigma^(g) * u)`;
* `rel_resid`: `||y~ - y|| / ||h||` with `h` the residual stream entering the layer;
* `bias_rel`: `||mean_R(y~) - y|| / ||y||` over `R` draws, against `rel_out / sqrt(R)` (no bias: equal);
* `width`: the relative noise of the partial sum over `N'` random channels of `down_proj`, for `N'` from 64 to the
  full width. If the noise averaged out against a coherent signal it would fall as `1 / sqrt(N')`.

Quality (`--mode quality`): perplexity, teacher-forced top-1 agreement with the exact f32 gate, greedy-prefix
agreement on fixed prompts, each stochastic config over `--seeds` seeds.

Run on a box, not the Mac: `python3 spikes/stochastic_swiglu.py --model Qwen/Qwen3.5-0.8B-Base --json out.json`.
"""
import argparse
import json
import math
import os
import sys
import time

import torch
import torch.nn as nn
import torch.nn.functional as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quarot_static_int8 import PROMPTS, decoder_layers, evaluate, prefix_match  # noqa: E402


def parse_est(name):
    for p in ("one", "anti", "strat", "sidx", "ridx"):
        if name.startswith(p):
            k = int(name[len(p):].lstrip("K"))
            assert k >= 1 and (p != "anti" or k % 2 == 0), name
            return p, k
    raise SystemExit(f"unknown estimator {name}")


def logistic_icdf(u):
    return torch.log(u) - torch.log1p(-u)


def sigma_hat(g, kind, k, gen):
    """An unbiased estimate of `sigmoid(g)`, elementwise, from `k` indicators `1[g + xi > 0]`."""
    gf = g.float()
    if kind == "one":
        u = torch.rand(gf.shape, generator=gen, device=gf.device).clamp_(1e-12, 1 - 1e-12)
        return (gf + logistic_icdf(u) > 0).float()
    if kind == "anti":
        acc = torch.zeros_like(gf)
        for _ in range(k // 2):
            xi = logistic_icdf(torch.rand(gf.shape, generator=gen, device=gf.device).clamp_(1e-12, 1 - 1e-12))
            acc += (gf + xi > 0).float() + (gf - xi > 0).float()
        return acc / k
    u = torch.rand(gf.shape, generator=gen, device=gf.device)
    acc = torch.zeros_like(gf)
    for j in range(k):
        q = ((j + u) / k).clamp_(1e-12, 1 - 1e-12)
        acc += (gf + logistic_icdf(q) > 0).float()
    return acc / k


SIDX_LO, SIDX_HI = -16.0, 16.0


def silu_hat(g, kind, k, gen):
    """An estimate of `silu(g)`. `sidxB`: the degree-0 table of `silu` at the `B + 1` grid points of
    `[-16, 16]`, read at the stochastically rounded index `floor(t) + 1[U < frac(t)]`, `t = (g + 16) B / 32`: the
    index the spline gate's masked opening yields when the table is read without its offset payload (the carry of
    the mask's low part). Unbiased for the piecewise-linear interpolant of `silu` on the grid. `ridxB`: the same table
    at the round-to-nearest index (deterministic; the comparison point)."""
    gf = g.float()
    if kind in ("sidx", "ridx"):
        h = (SIDX_HI - SIDX_LO) / k
        t = (gf.clamp(SIDX_LO, SIDX_HI) - SIDX_LO) / h
        b = torch.floor(t)
        if kind == "sidx":
            b = b + (torch.rand(gf.shape, generator=gen, device=gf.device) < (t - b)).float()
        else:
            b = torch.round(t)
        return F.silu(b * h + SIDX_LO)
    return gf * sigma_hat(g, kind, k, gen)


def self_check():
    """Every estimator's mean matches `sigmoid` within 5 standard errors on a grid, and `strat` stays within `1/K`."""
    gen = torch.Generator().manual_seed(3)
    g = torch.linspace(-8, 8, 33).repeat(20000, 1)
    exact = torch.sigmoid(g[0])
    for name in ("oneK1", "anti2", "anti4", "strat2", "strat8"):
        kind, k = parse_est(name)
        s = sigma_hat(g, kind, k, gen)
        m, sd = s.mean(0), s.std(0) / math.sqrt(g.shape[0])
        assert bool(((m - exact).abs() <= 5 * sd + 1e-4).all()), (name, (m - exact).abs().max())
        if kind == "strat":
            assert bool(((s - exact).abs() <= 1.0 / k + 1e-6).all()), name
    # sidx: mean is the grid's linear interpolant; the values are the two neighbouring grid points.
    gg = torch.linspace(-15.9, 15.9, 41).repeat(20000, 1)
    s = silu_hat(gg, "sidx", 256, gen)
    h = 32.0 / 256
    lo = torch.floor((gg[0] + 16) / h) * h - 16
    lin = F.silu(lo) + (F.silu(lo + h) - F.silu(lo)) * (gg[0] - lo) / h
    m, sd = s.mean(0), s.std(0) / math.sqrt(gg.shape[0])
    assert bool(((m - lin).abs() <= 5 * sd + 1e-5).all()), (m - lin).abs().max()
    assert bool(((s - F.silu(lo)).abs().lt(1e-6) | (s - F.silu(lo + h)).abs().lt(1e-6)).all())
    # Antithetic variance: (1/2)(1 - s)(2 s - 1) for g > 0 (one pair).
    s = sigma_hat(g, "anti", 2, gen)
    sg = torch.sigmoid(g[0].abs())
    pred = 0.5 * (1 - sg) * (2 * sg - 1)
    assert bool(((s.var(0) - pred).abs() < 0.01).all())


class StochMlp(nn.Module):
    """SwiGLU with `silu(g)` replaced by `g * sigma^(g)`; `rec`, if set, collects the noise statistics."""

    def __init__(self, mlp, kind, k, gen, rec=None, layer=None, draws=1, widths=()):
        super().__init__()
        self.mlp, self.kind, self.k, self.gen = mlp, kind, k, gen
        self.rec, self.layer, self.draws, self.widths = rec, layer, draws, widths

    def forward(self, x):
        m = self.mlp
        g, u = m.gate_proj(x).float(), m.up_proj(x).float()
        hs = silu_hat(g, self.kind, self.k, self.gen) * u
        y = m.down_proj(hs.to(x.dtype))
        if self.rec is not None:
            self.record(x, g, u, hs, y)
        return y

    def record(self, x, g, u, hs, y):
        m = self.mlp
        w = m.down_proj.weight.float()
        he = F.silu(g) * u
        ye = he @ w.t()
        noise = y.float() - ye
        r = self.rec.setdefault(self.layer, {"n2": 0.0, "y2": 0.0, "h2": 0.0, "mean_err2": 0.0,
                                             "per_el_noise2": 0.0, "per_el_sig2": 0.0,
                                             "width": {}})
        r["n2"] += float(noise.pow(2).sum())
        r["y2"] += float(ye.pow(2).sum())
        r["h2"] += float(self.rec["_resid"].float().pow(2).sum())
        r["per_el_noise2"] += float((hs - he).pow(2).sum())
        r["per_el_sig2"] += float(he.pow(2).sum())
        acc = torch.zeros_like(ye)
        for _ in range(self.draws):
            acc += (silu_hat(g, self.kind, self.k, self.gen) * u) @ w.t()
        r["mean_err2"] += float((acc / self.draws - ye).pow(2).sum())
        n = g.shape[-1]
        dn = (hs - he).reshape(-1, n)
        hef = he.reshape(-1, n)
        for nw in self.widths:
            if nw > n:
                continue
            idx = torch.randperm(n, generator=self.gen)[:nw]
            ws = w[:, idx]
            e = dn[:, idx] @ ws.t()
            s = hef[:, idx] @ ws.t()
            d = r["width"].setdefault(str(nw), [0.0, 0.0])
            d[0] += float(e.pow(2).sum())
            d[1] += float(s.pow(2).sum())


def mlps(model):
    return [layer.mlp for layer in decoder_layers(model)]


def install(model, kind, k, gen, rec=None, draws=1, widths=()):
    layers = decoder_layers(model)
    olds = []
    for i, layer in enumerate(layers):
        olds.append(layer.mlp)
        layer.mlp = StochMlp(layer.mlp, kind, k, gen, rec, i, draws, widths)
        if rec is not None:
            def pre(mod, args, kwargs):
                rec["_resid"] = (args[0] if args else kwargs["hidden_states"]).detach()
            olds[-1]._dark_hook = layer.register_forward_pre_hook(pre, with_kwargs=True)
    return olds


def uninstall(model, olds):
    for layer, old in zip(decoder_layers(model), olds):
        layer.mlp = old
        h = getattr(old, "_dark_hook", None)
        if h is not None:
            h.remove()
            del old._dark_hook


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--estimators", default="oneK1,anti2,anti4,anti8,strat2,strat4,strat8,strat16,sidx256,ridx256,sidx1024,sidx4096")
    ap.add_argument("--quality", default="anti2,anti8,strat4,strat16,sidx256,ridx256,sidx1024")
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--noise-windows", type=int, default=2)
    ap.add_argument("--draws", type=int, default=16)
    ap.add_argument("--eval-windows", type=int, default=32)
    ap.add_argument("--window", type=int, default=512)
    ap.add_argument("--gen-tokens", type=int, default=32)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--json", required=True)
    a = ap.parse_args()
    self_check()
    print("self-check ok", flush=True)
    torch.set_num_threads(a.threads)
    from datasets import load_dataset
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tok = AutoTokenizer.from_pretrained(a.model)
    model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.float32)
    model.eval()
    ds = load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1", split="test")
    ids = tok("\n\n".join(t for t in ds["text"] if t.strip()), return_tensors="pt").input_ids[0]
    evalw = ids[: a.eval_windows * a.window].reshape(a.eval_windows, a.window)
    prompts = [tok(p, return_tensors="pt").input_ids[0] for p in PROMPTS]
    width = mlps(model)[0].down_proj.in_features
    widths = sorted({w for w in (64, 256, 1024, 4096, 16384) if w < width} | {width})
    out = {"model": a.model, "torch": torch.__version__, "down_proj_width": width, "window": a.window,
           "eval_windows": a.eval_windows, "noise": {}, "quality": []}

    def dump():
        with open(a.json, "w") as f:
            json.dump(out, f, indent=1)

    for name in [e for e in a.estimators.split(",") if e]:
        kind, k = parse_est(name)
        rec = {}
        gen = torch.Generator().manual_seed(11)
        olds = install(model, kind, k, gen, rec, a.draws, widths)
        t0 = time.time()
        with torch.no_grad():
            for row in evalw[: a.noise_windows]:
                model(row[None, :])
        uninstall(model, olds)
        layers = {i: v for i, v in rec.items() if isinstance(i, int)}
        summ = {
            "rel_out": [math.sqrt(v["n2"] / v["y2"]) for v in layers.values()],
            "rel_resid": [math.sqrt(v["n2"] / v["h2"]) for v in layers.values()],
            "rel_per_element": [math.sqrt(v["per_el_noise2"] / v["per_el_sig2"]) for v in layers.values()],
            "bias_rel_of_mean": [math.sqrt(v["mean_err2"] / v["y2"]) for v in layers.values()],
            "draws": a.draws,
            "width": {w: [math.sqrt(v["width"][w][0] / v["width"][w][1]) for v in layers.values()]
                      for w in layers[0]["width"]},
        }
        out["noise"][name] = summ
        med = lambda xs: sorted(xs)[len(xs) // 2]
        print(f"{name:>8}: rel_out med {med(summ['rel_out']):.4f} max {max(summ['rel_out']):.4f} | rel_resid med "
              f"{med(summ['rel_resid']):.5f} | per-element {med(summ['rel_per_element']):.4f} | mean-of-{a.draws} "
              f"{med(summ['bias_rel_of_mean']):.4f} (no-bias {med(summ['rel_out']) / math.sqrt(a.draws):.4f}) | "
              f"width " + " ".join(f"{w}:{med(v):.4f}" for w, v in summ["width"].items()) +
              f" | {time.time() - t0:.0f}s", flush=True)
        dump()

    qual = [e for e in a.quality.split(",") if e]
    if not qual:
        return
    t0 = time.time()
    ref, ref_top1, ref_gens = evaluate(model, evalw, None, prompts, a.gen_tokens)
    ref.update(config="ref", seed=None, seconds=time.time() - t0)
    out["quality"].append(ref)
    print(f"     ref: ppl {ref['ppl']:.4f} | {ref['seconds']:.0f}s", flush=True)
    for name in qual:
        kind, k = parse_est(name)
        for seed in range(a.seeds):
            gen = torch.Generator().manual_seed(100 + seed)
            olds = install(model, kind, k, gen)
            t0 = time.time()
            res, _, gens = evaluate(model, evalw, ref_top1, prompts, a.gen_tokens)
            uninstall(model, olds)
            res.update(config=name, seed=seed, seconds=time.time() - t0,
                       greedy_prefix_match=[prefix_match(x, y) for x, y in zip(gens, ref_gens)])
            out["quality"].append(res)
            print(f"{name:>8} s{seed}: ppl {res['ppl']:.4f} ({100 * (res['ppl'] / ref['ppl'] - 1):+.2f}%) | top1 agree "
                  f"{res['top1_agreement']:.4f} | greedy prefix {res['greedy_prefix_match']} / {a.gen_tokens} | "
                  f"{res['seconds']:.0f}s", flush=True)
            dump()
    dump()


if __name__ == "__main__":
    sys.exit(main())
