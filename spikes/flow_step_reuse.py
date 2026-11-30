"""Cleartext falsifier for ODE-step reuse in dark inference of a flow-matching transformer.

Model: FLUX.2 [klein] base 4B (rectified flow, 5 double-stream + 20 single-stream blocks, d = 3072, 24 heads,
SwiGLU inner 9216, Euler sampler, classifier-free guidance), and the step-distilled FLUX.2 [klein] 4B as the
"fewer steps" alternative. Every variant runs the same prompts and seeds; images are compared afterwards with
`flow_step_reuse_metrics.py` against the reference (base model, all steps, exact nonlinearities).

What each variant changes, and what a dark path would pay for it on a reused step (counts are written per run):

* `ref`: exact.
* `spline_floor`: every SiLU through a 256-bucket quadratic spline and every softmax exponent through a 2048-bucket
  quadratic spline, bucket chosen fresh each step. The approximation floor of the dark gates themselves.
* `silu_tangent_kK` / `exp_tangent_kK`: on steps that are not full (full when `step % K == 0`), the nonlinearity is
  replaced by its tangent at the input of the last full step: `f(x0) + f'(x0) (x - x0)`. Dark cost: one secret
  product per element instead of a spline gate.
* `silu_stale_kK` / `exp_stale_kK` / `both_stale_kK`: on non-full steps, the quadratic piece of the bucket the input
  fell in at the last full step is evaluated at the new input (the spline gate's one-hot / coefficient output is
  reused; no new DPF key, no index truncation). Dark cost: two secret products per element.
* `block_reuse_kK` (order 0) / `block_forecast_kK` (order 1): on non-full steps every block's residual contribution is
  replaced by the last full step's (order 0) or by its first-order extrapolation in the public timestep (order 1).
  Dark cost: zero gates, zero rounds (a public linear combination of shares).
* `steps_N`: the base model with N steps, all exact (equal gate budget to the K variants at N = ceil(50 / K)).
* `distilled_4`: FLUX.2 [klein] 4B (step-distilled, no guidance) at 4 steps.

Statistics (`stats` runs, the reference only): for a fixed random sample of positions at every SiLU site and every
attention site, the input trajectory over steps; written as `.npz` for `flow_step_reuse_metrics.py --stats`.
"""

import argparse
import gc
import json
import math
import os
import sys
import time

import numpy as np
import torch
import torch.nn.functional as F

import diffusers.models.transformers.transformer_flux2 as tf
from diffusers import Flux2KleinPipeline, Flux2Transformer2DModel

PROMPTS = [
    "a red fox sitting in fresh snow at dawn, telephoto photograph",
    "an isometric illustration of a small bakery with a striped awning",
    "close-up of a hummingbird drinking from a purple flower, high shutter speed",
    "a bowl of ramen on a wooden table, steam rising, overhead shot",
    "a lighthouse on a rocky coast during a storm, dramatic waves",
    "a watercolor painting of a canal in Amsterdam with bicycles",
    "a vintage typewriter on a desk next to a cup of coffee, film photo",
    "a futuristic city skyline at night with neon signs and rain",
    "portrait of an elderly fisherman with a knitted hat, natural light",
    "a field of sunflowers under a blue sky with cumulus clouds",
    "a chess board mid-game, shallow depth of field",
    "a cat wearing a tiny wizard hat, studio photograph",
    "a mountain lake reflecting snowy peaks, early morning mist",
    "a plate of colorful macarons arranged in a spiral",
    "a sign that says OPEN 24 HOURS in a diner window",
    "an astronaut riding a horse on the moon, digital art",
]

D_MODEL, HEADS, D_HEAD, FF = 3072, 24, 128, 9216


class Ctrl:
    """Per-run state read by the patched modules."""

    def __init__(self):
        self.reset(None, 1)

    def reset(self, variant, n_branch):
        self.v = variant or {}
        self.n_branch = n_branch
        self.fwd = -1
        self.step = 0
        self.branch = 0
        self.t = 0.0
        self.site = 0
        self.full = True
        self.cache = {}  # (kind, branch, site) -> tensors on CPU
        self.gates = {"silu_spline": 0, "exp_spline": 0, "products": 0}
        self.ranges = {}  # (kind, site) -> absmax (calibration)
        self.stat = None  # dict for trajectory sampling, or None

    def begin_forward(self, t):
        self.fwd += 1
        self.step = self.fwd // self.n_branch
        self.branch = self.fwd % self.n_branch
        self.t = float(t)
        self.site_silu = 0
        self.site_attn = 0
        self.site_block = 0
        k = self.v.get("k", 0)
        self.full = k == 0 or self.step % k == 0


C = Ctrl()
CAL = {}  # calibrated domains: (kind, site) -> absmax over the calibration set


def taylor_quad_coeffs(f, df, d2f, lo, hi, nb, device):
    """Per-bucket quadratic `a + b x + c x^2`: the second-order Taylor polynomial of f at the bucket centre."""
    w = (hi - lo) / nb
    m = lo + w * (torch.arange(nb, device=device, dtype=torch.float64) + 0.5)
    f0, f1, f2 = f(m), df(m), d2f(m) / 2
    # f0 + f1 (x - m) + f2 (x - m)^2
    a = f0 - f1 * m + f2 * m * m
    b = f1 - 2 * f2 * m
    c = f2
    return a.float(), b.float(), c.float(), w


def silu64(x):
    return x * torch.sigmoid(x)


def dsilu64(x):
    s = torch.sigmoid(x)
    return s * (1 + x * (1 - s))


def d2silu64(x):
    s = torch.sigmoid(x)
    return s * (1 - s) * (2 + x * (1 - 2 * s))


def bucket_of(x, lo, w, nb):
    return ((x - lo) / w).floor().clamp_(0, nb - 1).to(torch.int16)


def spline_eval(x, idx, coeffs):
    a, b, c = coeffs
    i = idx.long()
    xf = x.float()
    return (a[i] + b[i] * xf + c[i] * xf * xf).to(x.dtype)


SPL = {}  # (kind, site) -> (lo, w, nb, coeffs)


def spline_for(kind, site, device):
    key = (kind, site)
    if key not in SPL:
        r = CAL.get(key)
        if r is None:
            raise RuntimeError(f"no calibrated domain for {key}; run the reference first")
        if kind == "silu":
            lo, hi, nb = -1.05 * r, 1.05 * r, 256
            a, b, c, w = taylor_quad_coeffs(silu64, dsilu64, d2silu64, lo, hi, nb, device)
        else:  # exp of (score - row-independent public shift); domain [-r, 0] after the shift
            lo, hi, nb = -1.05 * r, 0.0, 2048
            a, b, c, w = taylor_quad_coeffs(torch.exp, torch.exp, torch.exp, lo, hi, nb, device)
        SPL[key] = (lo, w, nb, (a, b, c))
    return SPL[key]


def record_range(kind, site, x):
    m = float(x.detach().abs().max())
    k = (kind, site)
    C.ranges[k] = max(C.ranges.get(k, 0.0), m)


def sample_traj(kind, site, x):
    if C.stat is None:
        return
    key = (kind, C.branch, site)
    flat = x.detach().reshape(-1)
    if key not in C.stat["idx"]:
        g = torch.Generator(device="cpu").manual_seed(1000 * site + (7 if kind == "attn" else 3) + C.branch)
        C.stat["idx"][key] = torch.randint(0, flat.numel(), (C.stat["n"],), generator=g).to(flat.device)
    C.stat["traj"].setdefault(key, []).append(flat[C.stat["idx"][key]].float().cpu().numpy())


def swiglu_forward(self, x):
    half = x.shape[-1] // 2
    g, u = x[..., :half], x[..., half:]
    site = C.site_silu
    C.site_silu += 1
    mode = C.v.get("silu", "exact")
    record_range("silu", site, g)
    sample_traj("silu", site, g)
    key = ("silu", C.branch, site)
    n = g.numel()
    if mode == "exact":
        a = F.silu(g)
        C.gates["silu_spline"] += n
    elif mode == "spline":
        lo, w, nb, co = spline_for("silu", site, g.device)
        a = spline_eval(g, bucket_of(g.float(), lo, w, nb), co)
        C.gates["silu_spline"] += n
    elif mode == "tangent":
        if C.full:
            gf = g.float()
            s = torch.sigmoid(gf)
            d = s * (1 + gf * (1 - s))
            C.cache[key] = ((gf * s - d * gf).cpu(), d.cpu())  # fp32: the tangent error is not mixed with cache rounding
            a = F.silu(g)
            C.gates["silu_spline"] += n
        else:
            c0, d = (t.to(g.device, non_blocking=True) for t in C.cache[key])
            a = (c0.float() + d.float() * g.float()).to(g.dtype)
            C.gates["products"] += n
    elif mode == "stale":
        lo, w, nb, co = spline_for("silu", site, g.device)
        if C.full:
            idx = bucket_of(g.float(), lo, w, nb)
            C.cache[key] = idx.cpu()
            C.gates["silu_spline"] += n
        else:
            idx = C.cache[key].to(g.device, non_blocking=True)
            C.gates["products"] += 2 * n
        a = spline_eval(g, idx, co)
    else:
        raise ValueError(mode)
    return a * u


def attention(query, key, value, attn_mask=None, backend=None, parallel_config=None, **kw):
    """Explicit softmax attention (layout [B, S, H, D]) with the exponent variants."""
    assert attn_mask is None
    site = C.site_attn
    C.site_attn += 1
    mode = C.v.get("exp", "exact")
    B, S, H, Dh = query.shape
    q = query.transpose(1, 2)
    k = key.transpose(1, 2)
    v = value.transpose(1, 2)
    scale = 1.0 / math.sqrt(Dh)
    need_scores = mode != "exact" or C.stat is not None or C.v.get("calibrate", False)
    if not need_scores:
        C.gates["exp_spline"] += B * H * S * S
        o = F.scaled_dot_product_attention(q, k, v)
        return o.transpose(1, 2)
    out = torch.empty_like(q)
    ck = ("attn", C.branch, site)
    for h in range(H):
        z = (q[:, h] @ k[:, h].transpose(-1, -2)).float() * scale  # [B, S, S]
        zs = z - z.amax(dim=-1, keepdim=True)  # shift-invariant; the dark path uses a public shift instead
        if h == 0:
            sample_traj("attn", site, z)
        record_range("attn", site, zs)
        n = zs.numel()
        hk = ck + (h,)
        if mode in ("exact",):
            w = torch.exp(zs)
            C.gates["exp_spline"] += n
        elif mode == "spline":
            lo, wd, nb, co = spline_for("attn", site, z.device)
            w = spline_eval(zs, bucket_of(zs, lo, wd, nb), co).clamp_min(0)
            C.gates["exp_spline"] += n
        elif mode == "tangent":
            if C.full:
                C.cache[hk] = z.cpu()  # fp32 (scores are O(10-100); fp16 would add ~0.03)
                w = torch.exp(zs)
                C.gates["exp_spline"] += n
            else:
                z0 = C.cache[hk].to(z.device, non_blocking=True).float()
                m0 = z0.amax(dim=-1, keepdim=True)
                w = torch.exp(z0 - m0) * (1 + (z - z0))
                w = w.clamp_min(0)
                C.gates["products"] += n
        elif mode == "stale":
            lo, wd, nb, co = spline_for("attn", site, z.device)
            if C.full:
                idx = bucket_of(zs, lo, wd, nb)
                C.cache[hk] = (idx.cpu(), z.amax(dim=-1, keepdim=True).cpu())
                C.gates["exp_spline"] += n
                w = spline_eval(zs, idx, co)
            else:
                idx, m0 = C.cache[hk]
                idx = idx.to(z.device)
                zs0 = z - m0.to(z.device)  # the shift stays the one of the full step, as a public shift would
                w = spline_eval(zs0, idx, co)
                C.gates["products"] += 2 * n
            w = w.clamp_min(0)
        else:
            raise ValueError(mode)
        p = (w / w.sum(dim=-1, keepdim=True).clamp_min(1e-30)).to(v.dtype)
        out[:, h] = p @ v[:, h]
    return out.transpose(1, 2)


def wrap_block(block, kind):
    orig = block.forward

    def fwd(*args, **kwargs):
        site = C.site_block
        C.site_block += 1
        mode = C.v.get("block", "exact")
        if mode == "exact":
            return orig(*args, **kwargs)
        key = ("block", C.branch, site)
        if kind == "double":
            h_in, e_in = kwargs["hidden_states"], kwargs["encoder_hidden_states"]
            ins = (e_in, h_in)
        else:
            ins = (kwargs["hidden_states"],)
        if C.full:
            outs = orig(*args, **kwargs)
            outs_t = outs if isinstance(outs, tuple) else (outs,)
            res = tuple((o - i).float() for o, i in zip(outs_t, ins))
            hist = C.cache.get(key, [])
            hist = (hist + [(C.t, res)])[-2:]
            C.cache[key] = hist
            return outs
        hist = C.cache[key]
        t1, r1 = hist[-1]
        if mode == "forecast" and len(hist) == 2:
            t0, r0 = hist[0]
            a = (C.t - t1) / (t1 - t0)
            pred = tuple(x1 + a * (x1 - x0) for x0, x1 in zip(r0, r1))
        else:
            pred = r1
        outs = tuple((i.float() + r).to(i.dtype) for i, r in zip(ins, pred))
        return outs if kind == "double" else outs[0]

    block.forward = fwd


def install(transformer):
    tf.Flux2SwiGLU.forward = swiglu_forward
    tf.dispatch_attention_fn = attention
    for b in transformer.transformer_blocks:
        wrap_block(b, "double")
    for b in transformer.single_transformer_blocks:
        wrap_block(b, "single")
    orig = transformer.forward

    def fwd(*args, **kwargs):
        C.begin_forward(kwargs["timestep"].flatten()[0])
        return orig(*args, **kwargs)

    transformer.forward = fwd


VARIANTS = {
    "ref": {},
    "spline_floor": {"silu": "spline", "exp": "spline"},
    "silu_tangent_k3": {"silu": "tangent", "k": 3},
    "silu_stale_k3": {"silu": "stale", "k": 3},
    "exp_tangent_k3": {"exp": "tangent", "k": 3},
    "exp_stale_k3": {"exp": "stale", "k": 3},
    "both_stale_k3": {"silu": "stale", "exp": "stale", "k": 3},
    "block_reuse_k3": {"block": "reuse", "k": 3},
    "block_forecast_k3": {"block": "forecast", "k": 3},
    "block_forecast_k2": {"block": "forecast", "k": 2},
    "steps_17": {"steps": 17},
    "steps_25": {"steps": 25},
    "distilled_4": {"distilled": True, "steps": 4},
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--variants", default=",".join(VARIANTS))
    ap.add_argument("--prompts", type=int, default=len(PROMPTS))
    ap.add_argument("--size", type=int, default=512)
    ap.add_argument("--steps", type=int, default=50)
    ap.add_argument("--cfg", type=float, default=4.0)
    ap.add_argument("--dtype", default="bfloat16")
    ap.add_argument("--calib", type=int, default=4, help="prompts whose reference runs calibrate the spline domains")
    ap.add_argument("--stats", type=int, default=2, help="prompts whose reference runs sample input trajectories")
    ap.add_argument("--stat-n", type=int, default=4096)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    dt = getattr(torch, a.dtype)
    torch.backends.cuda.matmul.allow_tf32 = False

    base = Flux2KleinPipeline.from_pretrained("black-forest-labs/FLUX.2-klein-base-4B", torch_dtype=dt)
    # Prompt embeddings once, then the text encoder leaves the device.
    base.text_encoder.to(dev)
    embeds = []
    with torch.no_grad():
        for p in PROMPTS[: a.prompts]:
            pe, _ = base.encode_prompt(prompt=p, device=dev, num_images_per_prompt=1)
            ne, _ = base.encode_prompt(prompt="", device=dev, num_images_per_prompt=1)
            embeds.append((pe.cpu(), ne.cpu()))
    base.text_encoder = None  # prompt embeddings are passed in; the encoder is not needed again
    gc.collect()
    if dev == "cuda":
        torch.cuda.empty_cache()
    base.transformer.to(dev)
    base.vae.to(dev)
    install(base.transformer)
    distilled = None

    cal_path = os.path.join(a.out, "calibration.json")
    cal_cfg = {"size": a.size, "steps": a.steps, "cfg": a.cfg, "dtype": a.dtype, "calib": a.calib}
    if os.path.exists(cal_path):
        saved = json.load(open(cal_path))
        if saved.get("config") != cal_cfg:
            raise SystemExit(f"{cal_path} was calibrated under {saved.get('config')}, this run is {cal_cfg}")
        for k, v in saved["domains"].items():
            kind, site = k.split(":")
            CAL[(kind, int(site))] = v
    log = open(os.path.join(a.out, "runs.jsonl"), "a")
    names = a.variants.split(",")
    if "ref" in names:
        names = ["ref"] + [n for n in names if n != "ref"]
    for name in names:
        var = dict(VARIANTS[name])
        if var.get("distilled"):
            if distilled is None:
                base.transformer.to("cpu")
                tr = Flux2Transformer2DModel.from_pretrained(
                    "black-forest-labs/FLUX.2-klein-4B", subfolder="transformer", torch_dtype=dt
                ).to(dev)
                install(tr)
                distilled = Flux2KleinPipeline(**{**base.components, "transformer": tr})
            pipe = distilled
        else:
            if distilled is not None:
                distilled.transformer.to("cpu")
                base.transformer.to(dev)
            pipe = base
        steps = var.get("steps", a.steps)
        cfg = 1.0 if var.get("distilled") else a.cfg
        n_branch = 2 if cfg > 1.0 else 1
        for pi in range(a.prompts):
            fn = os.path.join(a.out, f"{name}_{pi:02d}.png")
            if os.path.exists(fn):
                continue
            C.reset(var, n_branch)
            if name == "ref" and pi < a.stats:
                C.stat = {"n": a.stat_n, "idx": {}, "traj": {}}
            if name == "ref" and pi < a.calib:
                C.v = dict(C.v, calibrate=True)
            pe, ne = (e.to(dev) for e in embeds[pi])
            gen = torch.Generator(device="cpu").manual_seed(1234 + pi)
            t0 = time.time()
            with torch.no_grad():
                img = pipe(
                    prompt_embeds=pe,
                    negative_prompt_embeds=ne if n_branch == 2 else None,
                    height=a.size,
                    width=a.size,
                    num_inference_steps=steps,
                    guidance_scale=cfg,
                    generator=gen,
                ).images[0]
            el = time.time() - t0
            img.save(fn)
            rec = {"variant": name, "prompt": pi, "steps": steps, "cfg": cfg, "seconds": round(el, 2),
                   "forwards": C.fwd + 1, "gates": dict(C.gates), "size": a.size, "dtype": a.dtype}
            log.write(json.dumps(rec) + "\n")
            log.flush()
            print(json.dumps(rec), flush=True)
            if name == "ref" and pi < a.calib:
                for k, v in C.ranges.items():
                    CAL[k] = max(CAL.get(k, 0.0), v)
                json.dump({"config": cal_cfg, "domains": {f"{k[0]}:{k[1]}": v for k, v in CAL.items()}},
                          open(cal_path, "w"), indent=0)
            if C.stat is not None:
                np.savez_compressed(
                    os.path.join(a.out, f"traj_{pi:02d}.npz"),
                    **{f"{k[0]}_b{k[1]}_s{k[2]}": np.stack(v) for k, v in C.stat["traj"].items()},
                )
            C.cache.clear()


if __name__ == "__main__":
    sys.exit(main())
