#!/usr/bin/env python3
"""Cleartext falsifier (no cryptography) for running stock checkpoints on the dark path's integer linear layers.

The question: with static int8 activations (one public scale per linear-layer input, fixed offline, as the dark
path needs because a data-dependent scale is a secret), does a QuaRot-style randomized Hadamard rotation of every
linear layer's input recover the accuracy that activation outliers destroy, and does the 2,049-bucket SiLU table
of the wrap-free LUT gate keep it?

Every `nn.Linear` inside the decoder layers (attention / linear-attention projections and the MLP) is replaced.
For an input `x` (row vector, length `K`) and weight `W` (`N x K`):

* rotation (`rot`): `R = D H_B`, `D` a random sign diagonal (one per input width `K`, seeded), `H_B` the orthonormal
  Walsh-Hadamard matrix applied blockwise with `B` the largest power of two dividing `K`, capped at 1024 (the dark
  path's `HADAMARD_BLOCK`). `x R (W R)^T = x W^T`, so the model is unchanged before quantization. `W R` is computed
  offline; `x R` is a linear map, which each custodian applies to its own additive share without communication;
* weights (`w8`): per output channel symmetric round-to-nearest int8, `s_w[j] = max_k |W'[j, k]| / 127`;
* activations (`a8`): `q = clamp(floor(x' / s_x + u), -127, 127)` with `u` uniform in `[0, 1)` (stochastic rounding:
  the truncation of a masked share yields `floor` plus the carry of the low bits against a uniform mask, which
  is this distribution) and a static per-site scale `s_x` from a separate calibration text: `max` (`max|x'| / 127`)
  or `mse` (the clip ratio of `max|x'|` minimizing the calibration-sample quantization MSE). Elements beyond the
  clip are counted; in the dark path each needs a clamp, i.e. a comparison, which is not free;
* integer product: exact (`exact_int8_mm`), then `* s_x * s_w[j]`;
* SiLU table (`lut63`, `lut511`), on top of `a8` for the MLP gate: per output column the public power of two
  `2^c_j` is the largest with `128 ||Wq[j]||_1 2^c_j < 2^30`, so `g' = g 2^c_j + 2^30` is in `[0, 2^31)` for
  every int8 input; the bucket index is `floor(g' / 2^20 + u)` (in `[0, 2048]`), entry `b` is `silu` at
  `g' = b 2^20`, quantized to `[-63, 63]` or `[-511, 511]` at a static per-layer output scale (calibration max of
  `|silu(g)|`), and multiplies `u = x W_u` (exact integer, dequantized). This is the gate of
  `crates/dark-pouw/src/bin/nonlinear_falsifiers.rs` (`--mode lut`), here inside a full model.

Not quantized here, and so not tested: embeddings, the LM head, norms, attention scores and softmax, the
linear-attention recurrence and its depthwise convolution (other lanes own those nonlinearities). Reference: the
checkpoint's weights in f32 with f32 compute.

Metrics: perplexity over held-out WikiText-2 test windows; teacher-forced top-1 agreement with the reference at
every predicted position; greedy generation from fixed prompts, the number of tokens equal to the reference's
before the first difference. Plus, per weight, `128 max_j ||Wq[j]||_1` against `M31 / 2`: whether the product
fits one M31 plane of `lpn_mask` (`X_ABS_MAX = 128`), and the same at 16-bit weights.

Run on a box, not the Mac: `python3 spikes/quarot_static_int8.py --model Qwen/Qwen3.5-0.8B-Base --json out.json`.
"""
import argparse
import json
import math
import sys
import time

import torch
import torch.nn as nn
import torch.nn.functional as F

HADAMARD_CAP = 1024
M31 = 2**31 - 1
X_ABS_MAX = 128


def block_size(k):
    return min(k & -k, HADAMARD_CAP)


def fwht_blocks(x, b):
    """Orthonormal Walsh-Hadamard transform of each length-`b` block of the last dimension."""
    shape = x.shape
    k = shape[-1]
    assert k % b == 0 and b & (b - 1) == 0
    y = x.reshape(-1, k // b, b)
    h = 1
    while h < b:
        y = y.reshape(-1, k // b, b // (2 * h), 2, h)
        a, c = y[..., 0, :], y[..., 1, :]
        y = torch.stack((a + c, a - c), dim=-2)
        h *= 2
    return (y.reshape(shape) / math.sqrt(b)).to(x.dtype)


class Rotation:
    def __init__(self, seed):
        self.seed = seed
        self.signs = {}

    def get(self, k):
        if k not in self.signs:
            g = torch.Generator().manual_seed(self.seed * 1_000_003 + k)
            self.signs[k] = (torch.randint(0, 2, (k,), generator=g) * 2 - 1).float()
        return self.signs[k]

    def apply(self, x):
        k = x.shape[-1]
        return fwht_blocks(x * self.get(k), block_size(k))


EXACT_CHUNK = 1024
assert 127 * 127 * EXACT_CHUNK < 2**24


def exact_int8_mm(q, wq_t):
    """`q W` for int8-valued `q` (`M x K`, float) and int8 `W` (`K x N`), exactly: each `K`-chunk of 1024 is an f32
    product whose partial sums are integers of magnitude `<= 127^2 * 1024 < 2^24` (so every f32 addition is exact),
    and the chunks are summed in f64. (`torch._int_mm` is exact too but about 90x slower on CPU.)"""
    acc = None
    for c0 in range(0, q.shape[1], EXACT_CHUNK):
        part = (q[:, c0:c0 + EXACT_CHUNK].float() @ wq_t[c0:c0 + EXACT_CHUNK].float()).double()
        acc = part if acc is None else acc + part
    return acc


def quant_w8(w):
    s = w.abs().amax(dim=1).clamp(min=1e-12) / 127.0
    q = torch.clamp(torch.round(w / s[:, None]), -127, 127).to(torch.int8)
    return q, s


class SiteStats:
    """Calibration statistics of one linear-layer input, in both bases."""

    def __init__(self):
        self.amax = {False: 0.0, True: 0.0}
        self.samples = {False: [], True: []}


class Cfg:
    def __init__(self, name, rot=False, w8=False, a8=None, lut=None):
        self.name, self.rot, self.w8, self.a8, self.lut = name, rot, w8, a8, lut


CONFIGS = {
    "ref": Cfg("ref"),
    "w8": Cfg("w8", w8=True),
    "w8a8_max": Cfg("w8a8_max", w8=True, a8="max"),
    "w8a8_mse": Cfg("w8a8_mse", w8=True, a8="mse"),
    "rot_w8a8_max": Cfg("rot_w8a8_max", rot=True, w8=True, a8="max"),
    "rot_w8a8_mse": Cfg("rot_w8a8_mse", rot=True, w8=True, a8="mse"),
    "rot_w8a8_mse_lut511": Cfg("rot_w8a8_mse_lut511", rot=True, w8=True, a8="mse", lut=511),
    "rot_w8a8_mse_lut63": Cfg("rot_w8a8_mse_lut63", rot=True, w8=True, a8="mse", lut=63),
    "w8a8_mse_lut63": Cfg("w8a8_mse_lut63", w8=True, a8="mse", lut=63),
}


class Counters:
    def __init__(self):
        self.elements = 0
        self.clamped = 0
        self.lut_out_clamped = 0
        self.lut_elements = 0


class QLinear(nn.Module):
    def __init__(self, lin, cfg, rot, s_x, gen, ctr):
        super().__init__()
        w = lin.weight.detach().float()
        self.n, self.k = w.shape
        self.cfg, self.rotation, self.gen, self.ctr = cfg, rot, gen, ctr
        self.bias = None if lin.bias is None else lin.bias.detach().float()
        if cfg.rot:
            w = rot.apply(w)
        self.s_x = s_x
        if cfg.w8:
            self.wq, self.s_w = quant_w8(w)
            self.wq_t = self.wq.t().contiguous()
            self.w = None
        else:
            self.w = w
        out_dtype = lin.weight.dtype
        self.out_dtype = out_dtype

    def int_product(self, x):
        """`(q W_q^T as integer-valued f64, per-column scale)` for an input already in the rotated basis."""
        shp = x.shape
        x2 = x.reshape(-1, self.k).float()
        v = x2 / self.s_x
        u = torch.rand(v.shape, generator=self.gen)
        q = torch.floor(v + u)
        self.ctr.elements += q.numel()
        self.ctr.clamped += int((q.abs() > 127).sum())
        q = q.clamp(-127, 127)
        return exact_int8_mm(q, self.wq_t), (self.s_x * self.s_w), shp

    def forward(self, x):
        xin = x.float()
        if self.cfg.rot:
            xin = self.rotation.apply(xin)
        if self.cfg.a8 is not None:
            yi, sc, shp = self.int_product(xin)
            y = (yi.float() * sc).reshape(*shp[:-1], self.n)
        elif self.cfg.w8:
            y = (xin @ self.wq_t.float()) * self.s_w
        else:
            y = xin @ self.w.t()
        if self.bias is not None:
            y = y + self.bias
        return y.to(x.dtype)


def lut_silu(g_int, col_scale, l1, omax, s_s, gen, ctr):
    """The wrap-free 2,049-bucket SiLU table on the exact integer gate `g_int` (`M x N`, integer-valued f64)."""
    c = torch.floor(torch.log2((2.0**30) / (X_ABS_MAX * l1.double().clamp(min=1))))
    c = torch.where(X_ABS_MAX * l1.double() * torch.pow(2.0, c) >= 2.0**30, c - 1, c)
    v = g_int.double() * torch.pow(2.0, c - 20) + 1024.0
    u = torch.rand(v.shape, generator=gen, dtype=torch.float64)
    idx = torch.floor(v + u)
    assert idx.min() >= 0 and idx.max() <= 2048, "bucket index out of [0, 2048]: the wrap-free bound failed"
    g_center = (idx - 1024.0) * torch.pow(2.0, 20 - c) * col_scale.double()
    entry = F.silu(g_center.float())
    q = torch.round(entry / s_s)
    ctr.lut_elements += q.numel()
    ctr.lut_out_clamped += int((q.abs() > omax).sum())
    return q.clamp(-omax, omax) * s_s


class LutMlp(nn.Module):
    def __init__(self, mlp, omax, s_s, gen, ctr):
        super().__init__()
        self.gate, self.up, self.down = mlp.gate_proj, mlp.up_proj, mlp.down_proj
        assert isinstance(self.gate, QLinear) and self.gate.cfg.a8 is not None
        self.l1 = self.gate.wq.abs().sum(dim=1, dtype=torch.int64)
        self.omax, self.s_s, self.gen, self.ctr = omax, s_s, gen, ctr

    def forward(self, x):
        g = self.gate
        xin = x.float()
        if g.cfg.rot:
            xin = g.rotation.apply(xin)
        gi, sc, shp = g.int_product(xin)
        s = lut_silu(gi, sc, self.l1, self.omax, self.s_s, self.gen, self.ctr).reshape(*shp[:-1], g.n)
        return self.down((s * self.up(x).float()).to(x.dtype))


def decoder_layers(model):
    for path in ("model.layers", "model.language_model.layers", "language_model.model.layers", "model.model.layers"):
        obj = model
        try:
            for p in path.split("."):
                obj = getattr(obj, p)
            return obj
        except AttributeError:
            continue
    raise SystemExit("cannot find the decoder layers")


def linear_sites(model):
    out = []
    for li, layer in enumerate(decoder_layers(model)):
        for name, mod in layer.named_modules():
            if isinstance(mod, nn.Linear):
                out.append((f"{li}.{name}", layer, name, mod))
    return out


def set_sub(root, dotted, new):
    parts = dotted.split(".")
    obj = root
    for p in parts[:-1]:
        obj = getattr(obj, p)
    setattr(obj, parts[-1], new)


def get_sub(root, dotted):
    obj = root
    for p in dotted.split("."):
        obj = getattr(obj, p)
    return obj


def calibrate(model, sites, ids, rot, samples_per_call, seed):
    stats = {key: SiteStats() for key, *_ in sites}
    silu_max = {}
    gen = torch.Generator().manual_seed(seed)
    hooks = []

    def pre(key):
        def f(mod, args):
            x = args[0].detach().float().reshape(-1, args[0].shape[-1])
            st = stats[key]
            for r in (False, True):
                xr = rot.apply(x) if r else x
                st.amax[r] = max(st.amax[r], float(xr.abs().max()))
                idx = torch.randint(0, xr.numel(), (samples_per_call,), generator=gen)
                st.samples[r].append(xr.reshape(-1)[idx].clone())
        return f

    def gate_post(li):
        def f(mod, args, out):
            silu_max[li] = max(silu_max.get(li, 0.0), float(F.silu(out.detach().float()).abs().max()))
        return f

    for key, layer, name, mod in sites:
        hooks.append(mod.register_forward_pre_hook(pre(key)))
    for li, layer in enumerate(decoder_layers(model)):
        mlp = getattr(layer, "mlp", None)
        if mlp is not None and hasattr(mlp, "gate_proj"):
            hooks.append(mlp.gate_proj.register_forward_hook(gate_post(li)))
    with torch.no_grad():
        for row in ids:
            model(row[None, :])
    for h in hooks:
        h.remove()
    return stats, silu_max


def mse_scale(samples, amax, gen):
    """Clip ratio of `amax` minimizing the stochastic-rounding int8 MSE on the calibration samples."""
    best = None
    for r in torch.linspace(0.02, 1.0, 50).tolist():
        s = max(amax * r, 1e-12) / 127.0
        v = samples / s
        q = torch.floor(v + torch.rand(v.shape, generator=gen)).clamp(-127, 127)
        e = float(((q * s - samples) ** 2).mean())
        if best is None or e < best[0]:
            best = (e, s, r)
    return best[1], best[2]


def install(model, cfg, sites, stats, silu_max, rot, seed, ctr):
    gen = torch.Generator().manual_seed(seed)
    originals = {}
    scales = {}
    sgen = torch.Generator().manual_seed(seed + 1)
    for key, layer, name, mod in sites:
        s_x = None
        if cfg.a8 is not None:
            st = stats[key]
            amax = st.amax[cfg.rot]
            if cfg.a8 == "max":
                s_x, ratio = amax / 127.0, 1.0
            else:
                s_x, ratio = mse_scale(torch.cat(st.samples[cfg.rot]), amax, sgen)
            scales[key] = {"s_x": s_x, "clip_ratio": ratio, "amax": amax}
        originals[key] = (layer, name, mod)
        set_sub(layer, name, QLinear(mod, cfg, rot, s_x, gen, ctr))
    mlps = {}
    if cfg.lut is not None:
        for li, layer in enumerate(decoder_layers(model)):
            mlp = getattr(layer, "mlp", None)
            if mlp is not None and hasattr(mlp, "gate_proj"):
                mlps[li] = mlp
                layer.mlp = LutMlp(mlp, cfg.lut, silu_max[li] / cfg.lut, gen, ctr)
    return originals, mlps, scales


def uninstall(model, originals, mlps):
    for li, mlp in mlps.items():
        decoder_layers(model)[li].mlp = mlp
    for key, (layer, name, mod) in originals.items():
        set_sub(layer, name, mod)


def lpn_plane_report(sites):
    rows = []
    for key, layer, name, mod in sites:
        w = mod.weight.detach().float()
        q8, _ = quant_w8(w)
        l1_8 = int(q8.abs().sum(dim=1, dtype=torch.int64).max())
        s16 = w.abs().amax(dim=1).clamp(min=1e-12) / 32767.0
        q16 = torch.clamp(torch.round(w / s16[:, None]), -32767, 32767)
        l1_16 = int(q16.abs().sum(dim=1, dtype=torch.float64).max())
        rows.append({"site": key, "k": mod.in_features, "n": mod.out_features,
                     "bound_w8": X_ABS_MAX * l1_8, "fits_m31_w8": 2 * X_ABS_MAX * l1_8 < M31,
                     "bound_w16": X_ABS_MAX * l1_16, "fits_m31_w16": 2 * X_ABS_MAX * l1_16 < M31})
    return rows


def evaluate(model, eval_ids, ref_top1, prompts_ids, gen_tokens):
    nll, cnt, agree = 0.0, 0, 0
    top1 = []
    with torch.no_grad():
        for wi, row in enumerate(eval_ids):
            logits = model(row[None, :]).logits[0].float()
            lp = F.log_softmax(logits[:-1], dim=-1)
            tgt = row[1:]
            nll += float(-lp.gather(1, tgt[:, None]).sum())
            cnt += tgt.numel()
            am = logits[:-1].argmax(dim=-1)
            top1.append(am)
            if ref_top1 is not None:
                agree += int((am == ref_top1[wi]).sum())
        gens = []
        for p in prompts_ids:
            out = model.generate(p[None, :], max_new_tokens=gen_tokens, do_sample=False, pad_token_id=0)
            gens.append(out[0, p.numel():].tolist())
    return {"ppl": math.exp(nll / cnt), "nll": nll / cnt, "tokens": cnt,
            "top1_agreement": (agree / cnt) if ref_top1 is not None else 1.0}, top1, gens


def prefix_match(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


PROMPTS = [
    "The history of the railway in the region began",
    "In mathematics, a prime number is",
    "The committee reviewed the quarterly budget and",
    "def fibonacci(n):\n    ",
]


def self_check():
    """Rotation leaves `x W^T` unchanged, and `exact_int8_mm` equals the int64 product at the worst-case
    magnitudes (all entries `+-127`, `K` past one chunk)."""
    g = torch.Generator().manual_seed(5)
    rot = Rotation(3)
    for k in (1024, 3584, 4096, 14336):
        x = torch.randn(4, k, generator=g, dtype=torch.float64)
        w = torch.randn(8, k, generator=g, dtype=torch.float64)
        y0 = x @ w.t()
        y1 = rot.apply(x) @ rot.apply(w).t()
        assert float((y0 - y1).abs().max()) < 1e-9 * k, f"rotation changed the product at K={k}"
    k = 3 * EXACT_CHUNK + 17
    q = (torch.randint(0, 2, (16, k), generator=g) * 254 - 127).float()
    w = (torch.randint(0, 2, (k, 24), generator=g) * 254 - 127).to(torch.int8)
    exact = q.long() @ w.long()
    assert torch.equal(exact_int8_mm(q, w).long(), exact), "exact_int8_mm is not exact"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--configs", default=",".join(CONFIGS))
    ap.add_argument("--calib-windows", type=int, default=16)
    ap.add_argument("--eval-windows", type=int, default=32)
    ap.add_argument("--window", type=int, default=512)
    ap.add_argument("--gen-tokens", type=int, default=32)
    ap.add_argument("--samples-per-call", type=int, default=8192)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--json", required=True)
    a = ap.parse_args()
    self_check()
    torch.set_num_threads(a.threads)
    torch.manual_seed(a.seed)
    from datasets import load_dataset
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tok = AutoTokenizer.from_pretrained(a.model)
    t0 = time.time()
    model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.float32)
    model.eval()
    print(f"loaded {a.model} ({type(model).__name__}) in {time.time() - t0:.1f}s", flush=True)

    def windows(split, n):
        ds = load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1", split=split)
        text = "\n\n".join(t for t in ds["text"] if t.strip())
        ids = tok(text, return_tensors="pt").input_ids[0]
        need = n * a.window
        assert ids.numel() >= need, f"{split}: {ids.numel()} tokens < {need}"
        return ids[:need].reshape(n, a.window)

    calib = windows("train", a.calib_windows)
    evalw = windows("test", a.eval_windows)
    prompts = [tok(p, return_tensors="pt").input_ids[0] for p in PROMPTS]

    sites = linear_sites(model)
    print(f"{len(sites)} linear sites in {len(decoder_layers(model))} layers", flush=True)
    rot = Rotation(a.seed)
    t0 = time.time()
    stats, silu_max = calibrate(model, sites, calib, rot, a.samples_per_call, a.seed)
    print(f"calibrated on {calib.numel()} tokens in {time.time() - t0:.1f}s", flush=True)
    out = {"model": a.model, "window": a.window, "calib_tokens": calib.numel(), "eval_windows": a.eval_windows,
           "seed": a.seed, "torch": torch.__version__, "sites": len(sites),
           "hadamard_blocks": {str(k): block_size(k) for k in sorted({m.in_features for _, _, _, m in sites})},
           "outlier_ratio_amax_over_rms": {}, "configs": []}
    for key in [s[0] for s in sites][:: max(1, len(sites) // 12)]:
        st = stats[key]
        r = {}
        for b in (False, True):
            smp = torch.cat(st.samples[b])
            r["rot" if b else "plain"] = st.amax[b] / float(smp.pow(2).mean().sqrt())
        out["outlier_ratio_amax_over_rms"][key] = r
    out["lpn_planes"] = lpn_plane_report(sites)
    nfit8 = sum(r["fits_m31_w8"] for r in out["lpn_planes"])
    nfit16 = sum(r["fits_m31_w16"] for r in out["lpn_planes"])
    print(f"lpn M31 single plane: int8 weights fit {nfit8}/{len(sites)}, 16-bit {nfit16}/{len(sites)}", flush=True)

    ref_top1, ref_gens = None, None
    names = a.configs.split(",")
    assert names[0] == "ref", "the first config must be ref"
    for name in names:
        cfg = CONFIGS[name]
        ctr = Counters()
        originals, mlps, scales = install(model, cfg, sites, stats, silu_max, rot, a.seed + 7, ctr)
        t0 = time.time()
        res, top1, gens = evaluate(model, evalw, ref_top1, prompts, a.gen_tokens)
        uninstall(model, originals, mlps)
        if name == "ref":
            ref_top1, ref_gens = top1, gens
        res["config"] = name
        res["seconds"] = time.time() - t0
        res["greedy_prefix_match"] = [prefix_match(g, r) for g, r in zip(gens, ref_gens)]
        res["greedy_tokens"] = a.gen_tokens
        res["a8_clamped"] = ctr.clamped
        res["a8_elements"] = ctr.elements
        res["lut_out_clamped"] = ctr.lut_out_clamped
        res["lut_elements"] = ctr.lut_elements
        if scales:
            ratios = [v["clip_ratio"] for v in scales.values()]
            res["clip_ratio_min_median"] = [min(ratios), sorted(ratios)[len(ratios) // 2]]
        out["configs"].append(res)
        print(f"{name:>22}: ppl {res['ppl']:9.4f} | top1 agree {res['top1_agreement']:.4f} | greedy prefix "
              f"{res['greedy_prefix_match']} / {a.gen_tokens} | a8 clamped {ctr.clamped}/{ctr.elements} | "
              f"lut clamped {ctr.lut_out_clamped}/{ctr.lut_elements} | {res['seconds']:.0f}s", flush=True)
        with open(a.json, "w") as f:
            json.dump(out, f, indent=1)
    if ref_gens:
        out["ref_greedy_text"] = [tok.decode(g) for g in ref_gens]
    with open(a.json, "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    sys.exit(main())
