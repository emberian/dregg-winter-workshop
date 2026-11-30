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
* activations (`a8`): `q = clamp(floor(x' / s_x + u), -128, 127)` with `u` uniform in `[0, 1)` (stochastic rounding:
  the bit-dealt truncation of `lean/Hfhss/BitTruncation.lean`, `bit_trunc_exact`, yields `floor` plus a carry in
  `{0, 1}` when the dropped bits are not all zero, which is this distribution; on an exact multiple it yields
  `{-1, 0}`, which is not modeled here: for a fixed-point input with `s` dropped bits that case has probability
  about `2^-s` per element and costs one step) and a static per-site scale `s_x` from a separate calibration text: `max` (`max|x'| / 127`)
  or `mse` (the clip ratio of `max|x'|` minimizing the calibration-sample quantization MSE). Sites reading the same
  tensor (`q, k, v`; `gate, up`) share one scale and one rounding: one conversion per activation. Elements beyond
  the clip are counted; in the dark path each needs a clamp, i.e. a comparison, which is not free;
* integer product: exact (`exact_int8_mm`), then `* s_x * s_w[j]`;
* SiLU table (`lut63`, `lut511`), on top of `a8` for the MLP gate: per output column the public power of two
  `2^c_j` is the largest with `128 ||Wq[j]||_1 2^c_j < 2^30`, so `g' = g 2^c_j + 2^30` is in `[0, 2^31)` for
  every int8 input; the bucket index is `floor(g' / 2^20 + u)` (in `[0, 2048]`), entry `b` is `silu` at
  `g' = b 2^20`, quantized to `[-63, 63]` or `[-511, 511]` at a static per-layer output scale (calibration max of
  `|silu(g)|` on the f32 reference gate, before any quantizer is installed; output clamps are counted), and
  multiplies `u = x W_u` (exact integer, dequantized). This is the gate of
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
assert 128 * 127 * EXACT_CHUNK < 2**24


def exact_int8_mm(q, wq_t):
    """`q W` for int8-valued `q` (`M x K`, float, `-128` included) and int8 `W` (`K x N`, `|w| <= 127`), exactly: each
    `K`-chunk of 1024 is an f32 product whose partial sums are integers of magnitude `<= 128 * 127 * 1024 < 2^24` (so
    every f32 addition is exact),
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


class SharedQuant:
    """One int8 conversion per activation: the sites that read the same tensor (`q, k, v`; `gate, up`) share one
    static scale and one stochastic rounding, as one masked truncation of one shared value would give them. The
    cached input is held by reference, so `is` cannot match a different tensor at a reused address."""

    def __init__(self, s_x, rot, gen, ctr):
        self.s_x, self.rot, self.gen, self.ctr = s_x, rot, gen, ctr
        self.last_x, self.last_q = None, None

    def quantize(self, x, rotate):
        if x is self.last_x:
            return self.last_q
        xin = x.float()
        if rotate:
            xin = self.rot.apply(xin)
        v = xin.reshape(-1, xin.shape[-1]) / self.s_x
        q = torch.floor(v + torch.rand(v.shape, generator=self.gen))
        self.ctr.elements += q.numel()
        self.ctr.clamped += int(((q > 127) | (q < -128)).sum())
        self.last_x, self.last_q = x, q.clamp(-128, 127)
        return self.last_q


class QLinear(nn.Module):
    def __init__(self, lin, cfg, rot, shared, gen, ctr):
        super().__init__()
        w = lin.weight.detach().float()
        self.n, self.k = w.shape
        self.cfg, self.rotation, self.gen, self.ctr = cfg, rot, gen, ctr
        self.bias = None if lin.bias is None else lin.bias.detach().float()
        if cfg.rot:
            w = rot.apply(w)
        self.shared = shared
        if cfg.w8:
            wq, self.s_w = quant_w8(w)
            self.wq_t = wq.t().contiguous()
            del wq
            self.w = None
        elif cfg.rot:
            self.w = w
        else:
            # The checkpoint's own storage (bf16 for the models measured), upcast exactly per call: the f32 reference
            # without a second f32 copy of every weight.
            self.w = lin.weight.detach()

    def int_product(self, x):
        """`(q W_q^T as integer-valued f64, per-column scale)` for the raw input `x` (rotated and quantized by the
        site group's shared conversion)."""
        q = self.shared.quantize(x, self.cfg.rot)
        return exact_int8_mm(q, self.wq_t), (self.shared.s_x * self.s_w), x.shape

    def forward(self, x):
        if self.cfg.a8 is not None:
            yi, sc, shp = self.int_product(x)
            y = (yi * sc.double()).float().reshape(*shp[:-1], self.n)
            if self.bias is not None:
                y = y + self.bias
            return y.to(x.dtype)
        xin = x.float()
        if self.cfg.rot:
            xin = self.rotation.apply(xin)
        if self.cfg.w8:
            y = (xin @ self.wq_t.float()) * self.s_w
        else:
            y = xin @ self.w.float().t()
        if self.bias is not None:
            y = y + self.bias
        return y.to(x.dtype)


def lut_exponent(l1):
    """Per column, the largest integer `c` with `128 ||Wq[j]||_1 2^c < 2^30`."""
    c = torch.floor(torch.log2((2.0**30) / (X_ABS_MAX * l1.double().clamp(min=1))))
    return torch.where(X_ABS_MAX * l1.double() * torch.pow(2.0, c) >= 2.0**30, c - 1, c)


def lut_silu(g_int, col_scale, l1, omax, s_s, gen, ctr, u=None):
    """The wrap-free 2,049-bucket SiLU table on the exact integer gate `g_int` (`M x N`, integer-valued f64). `u`
    (uniform in `[0, 1)`, the mask's low bits over `2^20`) is drawn from `gen` unless given."""
    c = lut_exponent(l1)
    v = g_int.double() * torch.pow(2.0, c - 20) + 1024.0
    if u is None:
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
        self.l1 = self.gate.wq_t.abs().sum(dim=0, dtype=torch.int64)
        self.omax, self.s_s, self.gen, self.ctr = omax, s_s, gen, ctr

    def forward(self, x):
        g = self.gate
        gi, sc, shp = g.int_product(x)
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


def site_groups(model, sites, row):
    """`site -> leader`: sites whose input is the same tensor object in one forward (references held for that
    forward, so object identity is not confused by address reuse)."""
    seen = []
    hooks = []

    def pre(key):
        def f(mod, args):
            seen.append((key, args[0]))
        return f

    for key, layer, name, mod in sites:
        hooks.append(mod.register_forward_pre_hook(pre(key)))
    with torch.no_grad():
        model(row[None, :])
    for h in hooks:
        h.remove()
    leader = {}
    for i, (key, x) in enumerate(seen):
        if key in leader:
            continue
        leader[key] = key
        for key2, x2 in seen[i + 1:]:
            if x2 is x and key2 not in leader:
                leader[key2] = key
    assert set(leader) == {k for k, *_ in sites}, "a site was not reached by the forward"
    # The groups the dark path needs: an activation read by several projections is one conversion. A view or a copy
    # in the model's forward would split them silently, so the known readers are checked by name.
    readers = {"k_proj": "q_proj", "v_proj": "q_proj", "up_proj": "gate_proj",
               "in_proj_z": "in_proj_qkv", "in_proj_a": "in_proj_qkv", "in_proj_b": "in_proj_qkv"}
    for key in leader:
        head, _, last = key.rpartition(".")
        if last in readers and f"{head}.{readers[last]}" in leader:
            assert leader[key] == leader[f"{head}.{readers[last]}"], f"{key} does not share its input conversion"
    return leader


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
        q = torch.floor(v + torch.rand(v.shape, generator=gen)).clamp(-128, 127)
        e = float(((q * s - samples) ** 2).mean())
        if best is None or e < best[0]:
            best = (e, s, r)
    return best[1], best[2]


def install(model, cfg, sites, stats, leader, silu_max, rot, seed, ctr):
    gen = torch.Generator().manual_seed(seed)
    originals = {}
    scales = {}
    shared = {}
    sgen = torch.Generator().manual_seed(seed + 1)
    for key, layer, name, mod in sites:
        lead = leader[key] if leader is not None else key
        if cfg.a8 is not None and lead not in shared:
            st = stats[lead]
            amax = st.amax[cfg.rot]
            if cfg.a8 == "max":
                s_x, ratio = amax / 127.0, 1.0
            else:
                s_x, ratio = mse_scale(torch.cat(st.samples[cfg.rot]), amax, sgen)
            scales[lead] = {"s_x": s_x, "clip_ratio": ratio, "amax": amax}
            shared[lead] = SharedQuant(s_x, rot, gen, ctr)
        originals[key] = (layer, name, mod)
        set_sub(layer, name, QLinear(mod, cfg, rot, shared.get(lead), gen, ctr))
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


W16_LIM = 32512  # 127 (255^2 - 1) / 254: the two-plane range of `lpn_digits`


def lpn_plane_report(sites, rot):
    """`128 max_j ||Wq[j]||_1` of the weight each config delegates (plain and rotated `W R`), against `M31 / 2`:
    int8, 16-bit as one plane, and 16-bit as the two base-255 digit planes of `lpn_digits` (each plane checked)."""
    rows = []
    for key, layer, name, mod in sites:
        r = {"site": key, "k": mod.in_features, "n": mod.out_features}
        for tag, w in (("plain", mod.weight.detach().float()), ("rot", rot.apply(mod.weight.detach().float()))):
            q8, _ = quant_w8(w)
            b8 = X_ABS_MAX * int(q8.abs().sum(dim=1, dtype=torch.int64).max())
            s16 = w.abs().amax(dim=1).clamp(min=1e-12) / W16_LIM
            q16 = torch.clamp(torch.round(w / s16[:, None]), -W16_LIM, W16_LIM).to(torch.int64)
            b16 = X_ABS_MAX * int(q16.abs().sum(dim=1).max())
            d0 = torch.remainder(q16, 255)
            d0 = torch.where(d0 > 127, d0 - 255, d0)
            d1 = (q16 - d0) // 255
            assert int(d1.abs().max()) <= 127 and torch.equal(d0 + 255 * d1, q16)
            bd = X_ABS_MAX * max(int(d0.abs().sum(dim=1).max()), int(d1.abs().sum(dim=1).max()))
            r[f"bound_w8_{tag}"], r[f"fits_m31_w8_{tag}"] = b8, 2 * b8 < M31
            r[f"bound_w16_{tag}"], r[f"fits_m31_w16_{tag}"] = b16, 2 * b16 < M31
            r[f"bound_w16_digits2_{tag}"], r[f"fits_m31_w16_digits2_{tag}"] = bd, 2 * bd < M31
        rows.append(r)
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
    magnitudes (inputs `-128` or `127`, weights `+-127`, `K` past one chunk)."""
    g = torch.Generator().manual_seed(5)
    rot = Rotation(3)
    for k in (1024, 3584, 4096, 14336):
        x = torch.randn(4, k, generator=g, dtype=torch.float64)
        w = torch.randn(8, k, generator=g, dtype=torch.float64)
        y0 = x @ w.t()
        y1 = rot.apply(x) @ rot.apply(w).t()
        assert float((y0 - y1).abs().max()) < 1e-9 * k, f"rotation changed the product at K={k}"
    k = 3 * EXACT_CHUNK + 17
    q = (torch.randint(0, 2, (16, k), generator=g) * 255 - 128).float()
    w = (torch.randint(0, 2, (k, 24), generator=g) * 254 - 127).to(torch.int8)
    exact = q.long() @ w.long()
    assert torch.equal(exact_int8_mm(q, w).long(), exact), "exact_int8_mm is not exact"
    # The table's index stays in [0, 2048] at the extreme gates g = +-128 ||Wq[j]||_1 with u -> 1, for L1 norms
    # across magnitudes (a power of two among them, where `c` needs the strict-inequality fix-up).
    l1 = torch.tensor([1, 127, 1000, 2**13, 2**13 + 1, 127 * 4096, 2**20, 127 * 17408], dtype=torch.int64)
    g = torch.stack([X_ABS_MAX * l1, -X_ABS_MAX * l1]).double()
    ctr = Counters()
    lut_silu(g, torch.ones(l1.numel(), dtype=torch.float64), l1, 63, 1.0, torch.Generator().manual_seed(1), ctr)
    # `lut_exponent` against an integer search (the loop of `nonlinear_falsifiers.rs`).
    for j, n1 in enumerate(l1.tolist()):
        c = 30
        while X_ABS_MAX * n1 * 2.0**c >= 2**30:
            c -= 1
        assert int(lut_exponent(l1)[j]) == c, f"lut_exponent wrong at l1 = {n1}"
    # `lut_silu`'s outputs against an integer oracle of the gate for columns with `c >= 0`: `g' = g 2^c + 2^30`, index
    # `(g' + r) >> 20` with mask low bits `r = u 2^20`, entry `silu((idx - 1024) 2^(20 - c) s)` rounded to the output
    # grid. Gates sit on and next to bucket edges, and `r` on both sides of the carry.
    l1s = torch.tensor([1000, 4097, 8191], dtype=torch.int64)
    cs = [int(v) for v in lut_exponent(l1s).tolist()]
    assert all(c >= 0 for c in cs)
    # Buckets 0.01 wide in gate units and a fine unclamped output grid, so neighbouring buckets give different
    # outputs and an index off by one is visible.
    scale = torch.tensor([0.01 / 2.0 ** (20 - c) for c in cs], dtype=torch.float64)
    rows_g, rows_r = [], []
    for edge in (-700, -3, 0, 1, 5, 700):
        for off_r in ((0, 0), (1, 2**20 - 1), (-1, 1), (0, 2**20 - 1)):
            gr, rr = [], []
            for j, c in enumerate(cs):
                gp = (edge * 2**20 + off_r[0]) + 2**30  # g' near the bucket edge `edge + 1024`
                gr.append((gp - 2**30) // 2**c)  # an integer gate whose g' is at most 2^c below
                rr.append(off_r[1])
            rows_g.append(gr)
            rows_r.append(rr)
    g = torch.tensor(rows_g, dtype=torch.float64)
    r = torch.tensor(rows_r, dtype=torch.float64)
    s_s, omax = 1e-5, 10**7
    got = lut_silu(g, scale, l1s, omax, s_s, None, Counters(), u=r / 2**20)
    for i in range(g.shape[0]):
        for j, c in enumerate(cs):
            gp = int(g[i, j]) * 2**c + 2**30
            idx = (gp + int(r[i, j])) >> 20
            assert 0 <= idx <= 2048
            entry = F.silu(torch.tensor((idx - 1024) * 2.0 ** (20 - c) * float(scale[j]), dtype=torch.float32))
            want = float(torch.round(entry / s_s).clamp(-omax, omax) * s_s)
            assert abs(float(got[i, j]) - want) <= 1e-9 * max(1.0, abs(want)), f"lut_silu differs at {i},{j}"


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
    model = AutoModelForCausalLM.from_pretrained(a.model, dtype="auto")
    model.eval()
    ckpt_dtype = str(next(model.parameters()).dtype)
    print(f"loaded {a.model} ({type(model).__name__}, {ckpt_dtype}) in {time.time() - t0:.1f}s", flush=True)
    # Everything but the decoder linears in f32 now; those stay in checkpoint storage and every `QLinear` computes in
    # f32 from them (the reference included), so the model is evaluated in f32 throughout.
    sites = linear_sites(model)
    lin_ids = {id(m) for *_, m in sites}
    for mod in model.modules():
        if id(mod) in lin_ids:
            continue
        for p in mod.parameters(recurse=False):
            p.data = p.data.float()
        for b in mod.buffers(recurse=False):
            if b.is_floating_point():
                b.data = b.data.float()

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

    print(f"{len(sites)} linear sites in {len(decoder_layers(model))} layers", flush=True)
    rot = Rotation(a.seed)
    # Calibration runs the reference (`ref` QLinears installed), hooks on the installed modules.
    originals, _, _ = install(model, CONFIGS["ref"], sites, None, None, None, rot, a.seed, Counters())
    live = [(key, layer, name, get_sub(layer, name)) for key, layer, name, _ in sites]
    leader = site_groups(model, live, calib[0])
    out_groups = sorted({v for v in leader.values()})
    print(f"{len(out_groups)} shared activation conversions for {len(sites)} sites", flush=True)
    t0 = time.time()
    stats, silu_max = calibrate(model, live, calib, rot, a.samples_per_call, a.seed)
    uninstall(model, originals, {})
    del live
    print(f"calibrated on {calib.numel()} tokens in {time.time() - t0:.1f}s", flush=True)
    out = {"model": a.model, "checkpoint_dtype": ckpt_dtype, "window": a.window, "calib_tokens": calib.numel(), "eval_windows": a.eval_windows,
           "seed": a.seed, "torch": torch.__version__, "sites": len(sites), "activation_conversions": len(out_groups),
           "hadamard_blocks": {str(k): block_size(k) for k in sorted({m.in_features for _, _, _, m in sites})},
           "outlier_ratio_amax_over_rms": {}, "configs": []}
    for key in [s[0] for s in sites][:: max(1, len(sites) // 12)]:
        st = stats[key]
        r = {}
        for b in (False, True):
            smp = torch.cat(st.samples[b])
            r["rot" if b else "plain"] = st.amax[b] / float(smp.pow(2).mean().sqrt())
        out["outlier_ratio_amax_over_rms"][key] = r
    out["lpn_planes"] = lpn_plane_report(sites, rot)
    for tag in ("plain", "rot"):
        fit = {c: sum(r[f"fits_m31_{c}_{tag}"] for r in out["lpn_planes"]) for c in ("w8", "w16", "w16_digits2")}
        worst = max(math.log2(r[f"bound_w8_{tag}"]) for r in out["lpn_planes"])
        print(f"lpn M31 ({tag}): int8 fits {fit['w8']}/{len(sites)} (worst 2^{worst:.2f}), 16-bit one plane "
              f"{fit['w16']}/{len(sites)}, 16-bit two digit planes {fit['w16_digits2']}/{len(sites)}", flush=True)

    ref_top1, ref_gens = None, None
    names = a.configs.split(",")
    assert names[0] == "ref", "the first config must be ref"
    for name in names:
        cfg = CONFIGS[name]
        ctr = Counters()
        originals, mlps, scales = install(model, cfg, sites, stats, leader, silu_max, rot, a.seed + 7, ctr)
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
