"""Feasibility run for distilling a pretrained LM into polynomial, norm-free blocks.

Teacher: SmolLM2-135M (Llama architecture, 30 layers, d = 576). A contiguous range of
teacher blocks is replaced by student blocks. Each student block is trained on the
teacher's own input to that block, to match the teacher's output of that block
(MOHAWK stage 2 / RADLADS step 1: hidden-state alignment). The students are then
spliced into the teacher together and the whole model is evaluated, so errors compound.
An optional joint stage trains the spliced students on the teacher's logits (KL).

Student variants, each one change on top of the previous, so a loss can be attributed:
  bilin    : SwiGLU -> bilinear GLU (no SiLU); RMSNorm and softmax attention kept
  static   : bilin + every RMSNorm replaced by a public per-channel scale
             (1 / mean RMS of the block input, with a separate constant for position 0)
  poly     : static + softmax attention replaced by fixed-decay polynomial attention,
             w_ni = g_h^(n-i) (c0 + c1 s + c2 s^2) / Z_n with s = q_n.k_i / sqrt(d)
             and Z_n = sum_{i<=n} g_h^(n-i), a public constant. The whole block is a
             polynomial in its input (degree 2 MLP, degree 5 attention), with no division
             by data and no comparison.
  Norm and attention replacements are reached by a curriculum: the block computes
  (1 - lam) * original + lam * replacement, lam rising 0 -> 1 over the first half of the
  alignment steps. Every evaluation runs at lam = 1: it is set before evaluating.
  static_tok, poly_tok : static / poly whose scale for an <|endoftext|> after position 0
             is its own measured constant, selected by the token id (a public-table
             lookup by the secret token, like the embedding)
  loop     : one poly block, weight-tied, applied k times to replace k teacher blocks,
             with the range's input re-injected each step: h <- f(h) + a_t * x0.

References printed with every run:
  teacher  : the unmodified model
  skip     : the replaced blocks deleted (residual passes through). A student that does
             not beat this has learned nothing useful.

The Llama forward is implemented here and checked against transformers' logits before
anything is trained; a mismatch aborts the run.
"""

import argparse
import glob
import json
import math
import os
import time

import numpy as np
import pyarrow.parquet as pq
import torch
import torch.nn as nn
import torch.nn.functional as F

HF = os.path.expanduser("~/.cache/huggingface/hub")


def snapshot(repo):
    d = glob.glob(f"{HF}/models--{repo.replace('/', '--')}/snapshots/*")
    if len(d) != 1:
        raise SystemExit(f"model {repo}: expected exactly one local snapshot, found {len(d)}")
    return d[0]


# ---------------------------------------------------------------- teacher

class Teacher:
    def __init__(self, repo, device):
        from safetensors.torch import load_file
        snap = snapshot(repo)
        self.cfg = json.load(open(f"{snap}/config.json"))
        w = {}
        for f in sorted(glob.glob(f"{snap}/*.safetensors")):
            w.update(load_file(f))
        self.w = {k: v.float().to(device) for k, v in w.items()}
        c = self.cfg
        self.L = c["num_hidden_layers"]
        self.d = c["hidden_size"]
        self.nh = c["num_attention_heads"]
        self.nkv = c["num_key_value_heads"]
        self.hd = self.d // self.nh
        self.eps = c["rms_norm_eps"]
        self.theta = c.get("rope_theta", 10000.0)
        self.device = device
        if "lm_head.weight" not in self.w:
            self.w["lm_head.weight"] = self.w["model.embed_tokens.weight"]

    def lw(self, i, name):
        return self.w[f"model.layers.{i}.{name}"]

    def rope(self, T):
        inv = 1.0 / (self.theta ** (torch.arange(0, self.hd, 2, device=self.device).float() / self.hd))
        t = torch.arange(T, device=self.device).float()
        f = torch.outer(t, inv)
        emb = torch.cat([f, f], dim=-1)
        return emb.cos(), emb.sin()

    def embed(self, ids):
        return F.embedding(ids, self.w["model.embed_tokens.weight"])

    def head(self, h):
        h = rms(h, self.w["model.norm.weight"], self.eps)
        return h @ self.w["lm_head.weight"].T

    def block(self, i, h, cs):
        a = rms(h, self.lw(i, "input_layernorm.weight"), self.eps)
        h = h + softmax_attn(a, self.lw(i, "self_attn.q_proj.weight"), self.lw(i, "self_attn.k_proj.weight"),
                             self.lw(i, "self_attn.v_proj.weight"), self.lw(i, "self_attn.o_proj.weight"),
                             self.nh, self.nkv, cs)
        m = rms(h, self.lw(i, "post_attention_layernorm.weight"), self.eps)
        g = m @ self.lw(i, "mlp.gate_proj.weight").T
        u = m @ self.lw(i, "mlp.up_proj.weight").T
        return h + (F.silu(g) * u) @ self.lw(i, "mlp.down_proj.weight").T


def rms(x, w, eps):
    return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + eps) * w


def rot_half(x):
    a, b = x.chunk(2, dim=-1)
    return torch.cat([-b, a], dim=-1)


def qkv(a, wq, wk, wv, nh, nkv, cs):
    B, T, _ = a.shape
    hd = wq.shape[0] // nh
    q = (a @ wq.T).view(B, T, nh, hd).transpose(1, 2)
    k = (a @ wk.T).view(B, T, nkv, hd).transpose(1, 2)
    v = (a @ wv.T).view(B, T, nkv, hd).transpose(1, 2)
    cos, sin = cs
    cos, sin = cos[:T], sin[:T]
    q = q * cos + rot_half(q) * sin
    k = k * cos + rot_half(k) * sin
    rep = nh // nkv
    k = k.repeat_interleave(rep, dim=1)
    v = v.repeat_interleave(rep, dim=1)
    return q, k, v


def softmax_attn(a, wq, wk, wv, wo, nh, nkv, cs):
    B, T, D = a.shape
    q, k, v = qkv(a, wq, wk, wv, nh, nkv, cs)
    o = F.scaled_dot_product_attention(q, k, v, is_causal=True)
    return o.transpose(1, 2).reshape(B, T, -1) @ wo.T


# ---------------------------------------------------------------- students

class Student(nn.Module):
    """One block initialised from teacher block `i`."""

    def __init__(self, t: Teacher, i, kind, sigma=None):
        super().__init__()
        self.t, self.kind = t, kind
        P = lambda name: nn.Parameter(t.lw(i, name).clone())
        self.wq, self.wk = P("self_attn.q_proj.weight"), P("self_attn.k_proj.weight")
        self.wv, self.wo = P("self_attn.v_proj.weight"), P("self_attn.o_proj.weight")
        self.wg, self.wu = P("mlp.gate_proj.weight"), P("mlp.up_proj.weight")
        self.wd = P("mlp.down_proj.weight")
        self.n1, self.n2 = P("input_layernorm.weight"), P("post_attention_layernorm.weight")
        self.static = kind in ("static", "poly", "loop", "static_tok", "poly_tok")
        self.poly = kind in ("poly", "loop", "poly_tok")
        # _tok: the scale of an <|endoftext|> token after position 0 is its own constant,
        # selected by the token id. Under 3PC or FHE that is a lookup of a public table by
        # the secret token, the same lookup the embedding already is, plus one product.
        self.tok = kind.endswith("_tok")
        self.ids = None
        if self.static:
            # public scale: gamma / sigma, sigma measured on the teacher's own activations,
            # one constant for position 0, one for the rest, and (for _tok) one for EOT
            (s1_0, s1, s1_e), (s2_0, s2, s2_e) = sigma
            self.register_buffer("inv1", torch.tensor([1 / s1_0, 1 / s1, 1 / s1_e]))
            self.register_buffer("inv2", torch.tensor([1 / s2_0, 1 / s2, 1 / s2_e]))
        if not hasattr(self, "lam"):
            self.register_buffer("lam", torch.tensor(1.0))
        if self.poly:
            nh = t.nh
            self.decay_logit = nn.Parameter(torch.full((nh,), 3.0))  # g = sigmoid(3) = 0.95
            self.c = nn.Parameter(torch.tensor([1.0, 0.1, 0.0]).repeat(nh, 1))
        # curriculum weight; evaluation always runs at 1 (the polynomial block itself)
        # bilinear GLU: the SiLU gate is replaced by the identity. silu(g) ~ g/2 near 0,
        # so the down projection is halved at initialisation to keep the scale.
        with torch.no_grad():
            self.wd.mul_(0.5)

    def norm(self, x, w, which):
        if not self.static:
            return rms(x, w, self.t.eps)
        inv = self.inv1 if which == 1 else self.inv2
        T = x.shape[1]
        s = torch.full((T,), float(inv[1]), device=x.device)
        s[0] = inv[0]
        s = s[None, :, None]
        if self.tok:
            if self.ids is None or self.ids.shape[:2] != x.shape[:2]:
                raise RuntimeError("token-scaled norm called without this batch's token ids")
            eot = (self.ids == EOT) & (torch.arange(T, device=x.device) > 0)[None]
            s = torch.where(eot[:, :, None], inv[2], s)
        lam = float(self.lam)
        if lam < 1.0:  # curriculum: data-dependent RMS -> public scale
            s = (1 - lam) * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + self.t.eps) + lam * s
        return x * s * w

    def attn(self, a, cs):
        if not self.poly:
            return softmax_attn(a, self.wq, self.wk, self.wv, self.wo, self.t.nh, self.t.nkv, cs)
        lam = float(self.lam)
        if lam < 1.0:  # curriculum: softmax -> polynomial attention
            return ((1 - lam) * softmax_attn(a, self.wq, self.wk, self.wv, self.wo, self.t.nh, self.t.nkv, cs)
                    + lam * self.poly_attn(a, cs))
        return self.poly_attn(a, cs)

    def poly_attn(self, a, cs):
        B, T, _ = a.shape
        q, k, v = qkv(a, self.wq, self.wk, self.wv, self.t.nh, self.t.nkv, cs)
        s = (q @ k.transpose(-1, -2)) / math.sqrt(q.shape[-1])  # B H T T
        c = self.c[None, :, :, None, None]
        p = c[:, :, 0] + c[:, :, 1] * s + c[:, :, 2] * s * s
        g = torch.sigmoid(self.decay_logit)  # H
        idx = torch.arange(T, device=a.device)
        dist = (idx[:, None] - idx[None, :]).float()
        causal = dist >= 0
        lg = torch.log(g)[:, None, None] * dist.clamp(min=0)[None]  # H T T
        dec = torch.where(causal[None], lg.exp(), torch.zeros_like(lg))
        Z = dec.sum(-1, keepdim=True)  # public: depends on g and position only
        w = p * (dec / Z)[None]
        o = w @ v
        return o.transpose(1, 2).reshape(B, T, -1) @ self.wo.T

    def forward(self, h, cs):
        h = h + self.attn(self.norm(h, self.n1, 1), cs)
        m = self.norm(h, self.n2, 2)
        g = m @ self.wg.T
        u = m @ self.wu.T
        self.last_mid = (g * u).detach()
        return h + (g * u) @ self.wd.T


class Looped(nn.Module):
    def __init__(self, core: Student, k):
        super().__init__()
        self.core, self.k = core, k
        self.alpha = nn.Parameter(torch.zeros(k))

    def forward(self, h, cs):
        x0 = h
        for t in range(self.k):
            h = self.core(h, cs) + self.alpha[t] * x0
        return h


# ---------------------------------------------------------------- data

def load_tokens(tok, split, max_chars):
    root = glob.glob(f"{HF}/datasets--Salesforce--wikitext/snapshots/*")[0]
    if split == "train":
        files = sorted(glob.glob(f"{root}/wikitext-103-raw-v1/train-*.parquet"))
    else:
        files = [f"{root}/wikitext-2-raw-v1/test-00000-of-00001.parquet"]
    text, n = [], 0
    for f in files:
        for s in pq.read_table(f).column("text").to_pylist():
            text.append(s)
            n += len(s)
            if n >= max_chars:
                break
        if n >= max_chars:
            break
    ids = tok("".join(text), return_tensors=None)["input_ids"]
    return torch.tensor(ids, dtype=torch.long)


EOT = 0  # SmolLM2's <|endoftext|>, also its BOS


def batches(ids, B, T, gen, bos=False, eot_rate=0.0):
    """Random training windows. With `bos`, every window starts with BOS, as inference
    does. With `eot_rate`, that fraction of windows gets one <|endoftext|> at a random
    position, as packed multi-document text has."""
    n = (len(ids) - 1) // T
    while True:
        j = torch.randint(0, n, (B,), generator=gen)
        xs = []
        for x in j.tolist():
            w = ids[x * T:(x + 1) * T].clone()
            if bos:
                w = torch.cat([torch.tensor([EOT]), w[:-1]])
            if eot_rate > 0 and torch.rand(1, generator=gen).item() < eot_rate:
                w[int(torch.randint(16, T - 16, (1,), generator=gen))] = EOT
            xs.append(w)
        yield torch.stack(xs)


def window(ids, j, T, bos, eot_at=None):
    """Test window j as T + 1 tokens (inputs and next-token targets)."""
    w = ids[j * T:(j + 1) * T + 1].clone()
    if bos:
        w = torch.cat([torch.tensor([EOT]), w[:-1]])
    if eot_at is not None:
        w[eot_at] = EOT
    return w


# ---------------------------------------------------------------- forward with replacements

def set_ids(repl, ids):
    """Give every student block the token ids of the batch it is about to see."""
    for m in (repl if isinstance(repl, (list, nn.ModuleList)) else [repl]):
        for sub in m.modules():
            if isinstance(sub, Student):
                sub.ids = ids


def run(t: Teacher, ids, cs, lo, hi, repl=None, capture=None):
    """Teacher forward; blocks lo..hi-1 replaced by `repl` (a list of modules, or one module
    for the whole range, or 'skip')."""
    if repl is not None and not isinstance(repl, str):
        set_ids(repl, ids)
    h = t.embed(ids)
    i = 0
    while i < t.L:
        if capture is not None:
            capture[i] = h
        if lo <= i < hi and repl is not None:
            if repl == "skip":
                i = hi
                continue
            if isinstance(repl, list):
                h = repl[i - lo](h, cs)
            else:
                h = repl(h, cs)
                i = hi
                continue
        else:
            h = t.block(i, h, cs)
        i += 1
    if capture is not None:
        capture[t.L] = h
    return t.head(h)


@torch.no_grad()
def resid_rms(t, x, cs, lo):
    h = t.embed(x)
    for i in range(lo):
        h = t.block(i, h, cs)
    return h.pow(2).mean(-1).sqrt()


@torch.no_grad()
def find_sink_windows(t, ids, cs, lo, T, want, bos, factor=20.0):
    """Test windows with a massive-activation token after position 0: a residual RMS at the
    input of block `lo` above `factor` times the window median, which the public
    per-position scale (position 0 special-cased) cannot anticipate.

    Without BOS these are the windows the model itself puts a sink at position 1 in (in
    SmolLM2 at T = 512, on some tokens only: a digit after a digit, for one). With BOS
    there are none of those; instead each window gets one <|endoftext|> at a position
    that depends on the window, as a document separator in private multi-document input
    would, and the window is kept only if that position is measured to be a sink.
    Returns (windows, sink positions)."""
    wins, where = [], []
    n = (len(ids) - 1) // T
    for j in range(n):
        eot_at = (100 + 37 * j) % 300 + 100 if bos else None
        w = window(ids, j, T, bos, eot_at)
        r = resid_rms(t, w[:-1][None].to(t.device), cs, lo)[0, 1:]
        hit = (r > factor * r.median()).nonzero().flatten().add(1).tolist()
        if hit and (eot_at is None or eot_at in hit):
            wins.append(w)
            where.append(hit)
        if len(wins) >= want:
            break
    if not wins:
        raise SystemExit("no sink windows found: the stress evaluation would be empty")
    return wins, where


@torch.no_grad()
def evaluate(t, cs, lo, hi, repl, wins):
    nll, kl, ntok = 0.0, 0.0, 0
    for w in wins:
        x = w.to(t.device)
        inp, tgt = x[:-1][None], x[1:][None]
        lp = run(t, inp, cs, lo, hi, repl).log_softmax(-1)
        tl = run(t, inp, cs, lo, hi, None).log_softmax(-1)
        nll += F.nll_loss(lp[0], tgt[0], reduction="sum").item()
        kl += (tl.exp() * (tl - lp)).sum().item()
        ntok += tgt.numel()
    return math.exp(nll / ntok), kl / ntok


@torch.no_grad()
def measure_sigma(t, train_ids, cs, lo, hi, T, device, bos):
    """Mean RMS of each norm's input over 8 training windows: at position 0, at the other
    positions, and at an <|endoftext|> placed at position T // 2 (for the _tok norms)."""
    def rms_pair(ids, i, cap):
        h = cap[i]
        r1 = h.pow(2).mean(-1).sqrt()
        a = rms(h, t.lw(i, "input_layernorm.weight"), t.eps)
        h2 = h + softmax_attn(a, t.lw(i, "self_attn.q_proj.weight"), t.lw(i, "self_attn.k_proj.weight"),
                              t.lw(i, "self_attn.v_proj.weight"), t.lw(i, "self_attn.o_proj.weight"),
                              t.nh, t.nkv, cs)
        return r1, h2.pow(2).mean(-1).sqrt()

    ids = torch.stack([window(train_ids, j, T, bos)[:-1] for j in range(8)]).to(device)
    ide = ids.clone()
    ide[:, T // 2] = EOT
    cap, cape = {}, {}
    run(t, ids, cs, 0, 0, None, capture=cap)
    run(t, ide, cs, 0, 0, None, capture=cape)
    out = {}
    for i in range(lo, hi):
        r1, r2 = rms_pair(ids, i, cap)
        e1, e2 = rms_pair(ide, i, cape)
        out[i] = ((r1[:, 0].mean().item(), r1[:, 1:].mean().item(), e1[:, T // 2].mean().item()),
                  (r2[:, 0].mean().item(), r2[:, 1:].mean().item(), e2[:, T // 2].mean().item()))
    return out


@torch.no_grad()
def window_kls(t, ids, cs, lo, hi, repl, T, bos):
    """KL(teacher || model) for every non-overlapping length-T test window, one value per
    window. The mean over a few windows hides a tail; this does not."""
    out = []
    for j in range((len(ids) - 1) // T):
        x = window(ids, j, T, bos)[:-1][None].to(t.device)
        tl = run(t, x, cs, lo, hi, None).log_softmax(-1)
        sl = run(t, x, cs, lo, hi, repl).log_softmax(-1)
        out.append((tl.exp() * (tl - sl)).sum(-1).mean().item())
    return torch.tensor(out)


def tail(k, ref):
    return {"windows": len(k), "mean": k.mean().item(), "p99": k.quantile(0.99).item(), "max": k.max().item(),
            "argmax_window": int(k.argmax()), "worse_than_skip": int((k > ref).sum()) if ref is not None else None}


def rel_err(y, z):
    return ((y - z).pow(2).sum() / z.pow(2).sum()).item()


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--teacher", default="HuggingFaceTB/SmolLM2-135M")
    ap.add_argument("--lo", type=int, default=12)
    ap.add_argument("--hi", type=int, default=16)
    ap.add_argument("--kinds", default="bilin,static,poly,loop")
    ap.add_argument("--steps", type=int, default=600, help="hidden-state alignment steps per variant")
    ap.add_argument("--kl-steps", type=int, default=300, help="joint KL steps after splicing")
    ap.add_argument("--B", type=int, default=8)
    ap.add_argument("--T", type=int, default=512)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--anneal", type=float, default=0.5, help="fraction of alignment steps over which RMSNorm/softmax are blended out")
    ap.add_argument("--eval-seqs", type=int, default=24)
    ap.add_argument("--sink-seqs", type=int, default=8)
    ap.add_argument("--tail", action="store_true", help="per-window KL over every test window")
    ap.add_argument("--bos", action="store_true", help="every training and test window starts with BOS")
    ap.add_argument("--eot-rate", type=float, default=0.0,
                    help="fraction of training windows given one <|endoftext|> at a random position")
    ap.add_argument("--save", default="", help="prefix for saving each variant's student weights")
    ap.add_argument("--train-chars", type=int, default=40_000_000)
    ap.add_argument("--device", default="mps" if torch.backends.mps.is_available() else "cpu")
    ap.add_argument("--out", default="distill_feasibility.json")
    ap.add_argument("--skip-hf-check", action="store_true")
    args = ap.parse_args()
    if not 0.0 < args.anneal <= 0.9:
        raise SystemExit("--anneal must be in (0, 0.9]: some alignment steps must train the pure replacement")
    torch.manual_seed(0)
    dev = args.device
    from transformers import AutoTokenizer
    tok = AutoTokenizer.from_pretrained(snapshot(args.teacher))
    t = Teacher(args.teacher, dev)
    cs = t.rope(args.T)

    if not args.skip_hf_check:
        from transformers import AutoModelForCausalLM
        hf = AutoModelForCausalLM.from_pretrained(snapshot(args.teacher), torch_dtype=torch.float32)
        # a full-length window, so that RoPE is checked at every position used later
        x = load_tokens(tok, "test", 10**9)[: args.T][None]
        with torch.no_grad():
            ref = hf(x).logits[0]
            ours = run(t, x.to(dev), t.rope(x.shape[1]), 0, 0, None)[0].cpu()
        diff = (ref - ours).abs().max().item()
        print(f"hf check: max |logit diff| = {diff:.2e} (logit scale {ref.abs().max().item():.1f})")
        if diff > 1e-2:
            raise SystemExit("own Llama forward disagrees with transformers; aborting")
        del hf

    t0 = time.time()
    train_ids = load_tokens(tok, "train", args.train_chars)
    test_ids = load_tokens(tok, "test", 10**9)
    print(f"train tokens {len(train_ids):,}, test tokens {len(test_ids):,}, tokenised in {time.time()-t0:.0f}s")
    lo, hi = args.lo, args.hi
    k = hi - lo
    sig = measure_sigma(t, train_ids, cs, lo, hi, args.T, dev, args.bos)
    res = {"teacher": args.teacher, "range": [lo, hi], "args": vars(args), "sigma": sig, "variants": {}}
    plain = [window(test_ids, j, args.T, args.bos) for j in range(args.eval_seqs)]
    sinks, sink_pos = find_sink_windows(t, test_ids, cs, lo, args.T, args.sink_seqs, args.bos)
    print(f"{len(sinks)} test windows with a massive-activation token after position 0, at positions {sink_pos}")
    res["sink_positions"] = sink_pos

    def ev(repl):
        p, k_ = evaluate(t, cs, lo, hi, repl, plain)
        sp, sk = evaluate(t, cs, lo, hi, repl, sinks)
        return {"ppl": p, "kl": k_, "sink_ppl": sp, "sink_kl": sk}

    def show(label, r):
        print(f"{label:24s} ppl {r['ppl']:9.3f}  kl {r['kl']:.4f} | sink windows ppl {r['sink_ppl']:9.3f}  kl {r['sink_kl']:.4f}", flush=True)

    for name, repl in (("teacher", None), ("skip", "skip")):
        res[name] = ev(repl)
        show(name, res[name])
    skip_k = window_kls(t, test_ids, cs, lo, hi, "skip", args.T, args.bos) if args.tail else None
    if skip_k is not None:
        res["skip"]["tail"] = tail(skip_k, None)
        print("skip tail", res["skip"]["tail"], flush=True)

    gen = torch.Generator().manual_seed(1)
    for kind in args.kinds.split(","):
        t1 = time.time()
        if kind == "loop":
            repl = Looped(Student(t, lo, "poly", sig[lo]), k).to(dev)
            params = list(repl.parameters())
        else:
            repl = nn.ModuleList([Student(t, i, kind, sig[i]) for i in range(lo, hi)]).to(dev)
            params = list(repl.parameters())
        opt = torch.optim.AdamW(params, lr=args.lr, weight_decay=0.0, betas=(0.9, 0.95))
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, args.steps, eta_min=args.lr / 30)
        curve, nonfinite = [], []
        it = batches(train_ids, args.B, args.T, gen, args.bos, args.eot_rate)
        for step in range(args.steps):
            ids = next(it).to(dev)
            lam = min(1.0, step / max(1, args.anneal * args.steps))
            for m in repl.modules():
                if isinstance(m, Student) and hasattr(m, "lam"):
                    m.lam.fill_(lam)
            cap = {}
            with torch.no_grad():
                h = t.embed(ids)
                for i in range(hi):
                    cap[i] = h
                    h = t.block(i, h, cs)
                cap[hi] = h
            set_ids(repl, ids)
            if kind == "loop":
                y = repl(cap[lo], cs)
                loss = (y - cap[hi]).pow(2).sum() / (cap[hi] - cap[lo]).pow(2).sum()
                per = [loss.item()]
            else:
                # each block on the teacher's input to it (teacher-forced alignment)
                losses = [(repl[j](cap[lo + j], cs) - cap[lo + j + 1]).pow(2).sum()
                          / (cap[lo + j + 1] - cap[lo + j]).pow(2).sum() for j in range(k)]
                loss = sum(losses) / k
                per = [x.item() for x in losses]
            opt.zero_grad()
            if not torch.isfinite(loss):
                # recorded, never hidden: the count is printed and stored with the variant
                nonfinite.append(step)
                print(f"[{kind}] step {step} non-finite loss, step skipped (lam {lam:.2f})", flush=True)
                sched.step()
                continue
            loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 1.0)
            opt.step()
            sched.step()
            if step % 25 == 0 or step == args.steps - 1:
                curve.append({"step": step, "lam": lam, "tokens": (step + 1) * args.B * args.T, "loss": loss.item(), "per_block": per})
                print(f"[{kind}] step {step:4d} loss {loss.item():.4f} per-block {' '.join(f'{x:.3f}' for x in per)}"
                      f"  ({time.time()-t1:.0f}s)", flush=True)
        repl.eval()
        for m in repl.modules():
            if isinstance(m, Student) and hasattr(m, "lam"):
                m.lam.fill_(1.0)  # evaluation is of the replacement block, whatever the schedule did
        r = ev(list(repl) if kind != "loop" else repl)
        show(f"{kind} after alignment", r)
        entry = {"align_curve": curve, "after_align": r, "align_s": time.time() - t1,
                 "align_nonfinite_steps": nonfinite,
                 "params": sum(p.numel() for p in params)}
        # joint stage: the spliced students against the teacher's logits
        if args.kl_steps > 0:
            repl.train()
            opt = torch.optim.AdamW(params, lr=args.lr / 3, betas=(0.9, 0.95))
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, args.kl_steps, eta_min=args.lr / 100)
            kcurve, kl_nonfinite = [], []
            t2 = time.time()
            r = list(repl) if kind != "loop" else repl
            for step in range(args.kl_steps):
                ids = next(it).to(dev)[: max(1, args.B // 2)]
                with torch.no_grad():
                    tl = run(t, ids, cs, 0, 0, None).log_softmax(-1)
                sl = run(t, ids, cs, lo, hi, r).log_softmax(-1)
                loss = (tl.exp() * (tl - sl)).sum(-1).mean()
                opt.zero_grad()
                if not torch.isfinite(loss):
                    kl_nonfinite.append(step)
                    print(f"[{kind} kl] step {step} non-finite KL, step skipped", flush=True)
                    sched.step()
                    continue
                loss.backward()
                torch.nn.utils.clip_grad_norm_(params, 1.0)
                opt.step()
                sched.step()
                if step % 25 == 0 or step == args.kl_steps - 1:
                    kcurve.append({"step": step, "tokens": (step + 1) * ids.numel(), "kl": loss.item()})
                    print(f"[{kind} kl] step {step:4d} kl {loss.item():.4f} ({time.time()-t2:.0f}s)", flush=True)
            repl.eval()
            rk = ev(r)
            show(f"{kind} after KL", rk)
            entry.update({"kl_curve": kcurve, "after_kl": rk, "kl_s": time.time() - t2,
                          "kl_nonfinite_steps": kl_nonfinite})
        if args.tail:
            r = list(repl) if kind != "loop" else repl
            entry["tail"] = tail(window_kls(t, test_ids, cs, lo, hi, r, args.T, args.bos), skip_k)
            print(f"{kind} tail", entry["tail"], flush=True)
        if args.save:
            torch.save(repl.state_dict(), f"{args.save}_{kind}.pt")
        # absolute magnitudes of the block outputs and of the bilinear product over every
        # evaluation window (plain and sink), with the looped core run for all k steps.
        # log2 of the maximum, plus the fractional bits a fixed-point evaluation keeps,
        # is the integer width it needs; the 3PC layer keeps 20 to 24 fractional bits.
        with torch.no_grad():
            mods = list(repl) if kind != "loop" else [repl]
            out_max = [0.0] * (k if kind != "loop" else k)
            mid_max = [0.0] * len(out_max)
            for w in plain + sinks:
                x = w[:-1][None].to(dev)
                set_ids(repl, x)
                h = t.embed(x)
                for i in range(lo):
                    h = t.block(i, h, cs)
                if kind == "loop":
                    x0 = h
                    for step_ in range(k):
                        h = repl.core(h, cs) + repl.alpha[step_] * x0
                        out_max[step_] = max(out_max[step_], h.abs().max().item())
                        mid_max[step_] = max(mid_max[step_], repl.core.last_mid.abs().max().item())
                else:
                    for jj, m in enumerate(mods):
                        h = m(h, cs)
                        out_max[jj] = max(out_max[jj], h.abs().max().item())
                        mid_max[jj] = max(mid_max[jj], m.last_mid.abs().max().item())
            teacher_max = []
            for w in plain + sinks:
                x = w[:-1][None].to(dev)
                cap = {}
                run(t, x, cs, 0, 0, None, capture=cap)
                teacher_max.append([cap[i].abs().max().item() for i in range(lo + 1, hi + 1)])
            entry["dynamic_range"] = {
                "block_out_abs_max": out_max, "bilinear_product_abs_max": mid_max,
                "teacher_block_out_abs_max": [max(c) for c in zip(*teacher_max)],
                "log2_block_out_abs_max": [math.log2(v) if v > 0 else None for v in out_max],
                "log2_bilinear_product_abs_max": [math.log2(v) if v > 0 else None for v in mid_max]}
            print(f"{kind} dynamic range", entry["dynamic_range"], flush=True)
        res["variants"][kind] = entry
        json.dump(res, open(args.out, "w"), indent=1)
    json.dump(res, open(args.out, "w"), indent=1)
    print("wrote", args.out)


if __name__ == "__main__":
    main()
