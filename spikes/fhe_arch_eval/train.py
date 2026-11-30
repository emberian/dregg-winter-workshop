"""Small trained prototypes of three FHE-motivated architectures, against a softmax-attention baseline.

Each model is a decoder over a 4096-token vocabulary (see prep_tinystories.py). What every variant computes,
and how many sequential ciphertext-ciphertext products per token position it needs, is in its docstring;
cost_model.py prices those counts on our measured FHE numbers.

  attn     pre-RMSNorm transformer: softmax attention with RoPE, SwiGLU MLP. The quality reference.
  koop     the "Koopman" mixer: a linear time-invariant (LTI) state-space recurrence per channel,
           Z_t = Lambda Z_{t-1} + B u_t with Lambda block-diagonal 2x2 rotation-decays, learned in training
           and public (plaintext) at inference, so the mixer is a plaintext Toeplitz operator on the token
           axis. Optional multiplicative gate v * LTI(u) (H3-style), bilinear MLP ((x W1) * (x W2)) W3,
           optionally only every k-th block, and either RMSNorm or a static (public) per-channel scale.
  ttn      causal bilinear tree: level l combines position t with t - 2^l through a rank-R bilinear core,
           h <- h + W_o[(h W_a) * shift_{2^l}(h W_b)], so L levels see 2^L tokens with polynomial degree 2^L
           at product depth L. Optionally followed by one LTI mixer for longer history.
  Memory layers (--mem) replace the MLP of the middle block of attn or koop:
           pkm_topk     product-key memory (Lample et al. 2019): top-k over k1 x k2 product keys, softmax.
           pkm_polyP    soft read sum_ij s1_i^P s2_j^P V_ij over all slots, P even. 'n' suffix: divided by
                        sum_i s1_i^P sum_j s2_j^P (needs an inverse); 'u' suffix: a learned public scale only.
           dense_bilin  a bilinear MLP with as many parameters as the memory, so as many plaintext MACs.

Tasks: 'lm' (TinyStories next-token NLL on the held-out validation split), 'mqar' (multi-query associative
recall: key-value pairs, then queries; accuracy at the answer positions), 'facts' (memorise random
(entity, relation) -> value facts; accuracy over all facts, a capacity measurement).

usage: train.py --arch koop --task lm --data DIR --steps N --out result.json [options]
"""
import argparse, json, math, os, sys, time
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


# ----------------------------------------------------------------------------------------------- layers

class Scale(nn.Module):
    """Normalisation stand-in. 'rms': RMSNorm (data-dependent inverse square root). 'static': a learned
    per-channel scale, public at inference, so a plaintext multiply. 'none': identity."""

    def __init__(self, d, kind, init_rms=0.02):
        super().__init__()
        self.kind = kind
        # a static scale starts where RMSNorm would be at initialisation (inputs of RMS init_rms)
        g0 = 1.0 if kind == "rms" else 1.0 / init_rms
        self.g = nn.Parameter(torch.full((d,), g0)) if kind in ("rms", "static") else None

    def forward(self, x):
        if self.kind == "rms":
            return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1e-6) * self.g
        if self.kind == "static":
            return x * self.g
        return x


def rope(x, base=10000.0):
    B, H, T, D = x.shape
    half = D // 2
    f = base ** (-torch.arange(half, device=x.device, dtype=torch.float32) / half)
    a = torch.arange(T, device=x.device, dtype=torch.float32)[:, None] * f[None]
    c, s = a.cos(), a.sin()
    x1, x2 = x[..., :half], x[..., half:]
    return torch.cat([x1 * c - x2 * s, x1 * s + x2 * c], -1)


class Attn(nn.Module):
    """Softmax attention. Per position: q k^T and p v are two sequential ct x ct products, plus exp and a
    division, which have no low-degree exact form."""

    def __init__(self, d, heads):
        super().__init__()
        self.h = heads
        self.qkv = nn.Linear(d, 3 * d, bias=False)
        self.o = nn.Linear(d, d, bias=False)

    def forward(self, x):
        B, T, D = x.shape
        q, k, v = self.qkv(x).view(B, T, 3, self.h, D // self.h).permute(2, 0, 3, 1, 4)
        y = F.scaled_dot_product_attention(rope(q), rope(k), v, is_causal=True)
        return self.o(y.transpose(1, 2).reshape(B, T, D))


class LTI(nn.Module):
    """Per-channel linear time-invariant SSM, S4D-style: M complex modes per channel, i.e. M 2x2
    rotation-decay blocks. Kernel k_c(tau) = Re sum_m C_cm lambda_cm^tau B_cm with |lambda| < 1. All of it is
    input-independent, so at inference the whole mixer is a public Toeplitz matrix on the token axis
    (or the recurrence Z_t = Lambda Z_{t-1} + B u_t with public Lambda): no ct x ct product."""

    def __init__(self, ch, modes, T):
        super().__init__()
        self.T = T
        # decay rates log-spaced over timescales 1..T, angles spread over [0, pi)
        r = torch.exp(-torch.exp(torch.linspace(math.log(1.0 / T), math.log(1.0), modes)))
        self.log_decay = nn.Parameter(torch.log(-torch.log(r)).repeat(ch, 1))   # decay = exp(-exp(.))
        self.theta = nn.Parameter(torch.rand(ch, modes) * math.pi)
        self.c_re = nn.Parameter(torch.randn(ch, modes) / math.sqrt(modes))
        self.c_im = nn.Parameter(torch.randn(ch, modes) / math.sqrt(modes))
        self.skip = nn.Parameter(torch.ones(ch))

    def kernel(self, T):
        tau = torch.arange(T, device=self.theta.device, dtype=torch.float32)
        mag = torch.exp(-torch.exp(self.log_decay))[..., None] ** tau            # (C, M, T)
        ang = self.theta[..., None] * tau
        k = (self.c_re[..., None] * torch.cos(ang) - self.c_im[..., None] * torch.sin(ang)) * mag
        return k.sum(1)                                                          # (C, T)

    def forward(self, u):                                                        # u: (B, T, C)
        B, T, C = u.shape
        k = self.kernel(T)
        n = 2 * T
        y = torch.fft.irfft(torch.fft.rfft(u.transpose(1, 2), n=n) * torch.fft.rfft(k, n=n), n=n)[..., :T]
        return y.transpose(1, 2) + u * self.skip


class KoopMixer(nn.Module):
    """y = W_o (v * LTI(u)) with gate (one slot-wise product per position), or W_o LTI(u) without."""

    def __init__(self, d, modes, T, gate):
        super().__init__()
        self.gate = gate
        self.u = nn.Linear(d, d, bias=False)
        self.v = nn.Linear(d, d, bias=False) if gate else None
        self.lti = LTI(d, modes, T)
        self.o = nn.Linear(d, d, bias=False)

    def forward(self, x):
        s = self.lti(self.u(x))
        return self.o(self.v(x) * s if self.gate else s)


class SwiGLU(nn.Module):
    def __init__(self, d, f):
        super().__init__()
        self.w1, self.w2 = nn.Linear(d, f, bias=False), nn.Linear(d, f, bias=False)
        self.w3 = nn.Linear(f, d, bias=False)

    def forward(self, x):
        return self.w3(F.silu(self.w1(x)) * self.w2(x))


class Bilinear(nn.Module):
    """((x W1) * (x W2)) W3: one slot-wise ct x ct product per hidden element, degree 2."""

    def __init__(self, d, f):
        super().__init__()
        self.w1, self.w2 = nn.Linear(d, f, bias=False), nn.Linear(d, f, bias=False)
        self.w3 = nn.Linear(f, d, bias=False)

    def forward(self, x):
        return self.w3(self.w1(x) * self.w2(x))


class PKM(nn.Module):
    """Product-key memory with n_sub^2 slots of width d, one head.

    read='topk': Lample et al.: top-k of each half's scores, top-k of the k^2 sums, softmax, gather.
    read='polyP[n|u]': all n_sub^2 slots, weight s1_i^P s2_j^P; 'n' divides by the weights' sum, 'u' uses a
    learned scalar. In FHE every read touches every slot (an oblivious read cannot skip any), so the
    plaintext MACs are n_sub^2 * d per position whatever the read rule."""

    def __init__(self, d, n_sub, dk, read, topk=8):
        super().__init__()
        self.n, self.dk, self.read, self.topk = n_sub, dk, read, topk
        self.q = nn.Linear(d, 2 * dk, bias=False)
        self.k1 = nn.Parameter(torch.randn(n_sub, dk) / math.sqrt(dk))
        self.k2 = nn.Parameter(torch.randn(n_sub, dk) / math.sqrt(dk))
        self.v = nn.Parameter(torch.randn(n_sub * n_sub, d) * 0.02)
        if read.startswith("poly"):
            self.p = int(read[4:-1])
            if self.p % 2:
                raise SystemExit("poly read needs an even power")
            self.norm = read.endswith("n")
            self.ls = nn.Parameter(torch.tensor(0.0))

    def forward(self, x):
        B, T, _ = x.shape
        q1, q2 = self.q(x).split(self.dk, -1)
        s1, s2 = q1 @ self.k1.t(), q2 @ self.k2.t()                               # (B, T, n)
        if self.read == "topk":
            k = self.topk
            v1, i1 = s1.topk(k, -1)
            v2, i2 = s2.topk(k, -1)
            cand = (v1[..., :, None] + v2[..., None, :]).flatten(-2)             # (B, T, k^2)
            cidx = (i1[..., :, None] * self.n + i2[..., None, :]).flatten(-2)
            w, j = cand.topk(k, -1)
            idx = cidx.gather(-1, j)
            w = F.softmax(w, -1)
            return (self.v[idx] * w[..., None]).sum(-2)
        a, b = s1.pow(self.p), s2.pow(self.p)
        if self.norm:
            a = a / (a.sum(-1, keepdim=True) + 1e-6)
            b = b / (b.sum(-1, keepdim=True) + 1e-6)
        V = self.v.view(self.n, self.n, -1)
        r = torch.einsum("bti,btj,ijd->btd", a, b, V)
        return r * torch.exp(self.ls)


# ----------------------------------------------------------------------------------------------- models

class Block(nn.Module):
    def __init__(self, a, i):
        super().__init__()
        d = a.d
        self.n1, self.n2 = Scale(d, a.norm), Scale(d, a.norm)
        if a.arch == "attn":
            self.mix = Attn(d, a.heads)
        elif a.arch == "koop":
            self.mix = KoopMixer(d, a.modes, a.T, a.gate)
        else:
            raise SystemExit(a.arch)
        mid = i == a.layers // 2
        if a.mem and mid:
            self.mlp = make_mem(a)
        elif a.arch == "koop" and (i % a.mlp_every) != a.mlp_every - 1:
            self.mlp = None
        else:
            self.mlp = SwiGLU(d, a.ffn) if a.mlp == "swiglu" else Bilinear(d, a.ffn)

    def forward(self, x):
        x = x + self.mix(self.n1(x))
        if self.mlp is not None:
            x = x + self.mlp(self.n2(x))
        return x


def make_mem(a):
    if a.mem == "dense_bilin":
        f = (a.mem_nsub ** 2 * a.d + 2 * a.mem_dk * a.d + 2 * a.mem_nsub * a.mem_dk) // (3 * a.d)
        return Bilinear(a.d, f)
    return PKM(a.d, a.mem_nsub, a.mem_dk, a.mem.replace("pkm_", ""))


class TTNLevel(nn.Module):
    def __init__(self, d, r, delta, norm):
        super().__init__()
        self.delta = delta
        self.n = Scale(d, norm)
        self.a, self.b = nn.Linear(d, r, bias=False), nn.Linear(d, r, bias=False)
        self.o = nn.Linear(r, d, bias=False)

    def forward(self, h):
        z = self.n(h)
        zb = self.b(z)
        zb = F.pad(zb, (0, 0, self.delta, 0))[:, : h.shape[1]]                   # causal shift by delta
        return h + self.o(self.a(z) * zb)


class LM(nn.Module):
    def __init__(self, a):
        super().__init__()
        self.a = a
        self.emb = nn.Embedding(a.vocab, a.d)
        if a.arch == "ttn":
            self.levels = nn.ModuleList(TTNLevel(a.d, a.rank, 2 ** l, a.norm) for l in range(a.layers))
            self.top = nn.ModuleList()
            if a.ttn_lti:
                self.top.append(KoopMixer(a.d, a.modes, a.T, a.gate))
            self.topn = Scale(a.d, a.norm)
            self.mlp = Bilinear(a.d, a.ffn)
        else:
            self.blocks = nn.ModuleList(Block(a, i) for i in range(a.layers))
        self.nf = Scale(a.d, a.norm)
        self.apply(self._init)
        for n, p in self.named_parameters():
            if n.endswith(("o.weight", "w3.weight")):
                nn.init.normal_(p, std=0.02 / math.sqrt(2 * a.layers))

    @staticmethod
    def _init(m):
        if isinstance(m, nn.Linear):
            nn.init.normal_(m.weight, std=0.02)
        elif isinstance(m, nn.Embedding):
            nn.init.normal_(m.weight, std=0.02 if m.weight.shape[1] < 512 else 0.01)

    def forward(self, idx):
        x = self.emb(idx)
        if self.a.arch == "ttn":
            for l in self.levels:
                x = l(x)
            for t in self.top:
                x = x + t(self.topn(x))
            x = x + self.mlp(self.topn(x))
        else:
            for b in self.blocks:
                x = b(x)
        return self.nf(x) @ self.emb.weight.t()


def product_depth(a):
    """(depth, non_polynomial): sequential slot-wise ct x ct products on the longest path to a logit
    (residual adds and plaintext linear maps are free; the deepest branch carries forward), and the list of
    operations with no low-degree exact form (they need a client round trip or an approximation)."""
    non = []
    if a.norm == "rms":
        non.append("rmsnorm")
    if a.arch == "ttn":
        d = a.layers + (1 if a.ttn_lti and a.gate else 0) + 1
        return d, non
    d = 0
    for i in range(a.layers):
        if a.arch == "attn":
            d += 2
            non.append("softmax")
        elif a.gate:
            d += 1
        if a.mem and i == a.layers // 2:
            if a.mem == "dense_bilin":
                d += 1
            elif a.mem == "pkm_topk":
                d += 1
                non.append("top-k selection")
            else:
                d += int(math.log2(int(a.mem[8:-1]))) + 1
                if a.mem.endswith("n"):
                    non.append("memory weight normalisation")
        elif a.arch != "koop" or (i % a.mlp_every) == a.mlp_every - 1:
            d += 1
            if a.mlp == "swiglu":
                non.append("silu")
    return d, sorted(set(non))


# ----------------------------------------------------------------------------------------------- data

class LMData:
    def __init__(self, path, T):
        self.tr = np.fromfile(os.path.join(path, "train.u16"), dtype="<u2")
        self.va = np.fromfile(os.path.join(path, "val.u16"), dtype="<u2")
        self.T = T

    def batch(self, B, g):
        i = torch.randint(0, len(self.tr) - self.T - 1, (B,), generator=g).numpy()
        x = np.stack([self.tr[j:j + self.T + 1] for j in i]).astype(np.int64)
        x = torch.from_numpy(x)
        return x[:, :-1], x[:, 1:], None

    def val_batches(self, B, n):
        # fixed, non-overlapping windows from the start of the validation split
        need = n * B * (self.T + 1)
        if need > len(self.va):
            raise SystemExit(f"validation split too short for {n} x {B} windows")
        v = torch.from_numpy(self.va[:need].astype(np.int64)).view(n, B, self.T + 1)
        for k in range(n):
            yield v[k, :, :-1], v[k, :, 1:], None


class MQAR:
    """Keys in [0, V/2), values in [V/2, V). n_kv pairs, then n_q queries (key, value) drawn from the
    pairs; loss and accuracy only at the value positions of the queries."""

    def __init__(self, V, T, n_kv, n_q):
        if 2 * n_kv + 2 * n_q > T:
            raise SystemExit("mqar: sequence too short for the pairs and queries")
        self.V, self.T, self.n_kv, self.n_q = V, T, n_kv, n_q

    def batch(self, B, g):
        h = self.V // 2
        keys = torch.argsort(torch.rand(B, h, generator=g), -1)[:, : self.n_kv]
        vals = h + torch.randint(0, h, (B, self.n_kv), generator=g)
        ctx = torch.stack([keys, vals], -1).flatten(1)
        qi = torch.argsort(torch.rand(B, self.n_kv, generator=g), -1)[:, : self.n_q]
        q = torch.stack([keys.gather(1, qi), vals.gather(1, qi)], -1).flatten(1)
        seq = torch.cat([ctx, q], 1)
        pad = self.T + 1 - seq.shape[1]
        seq = torch.cat([torch.zeros(B, pad, dtype=torch.long), seq], 1)
        mask = torch.zeros_like(seq, dtype=torch.bool)
        mask[:, -2 * self.n_q + 1::2] = True                                     # value positions of queries
        return seq[:, :-1], seq[:, 1:], mask[:, 1:]

    def val_batches(self, B, n):
        g = torch.Generator().manual_seed(12345)
        for _ in range(n):
            yield self.batch(B, g)


class Facts:
    """n_ent entities, each named by a distinct ordered pair of name tokens, with n_rel relations whose values
    are uniform over n_val tokens. A training sequence is facts in random order as (name1, name2, rel, value);
    accuracy is measured at the value position over all facts (memorisation capacity, not generalisation)."""

    def __init__(self, V, T, n_ent, n_rel, n_val, seed):
        g = torch.Generator().manual_seed(seed)
        n_name = V - n_rel - n_val
        if n_name * (n_name - 1) < n_ent:
            raise SystemExit("facts: not enough name pairs")
        pairs = torch.randperm(n_name * n_name, generator=g)
        pairs = pairs[(pairs // n_name) != (pairs % n_name)][:n_ent]
        self.n1, self.n2 = pairs // n_name, pairs % n_name
        self.vals = n_name + n_rel + torch.randint(0, n_val, (n_ent, n_rel), generator=g)
        self.n_name, self.n_rel, self.T = n_name, n_rel, T
        self.per = T // 4

    def _seq(self, e, r):
        f = torch.stack([self.n1[e], self.n2[e], self.n_name + r, self.vals[e, r]], -1)
        return f.flatten(1)

    def batch(self, B, g):
        n = B * self.per
        e = torch.randint(0, len(self.n1), (n,), generator=g)
        r = torch.randint(0, self.n_rel, (n,), generator=g)
        s = self._seq(e, r).view(B, -1)
        s = torch.cat([s, s[:, :1]], 1)
        mask = torch.zeros_like(s, dtype=torch.bool)
        mask[:, 3::4] = True
        return s[:, :-1], s[:, 1:], mask[:, 1:]

    def val_batches(self, B, n):
        allf = torch.cartesian_prod(torch.arange(len(self.n1)), torch.arange(self.n_rel))
        allf = allf[torch.randperm(len(allf), generator=torch.Generator().manual_seed(7))]
        chunk = B * self.per
        for k in range(0, min(len(allf) - chunk + 1, n * chunk), chunk):
            f = allf[k:k + chunk]
            s = self._seq(f[:, 0], f[:, 1]).view(B, -1)
            s = torch.cat([s, s[:, :1]], 1)
            mask = torch.zeros_like(s, dtype=torch.bool)
            mask[:, 3::4] = True
            yield s[:, :-1], s[:, 1:], mask[:, 1:]


# ----------------------------------------------------------------------------------------------- run

def evaluate(model, data, B, n):
    model.eval()
    tot, cnt, hit = 0.0, 0, 0
    with torch.no_grad():
        for x, y, m in data.val_batches(B, n):
            lg = model(x)
            l = F.cross_entropy(lg.flatten(0, 1), y.flatten(), reduction="none")
            p = lg.argmax(-1).flatten() == y.flatten()
            if m is not None:
                m = m.flatten()
                l, p = l[m], p[m]
            if not torch.isfinite(l).all():
                model.train()
                return float("nan"), float("nan"), 0
            tot += l.sum().item(); cnt += l.numel(); hit += p.sum().item()
    model.train()
    if cnt == 0:
        raise SystemExit("evaluation scored no positions")
    return tot / cnt, hit / cnt, cnt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arch", choices=["attn", "koop", "ttn"], required=True)
    ap.add_argument("--task", choices=["lm", "mqar", "facts"], default="lm")
    ap.add_argument("--data", default="")
    ap.add_argument("--out", required=True)
    ap.add_argument("--vocab", type=int, default=4096)
    ap.add_argument("--d", type=int, default=192)
    ap.add_argument("--layers", type=int, default=4)
    ap.add_argument("--heads", type=int, default=4)
    ap.add_argument("--ffn", type=int, default=512)
    ap.add_argument("--mlp", choices=["swiglu", "bilin"], default="swiglu")
    ap.add_argument("--mlp-every", type=int, default=1)
    ap.add_argument("--norm", choices=["rms", "static", "none"], default="rms")
    ap.add_argument("--gate", type=int, default=1)
    ap.add_argument("--modes", type=int, default=8)
    ap.add_argument("--rank", type=int, default=384)
    ap.add_argument("--ttn-lti", type=int, default=1)
    ap.add_argument("--mem", default="", help="dense_bilin | pkm_topk | pkm_poly2n | pkm_poly2u | pkm_poly4u ...")
    ap.add_argument("--mem-nsub", type=int, default=64)
    ap.add_argument("--mem-dk", type=int, default=64)
    ap.add_argument("--T", type=int, default=256)
    ap.add_argument("--B", type=int, default=16)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--lr", type=float, default=3e-3)
    ap.add_argument("--wd", type=float, default=0.1)
    ap.add_argument("--warmup", type=int, default=100)
    ap.add_argument("--clip", type=float, default=1.0)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--eval-every", type=int, default=250)
    ap.add_argument("--eval-batches", type=int, default=40)
    ap.add_argument("--mqar-kv", type=int, default=32)
    ap.add_argument("--mqar-q", type=int, default=32)
    ap.add_argument("--facts-ent", type=int, default=8000)
    ap.add_argument("--facts-rel", type=int, default=4)
    ap.add_argument("--facts-val", type=int, default=64)
    a = ap.parse_args()
    torch.set_num_threads(a.threads)
    torch.manual_seed(a.seed)
    g = torch.Generator().manual_seed(a.seed + 1)
    if a.task == "lm":
        data = LMData(a.data, a.T)
        meta = json.load(open(os.path.join(a.data, "meta.json")))
        if meta["vocab"] != a.vocab:
            raise SystemExit(f"data vocabulary {meta['vocab']} != --vocab {a.vocab}")
    elif a.task == "mqar":
        data = MQAR(a.vocab, a.T, a.mqar_kv, a.mqar_q)
    else:
        data = Facts(a.vocab, a.T, a.facts_ent, a.facts_rel, a.facts_val, seed=1000)
    model = LM(a)
    n_par = sum(p.numel() for p in model.parameters())
    n_emb = model.emb.weight.numel()
    decay = [p for n, p in model.named_parameters() if p.dim() >= 2]
    other = [p for n, p in model.named_parameters() if p.dim() < 2]
    opt = torch.optim.AdamW([{"params": decay, "weight_decay": a.wd}, {"params": other, "weight_decay": 0.0}],
                            lr=a.lr, betas=(0.9, 0.95))
    sched = lambda s: min(1.0, (s + 1) / a.warmup) * 0.5 * (1 + math.cos(math.pi * min(1.0, s / a.steps)))
    curve, nonfinite, t0 = [], 0, time.time()
    print(f"{a.arch} task={a.task} params {n_par:,} (embedding {n_emb:,}) depth {product_depth(a)}", flush=True)
    for step in range(a.steps):
        for pg in opt.param_groups:
            pg["lr"] = a.lr * sched(step)
        x, y, m = data.batch(a.B, g)
        lg = model(x)
        l = F.cross_entropy(lg.flatten(0, 1), y.flatten(), reduction="none")
        loss = l[m.flatten()].mean() if m is not None else l.mean()
        if not torch.isfinite(loss):
            nonfinite += 1
            opt.zero_grad(set_to_none=True)
            if nonfinite > 20:
                print("more than 20 non-finite steps: stopping", flush=True)
                break
            continue
        opt.zero_grad(set_to_none=True)
        loss.backward()
        gn = torch.nn.utils.clip_grad_norm_(model.parameters(), a.clip)
        if (step + 1) % a.eval_every == 0 or step + 1 == a.steps:
            vl, acc, cnt = evaluate(model, data, a.B, a.eval_batches)
            curve.append({"step": step + 1, "tokens": (step + 1) * a.B * a.T, "train_loss": loss.item(),
                          "val_loss": vl, "val_acc": acc, "grad_norm": gn.item(), "s": time.time() - t0})
            print(f"step {step+1:6d} train {loss.item():.4f} val {vl:.4f} acc {acc:.4f} "
                  f"gn {gn.item():.2f} ({time.time()-t0:.0f}s)", flush=True)
        opt.step()
    final = curve[-1] if curve else None
    if final and a.task == "facts":
        # the capacity number is over every fact, not the sample the curve used
        vl, acc, cnt = evaluate(model, data, a.B, 10**9)
        final.update({"val_loss_all_facts": vl, "val_acc_all_facts": acc, "facts_scored": cnt})
        final["val_loss"], final["val_acc"] = vl, acc
    res = {"args": vars(a), "params": n_par, "params_non_embedding": n_par - n_emb,
           "product_depth": product_depth(a), "nonfinite_steps": nonfinite, "curve": curve,
           "final_val_loss": final["val_loss"] if final else None,
           "final_val_acc": final["val_acc"] if final else None,
           "completed": bool(final and final["step"] == a.steps), "seconds": time.time() - t0}
    json.dump(res, open(a.out, "w"), indent=1)


if __name__ == "__main__":
    main()
