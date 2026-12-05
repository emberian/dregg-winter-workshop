"""Small from-scratch study of the CLEN looped core (notes/clen-looped-core.md, section 3).

Byte-level language models on wikitext-103 (vocab 256). Every arm except `ref` is built from the same
FHE-shaped block: no normalisation, no softmax, no SiLU. A block is

    token mix   z += a * P(sum_d conv_d(z))         causal depthwise delay-line convolutions, dilations
                                                    1, 4, 16, 64, kernel 4 each: linear in z, no products
    channel mix z += b * M(z)                       dense:  M(z) = (z W1 * z W2) W3           (1 product)
                                                    router: M(z) = sum_e (z r_e)^2 (z U_e) V_e (2 products)

`a`, `b` are learned scalars (public constants under FHE). The router's expert width is 1.5x the dense
hidden width, so the two mixers have the same matmul parameters and FLOPs except the router's d E gate
projection (dense: 3 d h, router: 2 d (1.5 h) + d E).

`flat8_norm` adds an RMSNorm before each mixer of flat8. It is not an FHE candidate: it shows whether the
norm-free block is being trained badly rather than being a worse architecture.

Looped arms apply a core of `--core` blocks `--loops` times. With input injection each pass reads
z + c * (e(x) W_in) (c learned, W_in learned); without it the core just iterates on z.

`ref` is a conventional pre-norm transformer (RMSNorm, softmax causal attention with RoPE, SwiGLU) used only
to locate the polynomial family; it is not an FHE candidate.
"""
import argparse, json, math, os, time
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

DILATIONS = (1, 4, 16, 64)
KERNEL = 4


class DelayConv(nn.Module):
    """sum over dilations of a causal depthwise conv; out[t] = sum_d sum_j w[d, j, c] z[t - j * d, c]."""

    def __init__(self, d):
        super().__init__()
        self.w = nn.Parameter(torch.zeros(len(DILATIONS), KERNEL, d))
        with torch.no_grad():
            self.w[:, 0] = 1.0 / len(DILATIONS)  # start as the identity
            self.w[:, 1:].normal_(0, 0.02)

    def forward(self, z):  # z: B T d
        out = torch.zeros_like(z)
        T = z.shape[1]
        for i, dil in enumerate(DILATIONS):
            for j in range(KERNEL):
                s = j * dil
                if s >= T:
                    break
                shifted = F.pad(z, (0, 0, s, 0))[:, :T] if s else z
                out = out + shifted * self.w[i, j]
        return out


class PolyBlock(nn.Module):
    def __init__(self, d, h, mixer, experts, norm=False):
        super().__init__()
        self.n1 = nn.RMSNorm(d) if norm else nn.Identity()
        self.n2 = nn.RMSNorm(d) if norm else nn.Identity()
        self.conv = DelayConv(d)
        self.P = nn.Linear(d, d, bias=False)
        self.mixer = mixer
        if mixer == "dense":
            self.W1 = nn.Linear(d, h, bias=False)
            self.W2 = nn.Linear(d, h, bias=False)
            self.W3 = nn.Linear(h, d, bias=False)
        elif mixer == "router":
            hr = (3 * h) // 2
            assert hr % experts == 0, "router width must split evenly into experts"
            self.E, self.de = experts, hr // experts
            self.R = nn.Linear(d, experts, bias=False)
            self.U = nn.Linear(d, hr, bias=False)
            self.V = nn.Linear(hr, d, bias=False)
        else:
            raise ValueError(mixer)
        self.a = nn.Parameter(torch.tensor(0.1))
        self.b = nn.Parameter(torch.tensor(0.1))

    def products(self):
        """sequential activation x activation products in this block (FHE multiplicative depth)."""
        return 1 if self.mixer == "dense" else 2

    def forward(self, z):
        z = z + self.a * self.P(self.conv(self.n1(z)))
        x = self.n2(z)
        if self.mixer == "dense":
            m = self.W3(self.W1(x) * self.W2(x))
        else:
            g = self.R(x).pow(2)  # B T E
            u = self.U(x).view(*x.shape[:2], self.E, self.de) * g.unsqueeze(-1)
            m = self.V(u.reshape(*x.shape[:2], -1))
        return z + self.b * m


class RefBlock(nn.Module):
    def __init__(self, d, h, heads):
        super().__init__()
        self.n1, self.n2 = nn.RMSNorm(d), nn.RMSNorm(d)
        self.qkv = nn.Linear(d, 3 * d, bias=False)
        self.o = nn.Linear(d, d, bias=False)
        self.heads = heads
        self.w1 = nn.Linear(d, h, bias=False)
        self.w2 = nn.Linear(d, h, bias=False)
        self.w3 = nn.Linear(h, d, bias=False)

    @staticmethod
    def rope(x):
        """rotary position embedding on the last dim (rotate-half form, base 10000)."""
        T, dh = x.shape[-2], x.shape[-1]
        inv = 1.0 / (10000 ** (torch.arange(0, dh, 2, dtype=torch.float32) / dh))
        ang = torch.arange(T, dtype=torch.float32)[:, None] * inv[None, :]
        cos, sin = torch.cat([ang.cos(), ang.cos()], -1), torch.cat([ang.sin(), ang.sin()], -1)
        x1, x2 = x[..., : dh // 2], x[..., dh // 2:]
        return x * cos + torch.cat([-x2, x1], -1) * sin

    def forward(self, z):
        B, T, d = z.shape
        q, k, v = self.qkv(self.n1(z)).view(B, T, 3, self.heads, d // self.heads).permute(2, 0, 3, 1, 4)
        q, k = self.rope(q), self.rope(k)
        y = F.scaled_dot_product_attention(q, k, v, is_causal=True).transpose(1, 2).reshape(B, T, d)
        z = z + self.o(y)
        x = self.n2(z)
        return z + self.w3(F.silu(self.w1(x)) * self.w2(x))


class Model(nn.Module):
    def __init__(self, arm, d, h, core, loops, inject, mixer, experts, heads=4, norm=False):
        super().__init__()
        self.emb = nn.Embedding(256, d)
        nn.init.normal_(self.emb.weight, 0, 1.0)
        self.loops, self.inject = loops, inject
        if arm == "ref":
            self.blocks = nn.ModuleList(RefBlock(d, h, heads) for _ in range(core))
            self.final = nn.RMSNorm(d)
        else:
            self.blocks = nn.ModuleList(PolyBlock(d, h, mixer, experts, norm) for _ in range(core))
            self.final = nn.Identity()
        if inject:
            self.Win = nn.Linear(d, d, bias=False)
            self.c = nn.Parameter(torch.tensor(1.0))
        self.head = nn.Linear(d, 256, bias=False)
        nn.init.zeros_(self.head.weight)  # every arm starts at exactly 8 bits per byte
        self.arm = arm

    def depth(self):
        if self.arm == "ref":
            return None
        return self.loops * sum(b.products() for b in self.blocks)

    def forward(self, x, rms=None):
        """rms: if a list, receives the residual stream's RMS after every block application."""
        e = self.emb(x)
        z = e
        inj = self.Win(e) if self.inject else None
        for _ in range(self.loops):
            if inj is not None:
                z = z + self.c * inj
            for b in self.blocks:
                z = b(z)
                if rms is not None:
                    rms.append(z.pow(2).mean().sqrt().item())
        return self.head(self.final(z))


ARMS = {
    # name: (core blocks, loops, inject, mixer, norm)
    "clen": (2, 4, True, "router", False),
    "loop_noinj": (2, 4, False, "router", False),
    "loop_dense": (2, 4, True, "dense", False),
    "loop4x2": (4, 2, True, "router", False),
    "loop1x8": (1, 8, True, "router", False),
    "flat8": (8, 1, False, "router", False),
    "flat2": (2, 1, False, "router", False),
    "flat8_dense": (8, 1, False, "dense", False),
    "flat2_dense": (2, 1, False, "dense", False),
    "loop_dense_noinj": (2, 4, False, "dense", False),
    "flat8_norm": (8, 1, False, "router", True),
    "ref": (8, 1, False, None, True),
}


def batches(data, B, T, gen):
    n = len(data) - T - 1
    while True:
        ix = torch.randint(0, n, (B,), generator=gen)
        x = torch.stack([data[i:i + T + 1] for i in ix.tolist()])
        yield x[:, :-1], x[:, 1:]


@torch.no_grad()
def evaluate(model, data, T, max_windows, per_window=None):
    """bits per byte over disjoint windows, each scored on its second half (positions T/2..T-1) so every
    scored byte sees at least T/2 bytes of context. Appends each window's mean bpb to per_window if given."""
    model.eval()
    n = min((len(data) - 1) // T, max_windows)
    tot, cnt, worst = 0.0, 0, 0.0
    for i in range(0, n, 16):
        idx = range(i, min(i + 16, n))
        x = torch.stack([data[j * T:(j + 1) * T] for j in idx])
        y = torch.stack([data[j * T + 1:(j + 1) * T + 1] for j in idx])
        logits = model(x)[:, T // 2:]
        if not torch.isfinite(logits).all():
            model.train()
            return float("nan"), float("nan")
        l = F.cross_entropy(logits.reshape(-1, 256), y[:, T // 2:].reshape(-1), reduction="none").view(len(idx), -1)
        tot += l.sum().item()
        cnt += l.numel()
        worst = max(worst, l.mean(1).max().item())
        if per_window is not None:
            per_window.extend((l.mean(1) / math.log(2)).tolist())
    model.train()
    return tot / cnt / math.log(2), worst / math.log(2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arm", required=True, choices=sorted(ARMS))
    ap.add_argument("--data", default=".")
    ap.add_argument("--d", type=int, default=128)
    ap.add_argument("--h", type=int, default=256)
    ap.add_argument("--experts", type=int, default=8)
    ap.add_argument("--T", type=int, default=256)
    ap.add_argument("--B", type=int, default=16)
    ap.add_argument("--steps", type=int, default=800)
    ap.add_argument("--lr", type=float, default=3e-3)
    ap.add_argument("--warmup", type=int, default=50)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--eval-every", type=int, default=100)
    ap.add_argument("--eval-windows", type=int, default=512)
    ap.add_argument("--final-test", action="store_true",
                    help="after training, score every test window once (the read that is reported)")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    torch.set_num_threads(args.threads)
    torch.manual_seed(args.seed)
    core, loops, inject, mixer, norm = ARMS[args.arm]
    sizes = {"train": 80_000_000, "val": 1_144_248, "test": 1_287_656}  # bytes written by the data prep

    def load(s):
        a = np.fromfile(os.path.join(args.data, f"wt103_{s}.bin"), dtype=np.uint8)
        if len(a) != sizes[s]:
            raise SystemExit(f"wt103_{s}.bin has {len(a)} bytes, expected {sizes[s]}")
        return torch.from_numpy(a.astype(np.int64))
    train, val, test = load("train"), load("val"), load("test")
    h = args.h
    if args.arm == "ref":
        # match the poly router block's parameters: attention 4 d^2 + SwiGLU 3 d h_ref
        poly = sum(p.numel() for p in PolyBlock(args.d, args.h, "router", args.experts).parameters())
        h = round((poly - 4 * args.d * args.d) / (3 * args.d))
    model = Model(args.arm, args.d, h, core, loops, inject, mixer, args.experts, norm=norm)
    params = sum(p.numel() for p in model.parameters())
    body = sum(p.numel() for n, p in model.named_parameters() if not n.startswith(("emb", "head")))
    # weight decay on matrices only: decaying the residual and injection gates would pull blocks to identity
    decay = [p for p in model.parameters() if p.dim() >= 2]
    no_decay = [p for p in model.parameters() if p.dim() < 2]
    opt = torch.optim.AdamW([{"params": decay, "weight_decay": 0.1}, {"params": no_decay, "weight_decay": 0.0}],
                            lr=args.lr, betas=(0.9, 0.95))
    sched = lambda s: min(1.0, (s + 1) / args.warmup) * 0.5 * (1 + math.cos(math.pi * min(1.0, s / args.steps)))
    gen = torch.Generator().manual_seed(1000 + args.seed)
    it = batches(train, args.B, args.T, gen)
    rec = {"arm": args.arm, "args": vars(args), "params": params, "body_params": body,
           "block_applications": core * loops, "fhe_product_depth": model.depth(), "curve": [], "nonfinite_steps": 0}
    print(json.dumps({k: rec[k] for k in ("arm", "params", "body_params", "block_applications", "fhe_product_depth")}), flush=True)
    t0 = time.time()
    for step in range(args.steps):
        for g in opt.param_groups:
            g["lr"] = args.lr * sched(step)
        x, y = next(it)
        loss = F.cross_entropy(model(x).reshape(-1, 256), y.reshape(-1))
        if not torch.isfinite(loss):
            rec["nonfinite_steps"] += 1
            opt.zero_grad(set_to_none=True)
            if rec["nonfinite_steps"] > 20:
                rec["diverged_at"] = step
                break
            continue
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        if (step + 1) % args.eval_every == 0 or step + 1 == args.steps:
            bpb, worst = evaluate(model, val, args.T, args.eval_windows)
            rec["curve"].append({"step": step + 1, "tokens": (step + 1) * args.B * args.T,
                                 "train_bpb": loss.item() / math.log(2), "val_bpb": bpb, "worst_window_bpb": worst,
                                 "seconds": time.time() - t0})
            print(json.dumps(rec["curve"][-1]), flush=True)
    rec["final_val_bpb"] = rec["curve"][-1]["val_bpb"] if rec["curve"] else None
    if args.final_test:
        windows = []
        rec["test_bpb"], rec["test_worst_window_bpb"] = evaluate(model, test, args.T, 10**9, windows)
        rec["test_window_bpb"] = windows
        rms = []
        with torch.no_grad():
            model.eval()
            model(test[: 16 * args.T].view(16, args.T), rms)
        rec["residual_rms_per_application"] = rms
    rec["seconds"] = time.time() - t0
    finite = lambda v: None if isinstance(v, float) and not math.isfinite(v) else v
    clean = lambda o: {k: clean(v) for k, v in o.items()} if isinstance(o, dict) else \
        [clean(v) for v in o] if isinstance(o, list) else finite(o)
    json.dump(clean(rec), open(args.out, "w"), indent=1, allow_nan=False)


if __name__ == "__main__":
    main()
