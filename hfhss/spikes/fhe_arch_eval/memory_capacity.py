"""Memorisation capacity per parameter of memory-read rules, isolated from any sequence model.

A fact is (name1, name2, relation) -> value, value uniform over n_val. The key is the concatenation of three
frozen Gaussian embeddings (so no trainable embedding or mixer can hold the table); one module maps the key
to d_out features, and a learned readout maps those to n_val logits. Every arm has the same parameter count
(within 2%) and the same readout. The measure is the information stored, N (log2 n_val - CE_bits), over every
fact, as the number of facts N is swept: its maximum over N, divided by parameters, is bits per parameter.

In FHE every one of these reads touches every parameter (an oblivious read cannot skip slots), so equal
parameters means equal plaintext MACs per query. The arms differ in what they need besides MACs:

  dense       ((x W1) * (x W2)) W3: one slot-wise product per hidden unit.
  topk        product-key memory (Lample et al. 2019), top-k of each half, top-k of the k^2 sums, softmax.
              Not a polynomial: in FHE the client must select (one round trip) and the server answers a PIR.
  scorepoly   product keys with weights w = a + b s + c s^2 per half (one squaring; keeps the linear term),
              read sum_ij w1_i w2_j V_ij.
  u2v2        the outside note's read: u = x Wu, v = x Wv, out = sum_ij u_i^2 v_j^2 T_ij.

usage: memory_capacity.py --arm dense --params 200000 --facts 50000 --out r.json [--seed 0]
"""
import argparse, json, math, time
import torch
import torch.nn as nn
import torch.nn.functional as F


class Dense(nn.Module):
    def __init__(self, din, dout, P):
        super().__init__()
        f = max(1, (P - dout) // (2 * din + dout))
        self.w1, self.w2 = nn.Linear(din, f, bias=False), nn.Linear(din, f, bias=False)
        self.w3 = nn.Linear(f, dout, bias=False)

    def forward(self, x):
        return self.w3(self.w1(x) * self.w2(x))


def nsub_for(P, din, dout, dk):
    # n^2 dout + 2 n dk + din 2 dk (+ small) = P
    a, b, c = dout, 2 * dk, 2 * din * dk - P
    return max(2, int((-b + math.sqrt(b * b - 4 * a * c)) / (2 * a)))


class ProductKeys(nn.Module):
    def __init__(self, din, dout, P, dk, rule, topk=8):
        super().__init__()
        self.rule, self.dk, self.topk = rule, dk, topk
        n = nsub_for(P, din, dout, dk)
        self.n = n
        self.q = nn.Linear(din, 2 * dk, bias=False)
        self.k1 = nn.Parameter(torch.randn(n, dk) / math.sqrt(dk))
        self.k2 = nn.Parameter(torch.randn(n, dk) / math.sqrt(dk))
        self.v = nn.Parameter(torch.randn(n * n, dout) * 0.02)
        if rule == "scorepoly":
            self.coef = nn.Parameter(torch.tensor([0.0, 1.0, 0.5]))

    def forward(self, x):
        q1, q2 = self.q(x).split(self.dk, -1)
        s1, s2 = q1 @ self.k1.t(), q2 @ self.k2.t()
        if self.rule == "topk":
            k = self.topk
            v1, i1 = s1.topk(k, -1)
            v2, i2 = s2.topk(k, -1)
            cand = (v1[:, :, None] + v2[:, None, :]).flatten(1)
            cidx = (i1[:, :, None] * self.n + i2[:, None, :]).flatten(1)
            w, j = cand.topk(k, -1)
            idx = cidx.gather(1, j)
            return (self.v[idx] * F.softmax(w, -1)[..., None]).sum(1)
        a, b, c = self.coef
        w1, w2 = a + b * s1 + c * s1 * s1, a + b * s2 + c * s2 * s2
        V = self.v.view(self.n, self.n, -1)
        return torch.einsum("bi,bj,ijd->bd", w1, w2, V)


class U2V2(nn.Module):
    def __init__(self, din, dout, P):
        super().__init__()
        # n^2 dout + 2 din n = P
        a, b, c = dout, 2 * din, -P
        n = max(2, round((-b + math.sqrt(b * b - 4 * a * c)) / (2 * a)))
        self.n = n
        self.u, self.w = nn.Linear(din, n, bias=False), nn.Linear(din, n, bias=False)
        self.T = nn.Parameter(torch.randn(n, n, dout) * 0.02)

    def forward(self, x):
        u, v = self.u(x) ** 2, self.w(x) ** 2
        return torch.einsum("bi,bj,ijd->bd", u, v, self.T)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arm", choices=["dense", "topk", "scorepoly", "u2v2"], required=True)
    ap.add_argument("--params", type=int, required=True, help="parameters of the memory module, readout excluded")
    ap.add_argument("--facts", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--n-val", type=int, default=64)
    ap.add_argument("--n-rel", type=int, default=4)
    ap.add_argument("--emb", type=int, default=32)
    ap.add_argument("--dout", type=int, default=64)
    ap.add_argument("--dk", type=int, default=32)
    ap.add_argument("--epochs", type=int, default=100)
    ap.add_argument("--B", type=int, default=1024)
    ap.add_argument("--lr", type=float, default=3e-3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--threads", type=int, default=4)
    a = ap.parse_args()
    torch.set_num_threads(a.threads)
    torch.manual_seed(a.seed)
    g = torch.Generator().manual_seed(1000 + a.seed)
    n_ent = math.ceil(a.facts / a.n_rel)
    n_name = math.ceil(math.sqrt(n_ent)) + 2
    pairs = torch.randperm(n_name * n_name, generator=g)[:n_ent]
    names = torch.randn(n_name, a.emb, generator=g)
    rels = torch.randn(a.n_rel, a.emb, generator=g)
    ent = torch.arange(a.facts) // a.n_rel
    rel = torch.arange(a.facts) % a.n_rel
    keys = torch.cat([names[pairs[ent] // n_name], names[pairs[ent] % n_name], rels[rel]], 1)
    vals = torch.randint(0, a.n_val, (a.facts,), generator=g)
    din = 3 * a.emb
    mem = {"dense": lambda: Dense(din, a.dout, a.params),
           "topk": lambda: ProductKeys(din, a.dout, a.params, a.dk, "topk"),
           "scorepoly": lambda: ProductKeys(din, a.dout, a.params, a.dk, "scorepoly"),
           "u2v2": lambda: U2V2(din, a.dout, a.params)}[a.arm]()
    model = nn.Sequential(mem, nn.Linear(a.dout, a.n_val))
    p_mem = sum(p.numel() for p in mem.parameters())
    # the slot grid is integral, so a small memory cannot always land within 2%; capacity is reported per
    # actual parameter, and anything further than 5% off is refused
    if abs(p_mem - a.params) > 0.05 * a.params:
        raise SystemExit(f"memory has {p_mem} parameters, asked for {a.params}")
    steps = a.epochs * math.ceil(a.facts / a.B)
    opt = torch.optim.Adam(model.parameters(), lr=a.lr)
    sch = torch.optim.lr_scheduler.OneCycleLR(opt, max_lr=a.lr, total_steps=steps, pct_start=0.05)
    t0, nonfinite, step = time.time(), 0, 0
    for ep in range(a.epochs):
        # every fact once per epoch, without replacement
        perm = torch.randperm(a.facts, generator=g)
        for i in range(0, a.facts, a.B):
            j = perm[i:i + a.B]
            loss = F.cross_entropy(model(keys[j]), vals[j])
            opt.zero_grad(set_to_none=True)
            if not torch.isfinite(loss):
                nonfinite += 1
            else:
                loss.backward()
                gn = torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                if torch.isfinite(gn):
                    opt.step()
                else:
                    nonfinite += 1
            sch.step(); step += 1
    model.eval()
    ce, hit = 0.0, 0
    with torch.no_grad():
        for i in range(0, a.facts, 8192):
            lg = model(keys[i:i + 8192])
            ce += F.cross_entropy(lg, vals[i:i + 8192], reduction="sum").item()
            hit += (lg.argmax(-1) == vals[i:i + 8192]).sum().item()
    ce_bits = ce / a.facts / math.log(2)
    stored = max(0.0, a.facts * (math.log2(a.n_val) - ce_bits))
    res = {"args": vars(a), "mem_params": p_mem, "readout_params": a.dout * a.n_val + a.n_val,
           "acc": hit / a.facts, "ce_bits": ce_bits, "bits_stored": stored, "bits_per_param": stored / p_mem,
           "nonfinite_steps": nonfinite, "steps": step, "seconds": time.time() - t0}
    print(json.dumps({k: v for k, v in res.items() if k != "args"}))
    json.dump(res, open(a.out, "w"), indent=1)


if __name__ == "__main__":
    main()
