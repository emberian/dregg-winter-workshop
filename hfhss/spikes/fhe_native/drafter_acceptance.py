"""Greedy draft acceptance of cheap drafters against a target's teacher-forced argmax labels.

Kill criterion for the DDLGN drafter (written before running): the idea needs >= 55% per-token
acceptance on code/JSON with <= 6 sequential AND gates per token. If the float drafters of the same
input class (last-k-token window; small GRU) stay below 55%, a logic-gate net with the same inputs
does not reach it either and the idea is killed as stated. If the floats pass and the DDLGN does
not, the DDLGN is killed at that AND depth. The AND depth reported for the DDLGN is the gate
body's, and the group-sum + argmax head's depth is counted separately (head_and_depth).

Drafters:
  ngram    most frequent label for the last k tokens, backing off k = K..0
  mlp      learned embeddings of the last k tokens, one hidden layer, softmax over classes
  gru      learned embeddings, GRU over the document so far (truncated at --gru_win), softmax
  ddlgn    differentiable logic-gate net (Petersen et al. 2022) over fixed binary token codes,
           group-sum head over the top-C classes + one 'other' class (draft 'other' = reject).
Every drafter predicting a class outside its vocabulary counts as a rejection.
"""
import argparse, json, math, time
import numpy as np, torch, torch.nn as nn, torch.nn.functional as F

ap = argparse.ArgumentParser()
ap.add_argument("--data", required=True)
ap.add_argument("--k", type=int, default=4)
ap.add_argument("--classes", type=int, default=1023)
ap.add_argument("--which", default="ngram,mlp,gru,ddlgn")
ap.add_argument("--threads", type=int, default=16)
ap.add_argument("--steps", type=int, default=6000)
ap.add_argument("--batch", type=int, default=2048)
ap.add_argument("--layers", type=int, default=6)
ap.add_argument("--width", type=int, default=32768)
ap.add_argument("--group", type=int, default=32)
ap.add_argument("--tau", type=float, default=None)
ap.add_argument("--code_bits", type=int, default=64)
ap.add_argument("--hidden_feat", type=int, default=0, help="use target hidden sign bits of t-1 (EAGLE-style)")
ap.add_argument("--gru_win", type=int, default=64)
ap.add_argument("--out", required=True)
a = ap.parse_args()
torch.set_num_threads(a.threads)
torch.manual_seed(0); np.random.seed(0)
Z = np.load(a.data)
tok, lab, ds, lang = Z["tokens"].astype(np.int64), Z["labels"].astype(np.int64), Z["doc_start"], Z["lang"]
hb = Z["hidden_bits"]
meta = json.loads(str(Z["meta"]))
N = len(tok)
docid = np.cumsum(ds) - 1
ndoc = docid[-1] + 1
# document-level split: every 10th document is test
test_mask = (docid % 10) == 9
pos_in_doc = np.arange(N) - np.flatnonzero(ds)[docid]
V = int(max(tok.max(), lab.max())) + 1
PAD = V  # context token before a document start

def ctx_matrix(k):
    C = np.full((N, k), PAD, np.int64)
    for j in range(k):  # column j = token t-j
        sh = np.roll(tok, j)
        ok = pos_in_doc >= j
        C[ok, j] = sh[ok]
    return C

C = ctx_matrix(a.k)
tr, te = np.flatnonzero(~test_mask), np.flatnonzero(test_mask)
res = {"meta": meta, "args": vars(a), "N_train": len(tr), "N_test": len(te)}
langs = meta["langs"].split(",")

def report(name, pred):
    acc = pred[te] == lab[te]
    r = {"acceptance": float(acc.mean())}
    for li, l in enumerate(langs):
        m = lang[te] == li
        r[l] = float(acc[m].mean())
    res[name] = r | res.get(name, {})
    print(name, json.dumps(r), flush=True)

# class vocabulary: top-C labels in training
cnt = np.bincount(lab[tr], minlength=V)
top = np.argsort(-cnt)[: a.classes]
cls_of = np.full(V, a.classes, np.int64); cls_of[top] = np.arange(a.classes)
y_cls = cls_of[lab]
res["topC_coverage_test"] = float((y_cls[te] < a.classes).mean())
print("top-C coverage", res["topC_coverage_test"])
which = a.which.split(",")

if "ngram" in which:
    pred = np.full(N, -1, np.int64)
    filled = np.zeros(N, bool)
    for k in range(a.k, -1, -1):
        if k == 0:
            pred[~filled] = int(np.argmax(cnt)); break
        key = C[:, :k] @ (np.int64(V + 1) ** np.arange(k)) if k <= 3 else None
        if key is None:  # hash for k>3
            key = np.zeros(N, np.int64)
            for j in range(k):
                key = key * 1000003 + C[:, j]
        # most frequent label per key in train
        kk = key[tr]
        order = np.lexsort((lab[tr], kk))
        ks, ls = kk[order], lab[tr][order]
        brk = np.flatnonzero(np.r_[True, (ks[1:] != ks[:-1]) | (ls[1:] != ls[:-1]), True])
        runs_k, runs_l, runs_n = ks[brk[:-1]], ls[brk[:-1]], np.diff(brk)
        best = {}
        for kv, lv, nv in zip(runs_k.tolist(), runs_l.tolist(), runs_n.tolist()):
            b = best.get(kv)
            if b is None or nv > b[1]:
                best[kv] = (lv, nv)
        for i in np.flatnonzero(~filled):
            b = best.get(int(key[i]))
            if b is not None:
                pred[i] = b[0]; filled[i] = True
    report("ngram", pred)

def train_eval(name, model, batch_fn, n_classes_map, steps, lr=3e-3, predict=None):
    opt = torch.optim.Adam(model.parameters(), lr=lr)
    sched = torch.optim.lr_scheduler.OneCycleLR(opt, max_lr=lr, total_steps=steps)
    t0 = time.time()
    for s in range(steps):
        x, y = batch_fn(tr, a.batch)
        loss = F.cross_entropy(model(x), y)
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
        if s % 500 == 0:
            print(f"{name} step {s} loss {loss.item():.3f} {time.time()-t0:.0f}s", flush=True)
    model.eval()
    preds = predict(model) if predict else None
    model.train()
    return preds

if "mlp" in which:
    class MLP(nn.Module):
        def __init__(s):
            super().__init__(); s.e = nn.Embedding(V + 1, 64)
            s.f = nn.Sequential(nn.Linear(64 * a.k, 1024), nn.GELU(), nn.Linear(1024, V))
        def forward(s, x): return s.f(s.e(x).flatten(1))
    m = MLP()
    Ct = torch.from_numpy(C); Lt = torch.from_numpy(lab)
    def bf(idx, b):
        i = torch.from_numpy(np.random.choice(idx, b)); return Ct[i], Lt[i]
    def pr(m):
        out = np.zeros(N, np.int64)
        with torch.no_grad():
            for i in range(0, len(te), 8192):
                j = te[i:i + 8192]; out[j] = m(Ct[torch.from_numpy(j)]).argmax(-1).numpy()
        return out
    report("mlp", train_eval("mlp", m, bf, None, a.steps, predict=pr))

if "gru" in which:
    W = a.gru_win
    class G(nn.Module):
        def __init__(s):
            super().__init__(); s.e = nn.Embedding(V + 1, 128); s.g = nn.GRU(128, 512, batch_first=True)
            s.o = nn.Linear(512, V)
        def forward(s, x): return s.o(s.g(s.e(x))[0])
    m = G()
    # window ending at t: tokens t-W+1..t (PAD before doc start); predict label at every position
    def win(idx):
        offs = np.arange(-W + 1, 1)
        P = idx[:, None] + offs[None, :]
        Pc = np.clip(P, 0, N - 1)
        ok = (P >= 0) & (docid[Pc] == docid[idx][:, None])
        X = np.where(ok, tok[Pc], PAD)
        Y = np.where(ok, lab[Pc], -100)
        return torch.from_numpy(X), torch.from_numpy(Y)
    opt = torch.optim.Adam(m.parameters(), lr=3e-3)
    steps = a.steps; sched = torch.optim.lr_scheduler.OneCycleLR(opt, max_lr=3e-3, total_steps=steps)
    t0 = time.time()
    for s in range(steps):
        X, Y = win(np.random.choice(tr, 256))
        loss = F.cross_entropy(m(X).flatten(0, 1), Y.flatten(), ignore_index=-100)
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
        if s % 500 == 0: print(f"gru step {s} loss {loss.item():.3f} {time.time()-t0:.0f}s", flush=True)
    out = np.zeros(N, np.int64)
    with torch.no_grad():
        for i in range(0, len(te), 1024):
            j = te[i:i + 1024]; X, _ = win(j); out[j] = m(X)[:, -1].argmax(-1).numpy()
    report("gru", out)

# ---------------- DDLGN ----------------
# gate i has truth table f(a,b): f00 = bit0, f01 = bit1, f10 = bit2, f11 = bit3
TT = torch.tensor([[(i >> 0) & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1] for i in range(16)], dtype=torch.float32)
COEF = torch.stack([TT[:, 0], TT[:, 2] - TT[:, 0], TT[:, 1] - TT[:, 0], TT[:, 3] - TT[:, 2] - TT[:, 1] + TT[:, 0]], 1)
NONLIN_GF2 = (TT.sum(1) % 2 == 1)  # odd-weight truth table <=> ab coefficient over GF(2) is 1
USES_A = (COEF[:, 1] != 0) | (COEF[:, 3] != 0)
USES_B = (COEF[:, 2] != 0) | (COEF[:, 3] != 0)
GATE_A = 12  # f = a

class Logic(nn.Module):
    def __init__(s, n_in, n_out, gen):
        super().__init__()
        # each input wire feeds at least one gate when n_out*2 >= n_in
        perm = torch.cat([torch.randperm(n_in, generator=gen) for _ in range(math.ceil(2 * n_out / n_in))])[: 2 * n_out]
        s.register_buffer("ia", perm[:n_out].clone()); s.register_buffer("ib", perm[n_out:].clone())
        w = torch.zeros(n_out, 16); w[:, GATE_A] = 5.0  # residual init (Petersen et al. 2024)
        s.w = nn.Parameter(w + 0.1 * torch.randn(n_out, 16, generator=gen))
    def forward(s, x, hard=False):
        A, B = x[:, s.ia], x[:, s.ib]
        if hard:
            c = COEF[s.w.argmax(1)]
        else:
            c = F.softmax(s.w, 1) @ COEF
        return c[:, 0] + c[:, 1] * A + c[:, 2] * B + c[:, 3] * A * B

class DLGN(nn.Module):
    def __init__(s, n_in):
        super().__init__(); g = torch.Generator().manual_seed(1)
        dims = [n_in] + [a.width] * a.layers
        s.L = nn.ModuleList(Logic(dims[i], dims[i + 1], g) for i in range(a.layers))
        s.G = a.width // (a.classes + 1)
        s.tau = a.tau or math.sqrt(s.G)
    def forward(s, x, hard=False):
        for l in s.L: x = l(x, hard)
        x = x[:, : s.G * (a.classes + 1)].view(len(x), a.classes + 1, s.G).sum(-1)
        return x / s.tau

def and_depth(model, n_in):
    """AND depth and live AND count of the discretized body, over GF(2) (XOR-family is free)."""
    d = torch.zeros(n_in, dtype=torch.long)
    lives = []
    for l in model.L:
        g = l.w.argmax(1)
        da, db = d[l.ia], d[l.ib]
        ua, ub = USES_A[g], USES_B[g]
        dd = torch.maximum(torch.where(ua, da, 0), torch.where(ub, db, 0)) + NONLIN_GF2[g].long()
        lives.append((l, g)); d = dd
    used = torch.zeros(a.width, dtype=torch.bool); used[: model.G * (a.classes + 1)] = True
    ands = 0
    for l, g in reversed(lives):
        ands += int((NONLIN_GF2[g] & used).sum())
        prev_n = l.ia.max().item() + 1
        nu = torch.zeros(max(prev_n, l.ib.max().item() + 1), dtype=torch.bool)
        nu[l.ia[used & USES_A[g]]] = True; nu[l.ib[used & USES_B[g]]] = True
        used = nu
    return int(d[: model.G * (a.classes + 1)].max()), ands

def head_and_depth(group, classes):
    """AND depth of popcount(group bits) per class then argmax over classes+1, over GF(2).

    Popcount: carry-save (Wallace) tree of full adders, carry = maj = one AND level, then a
    ripple-carry final add counted at its true depth. Argmax: a balanced tournament; each match
    is a w-bit greater-than (depth ceil(log2 w) + 1 with a prefix tree) and a mux of value and
    index (one AND level). Returns the depth along the critical path."""
    # simulate Wallace tree depth by levels of bit-heaps: heap[weight] = list of depths
    heap = {0: [0] * group}
    while any(len(v) > 2 for v in heap.values()):
        new = {}
        for wt in sorted(heap):
            v = sorted(heap[wt])
            while len(v) >= 3:
                x, y, z = v.pop(0), v.pop(0), v.pop(0)
                new.setdefault(wt, []).append(max(x, y, z))          # sum: XOR, free
                new.setdefault(wt + 1, []).append(max(x, y, z) + 1)  # carry: maj, one AND
            new.setdefault(wt, []).extend(v)
        heap = new
    # final ripple add of the two rows: carry chain
    carry = 0; depth = 0
    for wt in sorted(heap):
        v = heap[wt] + ([carry] if wt else [])
        depth = max(depth, max(v)); carry = max(v) + 1
    width = max(heap) + 2
    pop = max(depth, carry)
    cmp = math.ceil(math.log2(width)) + 1
    rounds = math.ceil(math.log2(classes + 1))
    return pop + rounds * (cmp + 1), {"popcount": pop, "width": width, "compare": cmp, "rounds": rounds}

if "ddlgn" in which:
    # fixed binary token codes: sign bits of a random projection of a learned-free feature, here
    # the token's row in a random Gaussian table, so codes are uninformative ids (a lower bound),
    # and alternatively the target's input embedding signs (--code target).
    g = torch.Generator().manual_seed(2)
    codes = (torch.randn(V + 1, a.code_bits, generator=g) > 0).float()
    try:
        from transformers import AutoModelForCausalLM
        emb = AutoModelForCausalLM.from_pretrained(meta["model"]).get_input_embeddings().weight.detach()
        P = torch.randn(emb.shape[1], a.code_bits, generator=g)
        codes[:V] = ((emb[:V] - emb[:V].mean(0)) @ P > 0).float()[:V]
        res["code_source"] = "target input embedding, random-hyperplane signs"
    except Exception as e:
        res["code_source"] = f"random ({e})"
    Ct = torch.from_numpy(C)
    Hb = torch.from_numpy(np.unpackbits(hb, axis=1)[:, : a.hidden_feat].astype(np.float32)) if a.hidden_feat else None
    def feats(i):
        x = codes[Ct[i]].flatten(1)
        if Hb is not None:
            prev = torch.clamp(i - 1, 0)
            h = Hb[prev] * torch.from_numpy((pos_in_doc[i.numpy()] > 0).astype(np.float32))[:, None]
            x = torch.cat([x, h], 1)
        return x
    n_in = a.k * a.code_bits + a.hidden_feat
    m = DLGN(n_in)
    Yt = torch.from_numpy(y_cls)
    def bf(idx, b):
        i = torch.from_numpy(np.random.choice(idx, b)); return feats(i), Yt[i]
    def pr(m):
        out = {}
        with torch.no_grad():
            for hard in (False, True):
                o = np.zeros(N, np.int64)
                for i in range(0, len(te), 8192):
                    j = torch.from_numpy(te[i:i + 8192]); c = m(feats(j), hard).argmax(-1).numpy()
                    o[j.numpy()] = np.where(c < a.classes, top[np.minimum(c, a.classes - 1)], -1)
                out[hard] = o
        return out
    o = train_eval("ddlgn", m, bf, None, a.steps, lr=0.01, predict=pr)
    report("ddlgn_soft", o[False]); report("ddlgn_hard", o[True])
    dep, ands = and_depth(m, n_in)
    hd, hdet = head_and_depth(m.G, a.classes)
    res["ddlgn_hard"] |= {"body_and_depth": dep, "body_live_ands": ands, "layers": a.layers, "width": a.width,
                          "group": m.G, "head_and_depth": hd, "head_detail": hdet}
    gates = torch.cat([l.w.argmax(1) for l in m.L])
    res["ddlgn_hard"]["gate_hist"] = torch.bincount(gates, minlength=16).tolist()
    print("ddlgn depth", dep, "ands", ands, "head", hd, hdet, flush=True)
    torch.save({"state": m.state_dict(), "codes": codes, "top": torch.from_numpy(top), "args": vars(a)}, a.out + ".pt")
json.dump(res, open(a.out, "w"), indent=1)
