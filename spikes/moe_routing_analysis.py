"""Routing statistics, routing leakage and batch-union coverage from moe_routing_capture.py output (probe-moe lane).

Inputs: <dir>/meta.json, <dir>/tokens.npz (seqs [S, L], dom [S]), <dir>/route_LXX.npz (idx [S*L, k]).

Measures
  load      per-layer expert load: normalised entropy, max/mean, experts under 0.1% of the load.
  leak1     what the k opened expert ids of one token reveal: variational lower bounds
            I(Y; R) >= H(Y) - CE_test(Y | R) (the epoch is picked on a validation slice of the training set) for
            Y = the request's domain and Y = the token id (top-V tokens and one "other" class), R = the multi-hot of one layer or of all MoE layers. A linear softmax classifier is
            trained on sequences disjoint from the test sequences. A lower bound: a better attacker learns more.
  union     batch-union routing: T concurrent requests, one token each per decode step; the opened set is the
            per-layer union of their expert sets. Coverage |U| (mean, p99, max) per layer, averaged over layers.
  leakT     what the union reveals about one victim request's domain, others drawn at random from all domains
            (benign co-batched requests; an attacker who controls them learns the victim's sets exactly, see the
            note): the same lower bound, R = the per-step union multi-hots of s consecutive steps, in step order,
            with a linear attacker and with a one-hidden-layer MLP (which sees interactions between steps).

Every bound comes with `null_bits`: the same estimator, on labels permuted independently in train and test (true MI
0), five times. A leak is `detected` when the bound exceeds every null by 0.02 bits. These are lower bounds on what a
linear attacker extracts; a bound near zero does not show that the routing hides the label.
"""

import argparse
import json
import math
import os

import numpy as np
import torch


def entropy_bits(p):
    p = p[p > 0]
    return float(-(p * np.log2(p)).sum())


def fit_bound(Xtr, ytr, Xte, yte, n_cls, epochs=60, lr=3e-3, wd=1e-4, seed=0, hidden=0):
    """Train a softmax classifier (linear, or one hidden ReLU layer of `hidden` units); return H(Y_test) - CE_test
    in bits, test accuracy, CE in bits."""
    torch.manual_seed(seed)
    g = torch.Generator().manual_seed(seed)
    nv = max(1, len(ytr) // 5)  # validation slice of the training set picks the epoch (no test-set selection)
    Xva, yva = torch.as_tensor(Xtr[:nv], dtype=torch.float32), torch.as_tensor(ytr[:nv], dtype=torch.long)
    Xtr, ytr = Xtr[nv:], ytr[nv:]
    Xtr = torch.as_tensor(Xtr, dtype=torch.float32)
    Xte = torch.as_tensor(Xte, dtype=torch.float32)
    ytr = torch.as_tensor(ytr, dtype=torch.long)
    yte = torch.as_tensor(yte, dtype=torch.long)
    mu, sd = Xtr.mean(0), Xtr.std(0) + 1e-3
    Xtr, Xte, Xva = (Xtr - mu) / sd, (Xte - mu) / sd, (Xva - mu) / sd
    head = torch.nn.Linear(hidden if hidden else Xtr.shape[1], n_cls)
    model = torch.nn.Sequential(torch.nn.Linear(Xtr.shape[1], hidden), torch.nn.ReLU(), head) if hidden else head
    prior = torch.bincount(ytr, minlength=n_cls).float() + 0.5
    with torch.no_grad():
        head.weight.zero_()
        head.bias.copy_(torch.log(prior / prior.sum()))
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=wd)
    n = Xtr.shape[0]
    bs = min(4096, max(64, n // 16))  # at least 16 steps per epoch: 60 steps in all left small sets undertrained
    best_v, best = float("inf"), None
    for _ in range(epochs):
        perm = torch.randperm(n, generator=g)
        for b in range(0, n, bs):
            i = perm[b : b + bs]
            loss = torch.nn.functional.cross_entropy(model(Xtr[i]), ytr[i])
            opt.zero_grad()
            loss.backward()
            opt.step()
        with torch.no_grad():
            v = torch.nn.functional.cross_entropy(model(Xva), yva).item()
        if v < best_v:
            best_v, best = v, {kk: t.clone() for kk, t in model.state_dict().items()}
    model.load_state_dict(best)
    with torch.no_grad():
        logits = model(Xte)
        ce = torch.nn.functional.cross_entropy(logits, yte).item() / math.log(2)
        acc = (logits.argmax(1) == yte).float().mean().item()
    counts = np.bincount(yte.numpy(), minlength=n_cls) / len(yte)
    h = entropy_bits(counts)
    return dict(bound_bits=h - ce, H_bits=h, ce_bits=ce, acc=acc, n_test=int(len(yte)))


def bound_with_null(Xtr, ytr, Xte, yte, n_cls, rng, n_null=5, **kw):
    """The bound, and the estimator on labels permuted independently in train and test (true MI 0), n_null times."""
    r = fit_bound(Xtr, ytr, Xte, yte, n_cls, **kw)
    nulls = [fit_bound(Xtr, rng.permutation(ytr), Xte, rng.permutation(yte), n_cls, **kw)["bound_bits"]
             for _ in range(n_null)]
    r["null_bits"] = nulls
    r["detected"] = bool(r["bound_bits"] > max(nulls) + 0.02)
    return r


def save(res, path):
    with open(path + ".tmp", "w") as f:
        json.dump(res, f, indent=1)
    os.replace(path + ".tmp", path)


def multihot(idx, E):
    out = np.zeros((idx.shape[0], E), dtype=np.float32)
    np.put_along_axis(out, idx.astype(np.int64), 1.0, axis=1)
    return out


def selfcheck(threads):
    """The estimator on synthetic routing: a domain-determined expert set must be detected (bound near H(Y)), an
    independent one must not. Exits non-zero otherwise."""
    torch.set_num_threads(threads)
    rng = np.random.default_rng(7)
    E, k, n_dom, n = 64, 4, 6, 6000
    base = np.array([rng.choice(E, k, replace=False) for _ in range(n_dom)])
    y = rng.integers(0, n_dom, size=n)
    dep = multihot(base[y], E)
    ind = multihot(np.array([rng.choice(E, k, replace=False) for _ in range(n)]), E)
    cut = 2 * n // 3
    rd = bound_with_null(dep[:cut], y[:cut], dep[cut:], y[cut:], n_dom, rng)
    ri = bound_with_null(ind[:cut], y[:cut], ind[cut:], y[cut:], n_dom, rng)
    print("selfcheck dependent", round(rd["bound_bits"], 3), "of", round(rd["H_bits"], 3), rd["detected"])
    print("selfcheck independent", round(ri["bound_bits"], 3), "nulls", [round(x, 3) for x in ri["null_bits"]],
          ri["detected"])
    ok = rd["detected"] and rd["bound_bits"] > 0.9 * rd["H_bits"] and not ri["detected"]
    if not ok:
        raise SystemExit("selfcheck failed")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selfcheck", action="store_true")
    ap.add_argument("--dir")
    ap.add_argument("--out")
    ap.add_argument("--threads", type=int, default=12)
    ap.add_argument("--vocab-classes", type=int, default=1000)
    ap.add_argument("--leak-samples", type=int, default=24000)
    args = ap.parse_args()
    if args.selfcheck:
        return selfcheck(args.threads)
    if not (args.dir and args.out):
        ap.error("--dir and --out are required")
    torch.set_num_threads(args.threads)
    rng = np.random.default_rng(0)
    meta = json.load(open(os.path.join(args.dir, "meta.json")))
    tk = np.load(os.path.join(args.dir, "tokens.npz"))
    seqs, dom = tk["seqs"], tk["dom"]
    S, L = seqs.shape
    E, k = meta["num_experts"], meta["top_k"]
    layers = meta["layers"]
    n_dom = len(meta["domains"])
    idx = {l: np.load(os.path.join(args.dir, f"route_L{l:02d}.npz"))["idx"].reshape(S, L, k) for l in layers}
    res = {"meta": meta, "S": S, "L": L}

    # load
    load = {}
    for l in layers:
        c = np.bincount(idx[l].reshape(-1), minlength=E) / (S * L * k)
        load[l] = dict(norm_entropy=entropy_bits(c) / math.log2(E), max_over_mean=float(c.max() * E),
                       under_0p1pct=int((c < 1e-3).sum()))
    res["load"] = load
    print("load", json.dumps(load), flush=True)

    # sequence-disjoint split
    seq_perm = rng.permutation(S)
    test_seqs = np.zeros(S, dtype=bool)
    test_seqs[seq_perm[: S // 4]] = True
    tok_test = np.repeat(test_seqs, L)
    y_dom = np.repeat(dom, L)
    tok_ids = seqs.reshape(-1)
    freq = np.bincount(tok_ids[~tok_test])
    top = np.argsort(-freq)[: args.vocab_classes]
    remap = np.full(max(freq.shape[0], tok_ids.max() + 1), args.vocab_classes, dtype=np.int64)
    remap[top] = np.arange(args.vocab_classes)
    y_tok = remap[tok_ids]

    def sub(mask, n):
        w = np.flatnonzero(mask)
        return rng.choice(w, size=min(n, len(w)), replace=False)

    tr = sub(~tok_test, args.leak_samples * 3)
    te = sub(tok_test, args.leak_samples)
    flat = {l: idx[l].reshape(S * L, k) for l in layers}
    leak1 = {}
    probe_layers = sorted(set([layers[0], layers[len(layers) // 2], layers[-1]]))
    for l in probe_layers:
        Xtr, Xte = multihot(flat[l][tr], E), multihot(flat[l][te], E)
        leak1[f"dom_L{l}"] = bound_with_null(Xtr, y_dom[tr], Xte, y_dom[te], n_dom, rng, n_null=2)
        print("leak1", l, leak1[f"dom_L{l}"], flush=True)
    Xtr = np.concatenate([multihot(flat[l][tr], E) for l in layers], 1)
    Xte = np.concatenate([multihot(flat[l][te], E) for l in layers], 1)
    leak1["dom_all"] = bound_with_null(Xtr, y_dom[tr], Xte, y_dom[te], n_dom, rng)
    print("leak1 dom_all", leak1["dom_all"], flush=True)
    leak1["tok_all"] = bound_with_null(Xtr, y_tok[tr], Xte, y_tok[te], args.vocab_classes + 1, rng, n_null=2,
                                       epochs=40)
    print("leak1 tok_all", leak1["tok_all"], flush=True)
    res["leak1"] = leak1
    save(res, args.out)

    # union coverage
    union = {}
    Ts = [1, 2, 4, 8, 16, 32, 64, 128, 256]
    for T in Ts:
        sizes = []
        for _ in range(400):
            ss = rng.choice(S, size=min(T, S), replace=False)
            pos = rng.integers(0, L, size=len(ss))
            for l in layers:
                sizes.append(len(np.unique(idx[l][ss, pos].reshape(-1))))
        sizes = np.array(sizes)
        union[T] = dict(mean=float(sizes.mean()), p99=float(np.percentile(sizes, 99)), max=int(sizes.max()),
                        saving=float(E / sizes.mean()))
        print("union", T, union[T], flush=True)
    res["union"] = union
    res["union_mean"] = {str(T): union[T]["mean"] for T in Ts}
    save(res, args.out)

    # union leak about a victim's domain
    leakT = {}
    test_pool, train_pool = np.flatnonzero(test_seqs), np.flatnonzero(~test_seqs)
    res["leakT_skipped"] = []
    for T in [2, 8, 32, 64, 128]:
        for steps in [1, 16]:
            if T > len(test_pool) or steps > L:
                res["leakT_skipped"].append(dict(T=T, steps=steps, test_pool=int(len(test_pool))))
                print("leakT skipped", T, steps, "test pool", len(test_pool), flush=True)
                continue

            def draw(pool, n):
                nl = len(layers)
                X = np.zeros((n, steps * nl * E), dtype=np.float32)
                y = np.zeros(n, dtype=np.int64)
                for i in range(n):
                    ss = rng.choice(pool, size=T, replace=False)
                    p0 = rng.integers(0, L - steps + 1)
                    for j, l in enumerate(layers):
                        sel = idx[l][ss, p0 : p0 + steps]  # [T, steps, k]
                        for s in range(steps):
                            u = np.unique(sel[:, s].reshape(-1)).astype(np.int64)
                            X[i, (s * nl + j) * E + u] = 1.0
                    y[i] = dom[ss[0]]
                return X, y

            n = 6000 if steps == 1 else 3000
            Xtr, ytr = draw(train_pool, n)
            Xte, yte = draw(test_pool, n // 3)
            r = bound_with_null(Xtr, ytr, Xte, yte, n_dom, rng)
            r["mlp"] = bound_with_null(Xtr, ytr, Xte, yte, n_dom, rng, n_null=3, hidden=256)
            leakT[f"T{T}_s{steps}"] = r
            res["leakT"] = leakT
            save(res, args.out)
            print("leakT", T, steps, r, flush=True)
    res["leakT"] = leakT
    save(res, args.out)


if __name__ == "__main__":
    main()
