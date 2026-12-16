"""Readout distillation under a measured equilibrium radius on WikiText-2.

Training and quality statistics use floats. Winner checks and independent
active-set oracles use integers. No network, cryptographic proof or secrecy.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "ARROW_IO_THREADS"):
    os.environ[key] = "1"
import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq

pa.set_cpu_count(1)
pa.set_io_thread_count(1)
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from equilibrium_gap import M, N, support_inverse, reference

REV = "b08601e04326c79dfdd32d625aee71d232d685c3"
ROOT = Path("~/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots").expanduser()
DIGESTS = {
    "train": "e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7",
    "test": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
}
K, BLOCKS, TICKS, Q = 27, 4, 4, 512
ROWS = np.arange(K*K)
MATRIX = np.array(M)


def load(root, split):
    path = root / f"{split}-00000-of-00001.parquet"
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGESTS[split]:
        raise ValueError(f"unexpected WikiText-2 file {path}")
    text = pq.read_table(path, columns=["text"], use_threads=False)["text"].to_pylist()
    s = re.sub("[^a-z]+", " ", " ".join(text).lower()).strip()
    ids = np.frombuffer(s.encode(), dtype=np.uint8).astype(np.int64)
    ids = np.where(ids == 32, 0, ids-96)
    ctx = ids[:-2]*K + ids[1:-1]
    counts = np.bincount(ctx*K+ids[2:], minlength=K**3).reshape(K*K, K)
    return counts, ctx


def fixture():
    # Fixed two-character additive embedding. Solve each of four blocks exactly.
    rng = np.random.default_rng(16027)
    a, c = rng.integers(-16, 17, (2, K, BLOCKS, N))
    b = (a[:, None]+c[None, :]).reshape(-1, BLOCKS, N)
    invs = [support_inverse(mask) for mask in range(1 << N)]
    den = math.lcm(*(inv[-1] for inv in invs))
    rows = []
    for row in b.reshape(-1, N):
        x, d = reference(row.tolist(), invs)
        rows.append([v*(den//d) for v in x])
    xs = np.array(rows).reshape(b.shape)
    slack = xs @ MATRIX.T - den*b
    assert xs.min() >= 0 and slack.min() >= 0 and not (xs*slack).any()
    return b, xs.reshape(K*K, -1), den


def proposal(b, steps):
    rhs = TICKS*b
    y = np.zeros_like(rhs)
    for _ in range(steps):
        y = np.maximum(0, (8*y - y @ MATRIX.T + rhs + 4)//8)
    # One fresh operator call. No iteration trace is used below.
    h = np.maximum(0, 4*y - y @ MATRIX.T + rhs)
    d = (h*h - 8*y*rhs).sum(axis=(1, 2))
    assert y.max() < 128 and h.max() < 512 and 0 < d.min()
    return y.reshape(K*K, -1), h.reshape(K*K, -1), d


def features(x):
    return np.column_stack((x/8, np.ones(len(x))))


def softmax(logits):
    exp = np.exp(logits-logits.max(axis=1, keepdims=True))
    return exp/exp.sum(axis=1, keepdims=True)


def penalty_grad(w, center, radius, p, target, mode):
    """Worst rival, soft hinge at 1.15. Differentiate the denominator too."""
    logits = center @ w.T
    margin = logits[ROWS, target, None] - logits
    linear = w[:, :-1]
    norms = np.linalg.norm(linear[:, None] - linear[None, :], axis=2)
    np.fill_diagonal(norms, 1)
    scale = radius[:, None]*norms[target]
    if mode == "raw":
        scale = np.ones_like(scale)
    ratios = margin/scale
    ratios[ROWS, target] = np.inf
    rival = ratios.argmin(axis=1)
    u = ratios[ROWS, rival]
    grad = -p/(1+np.exp(np.clip(5*(u-1.15), -100, 100)))
    gl = np.zeros_like(logits)
    gl[ROWS, target] = grad/scale[ROWS, rival]
    gl[ROWS, rival] = -gl[ROWS, target]
    g = gl.T @ center
    if mode != "raw":
        ng = -grad*u/norms[target, rival]**2
        diff = ng[:, None]*(linear[target]-linear[rival])
        np.add.at(g[:, :-1], target, diff)
        np.add.at(g[:, :-1], rival, -diff)
        # Euler's identity. The auxiliary loss is invariant to positive scaling.
        assert abs(float((w*g).sum())) < 1e-9
    return g


def project(w, x, target, sweeps):
    """Correct the worst violated winner halfspaces. Final integer check decides."""
    req = np.abs(x).sum(axis=1)/Q
    norm2 = (x*x).sum(axis=1)
    for _ in range(sweeps):
        z = x @ w.T
        z[ROWS, target] -= req
        rival = z.argmax(axis=1)
        for j in ROWS[rival != target]:
            t, r = target[j], rival[j]
            deficit = req[j] - (w[t]-w[r]) @ x[j]
            if deficit > 0:
                update = x[j]*(deficit/(2*norm2[j]))
                w[t] += update
                w[r] -= update


def fit(counts, x, center, radius, teacher=None, weight=0, mode="local"):
    q = counts/counts.sum()
    p = q.sum(axis=1)
    w = np.zeros((K, x.shape[1]))
    if teacher is not None:
        w = teacher/Q
        q = p[:, None]*softmax(x @ w.T)
        target = (x @ w.T).argmax(axis=1)
        if mode == "mean":
            radius = np.full_like(radius, p @ radius)
    m = v = 0
    for i in range(1, 251):
        g = (p[:, None]*softmax(x @ w.T)-q).T @ x
        if teacher is not None:
            g += weight*penalty_grad(w, center, radius, p, target, mode)
        m = .9*m + .1*g
        v = .999*v + .001*g*g
        step = (.07 if teacher is None else .015)*(1-.97*i/250)
        w -= step*m/np.sqrt(1e-14+v)*np.sqrt(1-.999**i)/(1-.9**i)
        if mode == "projected" and i % 5 == 0:
            project(w, x, target, 4)
    if mode == "projected":
        project(w, x, target, 80)
    return np.rint(w*Q).astype(np.int64)


def scores(w, x, den):
    return x @ w[:, :-1].T + (8*den)*w[:, -1]


def certify(w, proposal):
    # For this fixture |w| < 4096, h < 512, d < 2^24. Both sides fit int64.
    assert abs(w).max() < 4096
    y, h, d = proposal
    assert d.max() < 2**24
    z = scores(w, h, 4*TICKS)
    top = z.argmax(axis=1)
    gap = z[ROWS, top, None] - z
    diff = w[:, None, :-1] - w[None, :, :-1]
    norm2 = (diff*diff).sum(axis=2)
    passes = (gap > 0) & (gap*gap > d[:, None]*norm2[top])
    passes[ROWS, top] = True
    cert = passes.all(axis=1)
    raw_top = scores(w, y, TICKS).argmax(axis=1)
    assert (raw_top[cert] == top[cert]).all()
    return cert, raw_top


def rollout(ans, cert):
    # Every possible initial context. On abstention continue with exact fallback.
    ctx = ROWS.copy()
    accepted = []
    seen = np.zeros((len(ctx), len(ctx)), dtype=bool)
    for _ in range(64):
        seen[ROWS, ctx] = True
        accepted.append(cert[ctx])
        ctx = (ctx % K)*K + ans[ctx]
    return np.array(accepted).T, seen.sum(axis=1)


def evaluate(w, solution, counts, teacher, witness):
    xs, den = solution
    exact = scores(w, xs, den)
    ans = exact.argmax(axis=1)
    cert, approx = certify(w, witness)
    assert np.all(ans[cert] == approx[cert])
    assert np.all((exact.max(axis=1, keepdims=True) == exact)[cert].sum(axis=1) == 1)
    same = ans == scores(teacher, xs, den).argmax(axis=1)
    freq = counts.sum(axis=1)
    paths, unique = rollout(ans, cert)
    def total(mask):
        return int(freq @ mask)
    return dict(norm=round(float(np.linalg.norm(w/Q)), 4),
                bpc=round(float(-(np.log2(softmax(exact/(8*den*Q)))*counts).sum()/counts.sum()), 6),
                correct=int(counts[ROWS, ans].sum()), teacher=total(same),
                contexts_changed=int((~same).sum()),
                approximate_wrong=total(ans != approx), certified=total(cert),
                certified_teacher=total(cert & same),
                certified_correct=int(counts[ROWS, ans][cert].sum()),
                rollout64_all=total(paths.all(axis=1)),
                rollout64_unique=round(total(unique)/int(freq.sum()), 4),
                rollout64_mean=round(total(paths.sum(axis=1))/int(freq.sum()), 4))


def transport(ctx, b, xs, den):
    c = ctx[:64*1024].reshape(-1, 64)
    b = b.reshape(K*K, -1)
    delta = b[c[:, 1:]] - b[c[:, :1]]
    flips = ((xs[c[:, 1:]] > 0) != (xs[c[:, :-1]] > 0)).sum(axis=-1)
    ranks = np.linalg.matrix_rank(delta.astype(float))
    assert (MATRIX @ MATRIX.T == 11*np.eye(N)).all() and den % 11 == 0
    shift = (delta.reshape(-1, N) @ MATRIX).reshape(delta.shape)
    transported = xs[c[:, :1]] + (den//11)*shift
    feasible = (transported >= 0).all(axis=2)
    repeat = c[:, 1:] == c[:, :1]
    return dict(p=[5, 50, 95], blocks=len(c), differences=feasible.size,
                rank=np.percentile(ranks, [5, 50, 95]).tolist(),
                adjacent_flips=np.percentile(flips, [5, 50, 95]).tolist(),
                feasible=int(feasible.sum()), repeats=int(repeat.sum()),
                feasible_changed=int((feasible & ~repeat).sum()))


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / REV / "wikitext-2-raw-v1"
    train, _ = load(root, "train")
    b, xs, den = fixture()
    witnesses = {k: proposal(b, k) for k in (8, 16)}
    for _, h, d in witnesses.values():
        assert (((h*den - (4*TICKS)*xs)**2).sum(axis=1) <= den*den*d).all()
    _, h, d = witnesses[8]
    x, center, radius = features(xs/den), features(h/(4*TICKS)), np.sqrt(d)/(4*TICKS*8)
    base = fit(train, x, center, radius)
    heads = {"base": base, "double": 2*base}
    for mode in ("local", "mean", "raw"):
        for weight in (.01, .03, .1, .3, 1.):
            heads[f"{mode}_{weight:g}"] = fit(train, x, center, radius, base, weight, mode)
    for weight in (.3, 1.):
        w = fit(train, x, center, radius, base, weight, "projected")
        assert np.array_equal(*[scores(a, xs, den).argmax(axis=1) for a in (base, w)])
        heads[f"projected_{weight:g}"] = w
    prior = np.zeros_like(base)
    prior[:, -1] = np.rint(Q*np.log(train.sum(axis=0)/train.sum()))
    heads["prior"] = prior
    test, ctx = load(root, "test")
    rows = {}
    for k, witness in witnesses.items():
        for name, w in heads.items():
            if k == 16 and name not in ("base", "local_0.3", "projected_0.3", "projected_1"):
                continue
            rows[f"{name}_{k}"] = evaluate(w, (xs, den), test, base, witness)
        assert np.array_equal(*[certify(w, witness)[0] for w in (base, 2*base)])
    print(json.dumps(dict(revision=REV, numpy=np.__version__, pyarrow=pa.__version__,
                          train=int(train.sum()), test=int(test.sum()),
                          count_trigram_correct=int(test[ROWS, train.argmax(axis=1)].sum()),
                          transport=transport(ctx, b, xs, den), heads=rows), indent=2))


if __name__ == "__main__":
    main()
