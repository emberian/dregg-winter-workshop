"""Train integer-checked Kronecker mixers and test separable challenges.

Run with python3 -B scripts/epoch27/proof_arch.py [digits.csv.gz]. Only NumPy
and a local file for the optional training arm are required. See cox-architecture.md.
The verifier sees all preactivation tensors and public weights. Deterministic
pseudorandom test challenges stand in for fresh verifier randomness after receipt.
"""

import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from plan import BONSAI

P = 2**31 - 1
DATA_SHA = "09f66e6debdee2cd2b5ae59e0d6abbb73fc2b0e0185d2e1957e9ebb51e23aa22"


def field_dot(a, b):
    """Split one operand before the int64 reduction, even on hostile residues."""
    assert a.shape[-1] <= 65535 and a.dtype == b.dtype == np.int64
    x, z = a % P, b % P
    lo = (x @ (z & 65535)) % P
    hi = (x @ (z >> 16)) % P
    return (lo + (hi << 16)) % P


def factor_forward(x, left, right):
    # Minimize the two-GEMM chain cost. No rounding between factors.
    u, a = left.shape[1:]
    b, v = right.shape[1:]
    if u * b * (a + v) <= a * v * (b + u):
        return sum((l @ x) @ r for l, r in zip(left, right, strict=True))
    return sum(l @ (x @ r) for l, r in zip(left, right, strict=True))


def check(x, y, left, right, rng):
    """Check all samples, without opening a factor intermediate or expanding W."""
    m, a, b = x.shape
    k, u, a2 = left.shape
    k2, b2, v = right.shape
    assert (k, a, b) == (k2, a2, b2)
    if y.shape != (m, u, v) or y.dtype != np.int64:
        return False
    if y.min() < -(P // 2) or y.max() > P // 2:
        return False
    t, r, s = [rng.integers(0, P, n, dtype=np.int64) for n in (m, u, v)]
    xx = field_dot(t, x.reshape(m, -1)).reshape(a, b)
    yy = field_dot(t, y.reshape(m, -1)).reshape(u, v)
    actual = field_dot(field_dot(r, yy), s)
    predicted = 0
    for l, h in zip(left, right, strict=True):
        ar, bs = field_dot(r, l), field_dot(h, s)
        predicted += int(field_dot(field_dot(ar, xx), bs))
    return actual == predicted % P


def factors(n):
    a = max(i for i in range(1, math.isqrt(n) + 1) if n % i == 0)
    return a, n // a


def control():
    # Test a public multilinear-extension weight query on nonsquare,
    # separately padded axes against the explicitly expanded dense tensor.
    rng = np.random.default_rng(528)
    for _ in range(32):
        a, b, u, v = 5, 7, 9, 6
        left = rng.integers(-7, 8, (2, u, a), dtype=np.int64)
        right = rng.integers(-7, 8, (2, b, v), dtype=np.int64)
        aa, bb, ii, jj = [
            beta(n, rng.integers(0, P, (n - 1).bit_length())) for n in (a, b, u, v)
        ]
        small = (
            sum(
                int(field_dot(field_dot(ii, l), aa))
                * int(field_dot(field_dot(bb, r), jj))
                for l, r in zip(left, right, strict=True)
            )
            % P
        )
        w = np.einsum("kia,kbj->abij", left, right).reshape(a * b, u * v)
        x = (aa[:, None] * bb) % P
        y = (ii[:, None] * jj) % P
        assert small == field_dot(field_dot(x.ravel(), w), y.ravel())
    # A provider who sees the row challenge before sending a boundary
    # can make a nonzero edit in the kernel, regardless of column challenge.
    x = rng.integers(-511, 512, (2, a, b), dtype=np.int64)
    y = factor_forward(x, left, right)
    stale = 31
    t = np.random.default_rng(stale).integers(0, P, len(x), dtype=np.int64)
    for row, delta in enumerate((t[1], -t[0])):
        y[row, 0, 0] = (y[row, 0, 0] + delta + P // 2) % P - P // 2
    assert check(x, y, left, right, np.random.default_rng(stale))
    assert not check(x, y, left, right, rng)
    # Even a fresh challenge misses a +p alias without a canonical lift.
    y = factor_forward(x, left, right)
    y[0, 0, 0] += P
    assert not check(x, y, left, right, rng)


def beta(n, point):
    """MSB-first multilinear weights, dropping the zero-padded tail."""
    if n <= 0 or len(point) != (n - 1).bit_length():
        raise ValueError("axis size or query dimension")
    x = np.ones(1, dtype=np.int64)
    for t in point:
        r = int(t) % P
        x = np.stack((x * (1 - r), x * r), axis=1).ravel() % P
    return x[:n]


class KronBank:
    """Public synthetic operators W[l,c,i,j,a,b] = sum_k L[l,c,k,i,a] R[l,c,k,b,j].

    Only the outer subaxes i,a are padded. Flattened vectors retain their
    ordinary ordering, with zero tail entries. All public APIs use M31.
    """

    def __init__(self, layers, branches, out_uv, in_ab, rank=2, seed=1):
        u, v = out_uv
        a, b = in_ab
        if (
            branches not in (1, 2)
            or layers < 1
            or layers & (layers - 1)
            or min(u, v, a, b, rank) < 1
            or v & (v - 1)
            or b & (b - 1)
        ):
            raise ValueError(
                "power-of-two layer count, inner axes and branch count required"
            )
        if max(u, v, a, b, layers) > 65535 or rank * a * b * 49 * (P - 1) > 2**63 - 1:
            raise ValueError("int64 bound")
        self.shape = layers, branches, u, v, a, b
        self.inp = 1 << (a * b - 1).bit_length()
        self.out = 1 << (u * v - 1).bit_length()
        rng = np.random.default_rng(seed)
        self.left = rng.integers(-7, 8, (layers, branches, rank, u, a), dtype=np.int64)
        self.right = rng.integers(-7, 8, (layers, branches, rank, b, v), dtype=np.int64)

    def apply(self, layer, x):
        _, branches, u, v, a, b = self.shape
        assert (
            x.dtype == np.int64
            and x.shape[1] == self.inp
            and x.min() >= 0
            and x.max() < P
        )
        y = np.zeros((len(x), branches, self.out), dtype=np.int64)
        xx = x[:, : a * b].reshape(-1, a, b)
        for branch in range(branches):
            z = factor_forward(xx, self.left[layer, branch], self.right[layer, branch])
            y[:, branch, : u * v] = z.reshape(len(x), -1) % P
        return y

    def _project(self, point):
        _, c, u, v, _, _ = self.shape
        i = c - 1
        j = i + (u - 1).bit_length()
        mix = beta(c, point[:i])
        left = field_dot(beta(u, point[i:j]), self.left)
        right = field_dot(self.right, beta(v, point[j:]))
        return mix, left, right

    def project(self, point):
        layers, _, _, _, a, b = self.shape
        mix, left, right = self._project(point)
        # Reduction over rank before branch mixing avoids multiplying
        # two challenge weights with an unreduced product.
        raw = ((left[..., :, None] * right[..., None, :]) % P).sum(axis=2) % P
        folded = field_dot(mix, raw.reshape(layers, len(mix), a * b))
        out = np.zeros((layers, self.inp), dtype=np.int64)
        out[:, : a * b] = folded
        return out.ravel().tolist()

    def open(self, point):
        layers, c, u, v, a, b = self.shape
        i = (layers - 1).bit_length()
        j = i + (c - 1) + (u * v - 1).bit_length()
        k = j + (a - 1).bit_length()
        mix, left, right = self._project(point[i:j])
        l = field_dot(left, beta(a, point[j:k]))
        r = field_dot(right, beta(b, point[k:]))
        pairs = ((l * r) % P).sum(axis=2) % P
        return int(field_dot(beta(layers, point[:i]), field_dot(pairs, mix)))

    def dense(self):
        layers, c, u, v, a, b = self.shape
        if layers * c * self.inp * self.out > 2**20:
            raise ValueError("tiny dense oracle controls only")
        w = np.zeros((layers, c, self.out, self.inp), dtype=np.int64)
        m = np.einsum("lckia,lckbj->lcijab", self.left, self.right)
        w[:, :, : u * v, : a * b] = m.reshape(layers, c, u * v, a * b) % P
        return tuple(w.ravel().tolist())


def bank_control():
    """Check both public oracles against explicitly expanded, padded tables."""
    rng = np.random.default_rng(91)
    for c in (1, 2):
        w = KronBank(4, c, (5, 4), (3, 4))
        dense = np.array(w.dense()).reshape(4, c, w.out, w.inp)
        xx = rng.integers(0, P, (2, w.inp), dtype=np.int64)
        for layer in range(4):
            result = field_dot(dense[layer], xx.T).transpose(2, 0, 1)
            assert np.array_equal(w.apply(layer, xx), result)
        for _ in range(8):
            point = rng.integers(0, P, 2 + (c - 1) + 5 + 4).tolist()
            full = field_dot(beta(dense.size, point), dense.ravel())
            assert w.open(point) == full
            projected = np.stack(
                [
                    field_dot(beta(c * w.out, point[2:-4]), v.reshape(-1, w.inp))
                    for v in dense
                ]
            )
            assert w.project(point[2:-4]) == projected.ravel().tolist()


def adjoint_budget():
    """Account only for model-specific products in the adjoint chain."""
    stats = dict.fromkeys(
        ["dense_weights", "factors", "project", "open", "macs_per_position"], 0
    )
    layers, rank = 64, 2
    for u, v, a, b, c in [(136, 128, 80, 64, 2), (80, 64, 136, 128, 1)]:
        n = rank * (u * a + v * b)
        stats["dense_weights"] += layers * c * u * v * a * b
        stats["factors"] += layers * c * n
        stats["project"] += layers * c * (n + rank * a * b + a * b)
        stats["open"] += layers * c * (n + rank * (a + b + 1) + 1) + layers
        stats["macs_per_position"] += (
            layers * c * rank * min(u * b * (a + v), a * v * (b + u))
        )
    return stats


def geometry():
    """Nine independent positions, all 256 trunk shapes and readout."""
    rng = np.random.default_rng(448)
    probe = np.random.default_rng(8994)
    m, k = 9, 2
    stats = dict.fromkeys(
        [
            "matrices",
            "dense_weights",
            "factors",
            "dense_macs",
            "factor_macs",
            "factor_check",
            "dense_check",
            "folded_factor_replay",
            "boundary_words",
        ],
        0,
    )
    for d, n in (*BONSAI, (5120, 248320)):
        a, b = factors(d)
        u, v = factors(n)
        # Signed 10-bit activations, narrow signed factors, no field aliases.
        assert k * d * 511 * 7 * 7 < P // 2
        x = rng.integers(-511, 512, (m, a, b), dtype=np.int64)
        left = rng.integers(-7, 8, (k, u, a), dtype=np.int64)
        right = rng.integers(-7, 8, (k, b, v), dtype=np.int64)
        # Float64 here evaluates integers exactly. Even the absolute sum bound
        # across all terms is <2^30, and each first-stage sum is smaller.
        y = factor_forward(
            x.astype(float), left.astype(float), right.astype(float)
        ).astype(np.int64)
        assert check(x, y, left, right, probe)
        y[-1, -1, -1] += 1
        assert not check(x, y, left, right, probe)
        stats["matrices"] += 1
        stats["dense_weights"] += d * n
        stats["factors"] += k * (u * a + b * v)
        stats["dense_macs"] += m * d * n
        cost = k * min(u * b * (a + v), a * v * (b + u))
        stats["factor_macs"] += m * cost
        stats["folded_factor_replay"] += m * (d + n) + cost
        stats["factor_check"] += (
            m * (d + n) + u * v + v + k * (u * a + b * v + a * b + b)
        )
        # Dense uses only t, checking all coordinates in the folded output.
        stats["dense_check"] += m * (d + n) + d * n
        stats["boundary_words"] += m * n
    assert stats["matrices"] == 257
    print(json.dumps(stats))


def expanded(a, b):
    if a.ndim == 2:
        return a @ b
    return np.einsum("kia,kbj->abij", a, b).reshape(64, 64)


def train(x, y, rank, seed, low_rank):
    """Train two clipped hidden layers and a common dense readout with Adam."""
    init = np.random.default_rng(seed)
    weights = []
    for _ in range(2):
        if low_rank:
            weights.extend(
                [
                    init.normal(size=shape) * (2 / (64 * rank)) ** 0.25
                    for shape in ((64, rank), (rank, 64))
                ]
            )
        elif rank:
            weights.extend(
                [
                    init.normal(size=(rank, 8, 8)) * (2 / (64 * rank)) ** 0.25
                    for _ in range(2)
                ]
            )
        else:
            weights.append(init.normal(size=(64, 64)) * math.sqrt(2 / 64))
    weights.append(np.random.default_rng(seed + 100).normal(size=(64, 10)) / 8)
    means = [np.zeros_like(w) for w in weights]
    squares = [np.zeros_like(w) for w in weights]
    shuffle = np.random.default_rng(seed + 200)
    step = 0
    for epoch in range(40):
        lr = 0.01 if epoch < 30 else 0.002
        for batch in np.array_split(shuffle.permutation(len(x)), 12):
            step += 1
            w1, w2 = (
                (expanded(*weights[:2]), expanded(*weights[2:4]))
                if rank
                else weights[:2]
            )
            z1 = x[batch] @ w1
            h1 = z1.clip(0, 3)
            z2 = h1 @ w2
            h2 = z2.clip(0, 3)
            logits = h2 @ weights[-1]
            e = np.exp(logits - logits.max(axis=1, keepdims=True))
            g = e / e.sum(axis=1, keepdims=True)
            g[np.arange(len(batch)), y[batch]] -= 1
            g /= len(batch)
            g2 = (g @ weights[-1].T) * ((z2 > 0) & (z2 < 3))
            g1 = (g2 @ w2.T) * ((z1 > 0) & (z1 < 3))
            grads = []
            for i, dw in enumerate([x[batch].T @ g1, h1.T @ g2]):
                if low_rank:
                    grads.extend([dw @ weights[2 * i + 1].T, weights[2 * i].T @ dw])
                elif rank:
                    dw = dw.reshape(8, 8, 8, 8)
                    grads.extend(
                        [
                            np.einsum("abij,kbj->kia", dw, weights[2 * i + 1]),
                            np.einsum("abij,kia->kbj", dw, weights[2 * i]),
                        ]
                    )
                else:
                    grads.append(dw)
            grads.append(h2.T @ g)
            for w, d, mu, var in zip(weights, grads, means, squares, strict=True):
                mu *= 0.9
                mu += 0.1 * d
                var *= 0.999
                var += 0.001 * d * d
                w -= (
                    lr
                    * math.sqrt(1 - 0.999**step)
                    / (1 - 0.9**step)
                    * mu
                    / (np.sqrt(var) + 1e-8)
                )
    return weights


def quantized(w):
    return np.rint(w * 64).clip(-127, 127).astype(np.int64)


def evaluate(weights, x, rank, low_rank):
    # All hidden outputs use identical rounding and clipping at scale 64.
    qweights = list(map(quantized, weights))
    x = np.rint(x * 64).astype(np.int64)
    assert np.max(np.abs(x)) <= 64
    opened = []
    scale = 64**2 if rank else 64
    for i in range(2):
        if rank:
            a, b = qweights[2 * i : 2 * i + 2]
            assert 192 * 64 * rank * 127**2 < P // 2
            z = (
                (x @ a) @ b
                if low_rank
                else factor_forward(x.reshape(-1, 8, 8), a, b).reshape(-1, 64)
            )
            assert np.array_equal(z, x @ expanded(a, b))
        else:
            z = x @ qweights[i]
        opened.append(z)
        x = ((z + scale // 2) // scale).clip(0, 192)
    return opened, (x @ qweights[-1]).argmax(axis=1)


def verify(weights, x, opened, ids, probe):
    """Rebuild all nonlinearities and the public head on the verifier."""
    a, b, c, d, head = map(quantized, weights)
    x = np.rint(x * 64).astype(np.int64)
    for z, (left, right) in zip(opened, [(a, b), (c, d)], strict=True):
        if not check(x.reshape(-1, 8, 8), z.reshape(-1, 8, 8), left, right, probe):
            return False
        x = ((z + 2048) // 4096).clip(0, 192)
    return np.array_equal(ids, (x @ head).argmax(axis=1))


def digits(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == DATA_SHA
    data = np.loadtxt(path, delimiter=",", dtype=np.int64)
    assert data.shape == (1797, 65)
    train_ids, test_ids = np.split(
        np.random.default_rng(815).permutation(len(data)), [1437]
    )
    x, y = data[:, :64] / 16, data[:, 64]
    probe = np.random.default_rng(2346)
    for rank, low_rank in [
        (0, False),
        *[(k, kind) for k in (1, 2, 4) for kind in (True, False)],
    ]:
        hits = []
        for seed in (1, 2, 3):
            weights = train(x[train_ids], y[train_ids], rank, seed, low_rank)
            samples = x[test_ids]
            trace, ids = evaluate(weights, samples, rank, low_rank)
            hits.append(int(np.sum(ids == y[test_ids])))
            if rank and not low_rank:
                assert verify(weights, samples, trace, ids, probe)
                assert not verify(weights, samples, trace, (ids + 1) % 10, probe)
                # Produce a fully coherent trace for a different model.
                other = [w.copy() for w in weights]
                other[0][0, 0, 0] += 1 / 64
                modified, new_ids = evaluate(other, samples, rank, low_rank)
                assert verify(other, samples, modified, new_ids, probe)
                assert not verify(weights, samples, modified, new_ids, probe)
                # A hidden change erased by the ReLU must still be caught.
                j = tuple(np.argwhere(trace[0] < 0)[0])
                trace[0][j] -= 1
                assert not verify(weights, samples, trace, ids, probe)
        print(
            json.dumps(
                {
                    "family": "low_rank" if low_rank else "kron" if rank else "dense",
                    "terms": rank,
                    "parameters": sum(w.size for w in weights),
                    "hits": hits,
                    "of": len(test_ids),
                }
            ),
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit(__doc__)
    control()
    bank_control()
    print(json.dumps({"adjoint": adjoint_budget()}))
    if len(sys.argv) == 2:
        digits(Path(sys.argv[1]))
    geometry()
