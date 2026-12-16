"""Exercise the ChunkBuf DecayedEF inverse on synthetic 27B geometry.

See hfhss/lean/Hfhss/ChunkInverse.lean for the integer proof. This does
not capture a real model's decay distribution or run the network. Keep
g and the completed update factors separately. Exact, non-jittered,
non-overflowing signed arithmetic is essential. Use Python with NumPy.
"""

from collections import Counter

import numpy as np

S = 1 << 20
D = 128
W = 8
LAYERS = 48
HEADS = 48
N = LAYERS * HEADS * D * D


def rnd(x):
    return (x + S // 2) >> 20


def forward(m, r, g, u):
    # Mirrors layer_rns.rs::flush_chunk including its two distinct rounds.
    t = u + m * g + rnd(r * g)
    v = rnd(t)
    return v, t - v * S


def inverse(m, r, g, u, b, tag):
    if not g:
        raise ValueError("zero decay needs a checkpoint")
    scale = 1 << b
    y = m * S + r - u
    old = tag + scale * ((S * y + S // 2 - 1 - g * tag) // (g * scale))
    return rnd(old), old - rnd(old) * S


def main():
    rng = np.random.default_rng(20261216)
    widths = Counter()
    entries = 0
    # Each synthetic head gets one of six illustrative chunk decay levels.
    # Ranges keep all NumPy products, including the inverse, within int64.
    for layer in range(LAYERS):
        for h in range(HEADS):
            a = [1, 0.99, 0.9, 0.75, 0.5, 0.25][(h + layer) % 6]
            g = S
            for _ in range(W):
                g = rnd(g * round(a * S))
            b = 21 - g.bit_length()
            widths[b] += 1
            m = rng.integers(-(1 << 18), 1 << 18, size=(D, D))
            r = rng.integers(-S // 2, S // 2, size=(D, D))
            k = rng.integers(-1024, 1024, size=(W, D))
            dt = rng.integers(-4096, 4096, size=(W, D))
            u = (k.T @ dt) << 6  # dt is the rounded, decayed write vector
            v, t = forward(m, r, g, u)
            tag = r % (1 << b)
            mm, rr = inverse(v, t, g, u, b, tag)
            assert np.array_equal(m, mm) and np.array_equal(r, rr)
            entries += m.size
    assert entries == N
    # Zero decay discards all state. Half decay loses one low bit at ties.
    assert forward(2, 0, 0, 10) == forward(-1, 500, 0, 10)
    assert forward(0, 0, S // 2, 0) == forward(0, -1, S // 2, 0)
    # Even a one-unit error in a retained U can change the recovered state.
    assert inverse(*forward(2, -3, S, 5), S, 6, 0, 0) != (2, -3)
    print("roundtrips", entries, "heads_by_width", sorted(widths.items()))
    print(
        "matrix_backup_bytes",
        16 * N,
        "tag_bytes_if_packed",
        sum(b * n for b, n in widths.items()) * D * D // 8,
    )
    print("zero_decay, sign/tie, wrong_update controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the checks require assertions")
    main()
