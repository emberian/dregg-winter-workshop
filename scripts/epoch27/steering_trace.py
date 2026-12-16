"""Summarize private steering_trace.rs results. No arrays of activations leave here."""
import json
import sys
from pathlib import Path

import numpy as np

T, D = 12, 5120
LAYERS = (55, 59, 63)
ARMS = ("zero", "sustained", "pulse", "balanced", "single", "random", "strong", "reverse")
NAMES = ("garden", "ice")


def norm(x):
    return np.sqrt(np.sum(x * x))


def pairwise(x):
    i, j = np.triu_indices(T, 1)
    return np.sqrt(np.sum((x[i] - x[j]) ** 2, axis=1))


def geometry(x, y, d):
    e = y - x
    rms = norm(x) / np.sqrt(T)
    centroid = e.mean(axis=0)
    power = np.sum(e * e, axis=1)
    distances = pairwise(x)
    result = {
        "relative_norm": norm(e) / norm(x),
        "pairwise_drift": norm(pairwise(y) - distances) / norm(distances),
        "signed_mean": centroid @ d / rms,
        "max_abs_projection": np.max(abs(e @ d)) / rms,
        "coherence": None,
        "tail_share": None,
        "peak_share": None,
    }
    if power.sum():
        result.update(
            coherence=T * norm(centroid) ** 2 / power.sum(),
            tail_share=power[2:].sum() / power.sum(),
            peak_share=power.max() / power.sum(),
        )
        # Exact variance decomposition in real arithmetic.
        assert np.isclose((norm(e - centroid) / norm(e)) ** 2 + result["coherence"], 1)
    return {k: None if v is None else float(f"{v:.8g}") for k, v in result.items()}


# Products of two residues, plus one residue, fit signed int64.
P = (1 << 31) - 1
POW2 = np.array([pow(2, max(1, e) - 150, P) for e in range(255)], dtype=np.int64)


def encode(x):
    """Map each binary32 dyadic independently to the field, including subnormals."""
    bits = np.asarray(x, dtype="<f4").view("<u4").astype(np.int64)
    exp = (bits >> 23) & 255
    assert not (exp == 255).any()
    mantissa = (bits & ((1 << 23) - 1)) + ((exp != 0).astype(np.int64) << 23)
    return (1 - 2 * (bits >> 31)) * mantissa * POW2[exp] % P


def rank(matrix):
    # Pick a nonzero column per surviving pivot row, then clear it below.
    # No need to put the pivots in increasing column order.
    m = matrix.copy()
    pivots = 0
    for i, row in enumerate(m):
        if not row.any():
            continue
        j = row.argmax()
        pivot = row * pow(int(row[j]), -1, P) % P
        lower = m[i + 1:]
        lower[:] = (lower - lower[:, j:j + 1] * pivot) % P
        pivots += 1
    return pivots


def profile(m):
    assert m.shape == (T, D) and m.dtype == np.int64
    strips = [rank(block) for block in np.split(m, 4, axis=1)]
    full = rank(m)
    assert max(strips) <= full <= sum(strips)
    return {
        "rank": full,
        "strip_ranks": strips,
        "rows": int(m.any(axis=1).sum()),
        "cols": int(m.any(axis=0).sum()),
        "entries": int(np.count_nonzero(m)),
    }


def defect(x, y):
    e = (encode(y) - encode(x)) % P
    # One field reduction can lose information in general. Check this sample.
    assert np.array_equal(e != 0, x != y)
    return profile(e)


def field_stats(arm, delta, clean_down, modified_down, clean_h, modified_h):
    # Intended rank-one update before any rounding against a particular row.
    # In the balanced arm use the exact rational pattern to isolate its structure.
    u = np.ones(T, dtype=np.int64)
    factors = np.ones(T, dtype=np.float32)
    if arm in ("pulse", "balanced", "single"):
        u[:], factors[:] = 0, 0
        u[1], factors[1] = 1, 1
        if arm == "balanced":
            u[2:] = -pow(T - 2, -1, P) % P
            factors[2:] = -1 / (T - 2)
            assert u.sum() % P == 0
    rounded = clean_down.astype(np.float32) + factors[:, None] * delta.astype(np.float32)
    assert np.array_equal(rounded, modified_down)
    return {
        "intended": profile(u[:, None] * encode(delta) % P),
        "ffn_down": defect(clean_down, modified_down),
        "residual": defect(clean_h, modified_h),
    }


def field_controls():
    edge = np.array([0, 1, -1, 2.0**-149, -(2.0**-126), np.finfo(np.float32).max],
                    dtype=np.float32)
    for x, v in zip(edge, encode(edge)):
        a, b = float(x).as_integer_ratio()
        assert v == a * pow(b, -1, P) % P
    m = np.zeros((T, D), dtype=np.int64)
    m[1, 0] = 1
    one = profile(m)
    assert one["rank"] == 1 and one["strip_ranks"] == [1, 0, 0, 0]
    m[1, D // 4] = 1
    m[0] = -m[1] % P
    assert profile(m)["rank"] == 1 and profile(m)["strip_ranks"] == [1, 1, 0, 0]
    m[2, 0] = 1
    assert profile(m)["rank"] == 2
    return one


def heads(path):
    records = {(n, a): [] for n in NAMES for a in ARMS}
    for line in path.read_text().splitlines():
        name, arm, same, t, c, d, y, bits, maxerr, gap, newgap = line.split()
        rows = records[name, arm]
        assert int(t) == len(rows)
        assert same in ("true", "false")
        rows.append((int(c), int(d), int(y), int(bits), float(maxerr),
                     float(gap), float(newgap), same == "true"))
    for (name, arm), rows in records.items():
        assert len(rows) == T and len({r[-1] for r in rows}) == 1
        for base, row in zip(records[name, "zero"], rows):
            assert base[:2] == row[:2] and base[5] == row[5]
            if arm == "zero":
                assert row[7] and row[3] == 0 and row[0] == row[2] and row[5] == row[6]
    return records


def head_stats(rows):
    c, d, y, _, _, gap, new_gap, state_eq = rows[1]
    return {
        "state_bit_equal": state_eq,
        "changed_logits": sum(r[3] for r in rows),
        "changed_tail_logits": sum(r[3] for r in rows[2:]),
        "tail_max_abs": max(r[4] for r in rows[2:]),
        "draw_1": dict(base=c, runner=d, winner=y, gap=gap, new_gap=new_gap),
        "changed_draws": [[i, r[0], r[2]] for i, r in enumerate(rows) if r[0] != r[2]],
    }


def report(path):
    def load(stem):
        a = np.fromfile(path / (stem + ".f32"), dtype="<f4").astype(np.float64)
        assert np.isfinite(a).all()
        return a

    def trace(stem):
        return load(stem).reshape(len(LAYERS), T, D)

    d = load("contrast")
    d /= norm(d)
    # Controls where constant and zero-sum displacements are exact integers.
    x = np.eye(T)
    a = np.ones((T, T))
    unit = a[0] / np.sqrt(T)
    test = geometry(x, x + a, unit)
    assert test["pairwise_drift"] == 0 and test["coherence"] == 1
    a[::2] *= -1
    test = geometry(x, x + a, unit)
    assert test["coherence"] == 0 and test["max_abs_projection"] > 0

    table = heads(path / "probes.tsv")
    coffee = trace("coffee")[0]

    def level(x):
        return float(x.mean(axis=0) @ d / (norm(x) / np.sqrt(T)))

    result = {"draws": T, "layer_order": LAYERS, "coffee_level": level(coffee)}
    result["field"] = {"prime": P, "one_coordinate": field_controls()}
    for name in NAMES:
        base = trace(name)
        down = load(name + "_down").reshape(T, D)
        result[name] = {"clean_level": level(base[0])}
        for arm in ARMS:
            rows = table[name, arm]
            changed = trace(name + "_" + arm)
            if arm in ("pulse", "balanced", "single"):
                assert np.array_equal(base[:, 0], changed[:, 0]) and rows[0][3] == 0
            if arm == "balanced":
                assert rows[:2] == table[name, "pulse"][:2]
            result[name][arm] = {
                **head_stats(rows),
                "field": field_stats(
                    arm, load(name + "_" + arm + "_delta"), down,
                    load(name + "_" + arm + "_down").reshape(T, D),
                    base[0], changed[0],
                ),
                "level": level(changed[0]),
                "layers": [geometry(x, y, d) for x, y in zip(base, changed)],
            }
    return result


if __name__ == "__main__":
    print(json.dumps(report(Path(sys.argv[1])), indent=2, allow_nan=False))
