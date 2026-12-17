"""Can one private request cover unknown future rows?

Python 3.10+, NumPy. Public seeded arithmetic tests. Stock costs use recorded
M31 ranks, without replaying any private inputs or fetching a checkpoint.
"""

import csv
import json
import sys
from pathlib import Path

import numpy as np
from public_placement import CSV, HEAD, shapes

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ports import F, L, P, columns

ROWS = WIDTH = 64
PROBES = 9


def rank(x):
    return len(columns(x)[0])


def feedback(y):
    """A scalar per row, determined by all centered rectified coordinates."""
    return np.where(y <= P // 2, y, 0).sum(axis=1) % P


def basis(a, b, first):
    # Select directions before the actual scalar z is available.
    if first:
        return np.stack((b, a))
    return np.stack((b * b, 2 * b * a, a * a)) % P


def coefficients(z, first):
    rows = [np.ones_like(z), z]
    if not first:
        rows.append(z * z % P)
    return np.stack(rows, axis=1)


def direct(ws, av, bv, initial, *, reset):
    """No symbolic factorization. Return the full independent reference."""
    z = initial
    trace = []
    x = (z[:, None] * av[0] + bv[0]) % P
    for i, w in enumerate(ws):
        y = x @ w % P
        trace.append((x, y))
        if reset and i + 1 < L:
            z = feedback(y)
            x = (z[:, None] * av[i + 1] + bv[i + 1]) % P
            x = x * x % P
        else:
            x = y * y % P
    return trace


def control():
    rng = np.random.default_rng(14302)
    ws = rng.integers(-1, 2, size=(L, WIDTH, WIDTH), dtype=F)
    av, bv = rng.integers(P, size=(2, L, WIDTH), dtype=F)
    initial = rng.choice(P, size=ROWS, replace=False)
    # Buyer prepares from public weights. Masks and probes are secret
    # in the proposed protocol. The seed here only exercises the algebra.
    stock, requests = [], []
    for i, w in enumerate(ws):
        directions = basis(av[i], bv[i], i == 0)
        mask = rng.integers(P, size=directions.shape, dtype=F)
        probe = rng.integers(P, size=(WIDTH, PROBES), dtype=F)
        stock.append((mask @ w % P, probe, w @ probe % P))
        requests.append((directions + mask) % P)

    # Only a single batch touches the remote weights.
    replies = [r @ w % P for r, w in zip(requests, ws, strict=True)]

    def accepted():
        for request, reply, (_, probe, image) in zip(
            requests, replies, stock, strict=True
        ):
            if (
                reply.shape != request.shape
                or reply.dtype != F
                or np.any((reply < 0) | (reply >= P))
            ):
                return False
            if np.any((reply @ probe - request @ image) % P):
                return False
        return True

    assert accepted()
    for i in (0, L // 2, L - 1):
        honest = replies[i][-1, 0]
        replies[i][-1, 0] = (honest + 1) % P
        assert not accepted()
        replies[i][-1, 0] = honest + P
        assert not accepted()
        replies[i][-1, 0] = honest
    assert accepted()

    def solve(drop_layer=None):
        z, trace = initial, []
        for i, (reply, (pad_image, _, _)) in enumerate(
            zip(replies, stock, strict=True)
        ):
            outs = (reply - pad_image) % P
            if i == drop_layer:
                outs[-1] = 0
            y = coefficients(z, i == 0) @ outs % P
            trace.append(y)
            z = feedback(y)
        return trace

    reference = direct(ws, av, bv, initial, reset=True)
    for (x, y), actual, req in zip(reference, solve(), requests, strict=True):
        assert np.array_equal(y, actual)
        assert rank(x) == len(req)
    wrong = solve(drop_layer=L // 2)
    changed_ids = np.count_nonzero(
        wrong[-1].argmax(axis=1) != reference[-1][1].argmax(axis=1)
    )
    assert changed_ids > 0
    r = sum(map(len, requests))
    print(
        f"known_directions rows={r} direct_rows={L * ROWS} matched_values={L * ROWS * WIDTH}"
        f" dropped_direction_changed_ids={changed_ids} rejected_edits=6"
    )
    print(
        f"worker_macs={r * WIDTH**2} clear_macs={L * ROWS * WIDTH**2}"
        f" reconstruction_macs={r * ROWS * WIDTH} probe_setup_macs={PROBES * L * WIDTH**2}"
        f" probe_check_macs={2 * r * WIDTH * PROBES} packed_payload_B={4 * r * WIDTH}"
    )

    # Same first inputs and weights. Carry the full squared vector instead.
    other = direct(ws, av, bv, initial, reset=False)
    assert np.array_equal(other[0][1], reference[0][1])
    observed = [rank(x) for x, _ in other]
    assert observed == [min(WIDTH, ROWS, 1 + 2**i) for i in range(L)]
    print(
        f"full_feedback ranks={observed[:7]} remaining_full={L - 7} oracle_rows={sum(observed)}"
    )
    # One unknown position with a menu of future private scalar choices.
    # A basis valid for the whole menu must span the union of its directions.
    # Compare the same menu with a direction set predicted by the first wiring.
    menu = other[-1][0]
    directions = basis(av[-1], bv[-1], False)
    assert rank(directions) == 3
    assert rank(np.vstack((directions, reference[-1][0]))) == 3
    for size in (1, 4, 16, 64):
        chosen = menu[:size]
        assert rank(chosen) == size
        extra = rank(np.vstack((directions, chosen))) - rank(directions)
        assert extra == min(WIDTH - 3, size)
        print(
            f"future_menu={size} full_direction_count={size} extra_after_three={extra}"
        )
    # A categorical predictor is allowed a free vector per class. Interpolating
    # one representative per class achieves the oracle bound on this trace.
    ids = np.arange(ROWS) % 48
    features = np.eye(48, dtype=F)[ids]
    x = other[-1][0]
    for anchors, expected in ((x[:48], 16), (np.zeros_like(x[:48]), 64)):
        residue = (x - features @ anchors) % P
        assert rank(residue) == expected
        assert rank(residue) >= rank(np.hstack((features, x))) - rank(features)
    print("same_features oracle_residual_rank=16 fixed_zero_residual_rank=64")


def recorded():
    meta = json.loads(CSV.with_suffix(".json").read_text())
    replay = json.loads(CSV.with_name(meta["fixture"]).read_text())
    assert meta["field"] == (1 << 31) - 1
    ids = replay["prompt"][-1:] + replay["answer"][:-1]
    distinct = len(set(ids))
    assert (
        len(ids) == ROWS
        and distinct == meta["controls"]["distinct_first_projection_inputs"]
    )
    assert meta["controls"]["equal_error_rows_on_duplicate_inputs"]
    geometry = shapes()
    with CSV.open() as stream:
        ranks = [int(r["rank_call_t64"]) for r in csv.DictReader(stream)]
    assert ranks == [distinct] + [ROWS] * (len(geometry) - 1)
    assert len(ranks) == meta["records"] == 256
    assert sum(n for _, n in geometry) == meta["column_count"]

    def cost(label, counts):
        macs, up, down = 0, 0, 0
        for r, (k, n) in zip(counts, geometry, strict=True):
            macs += r * k * n
            up += 4 * r * k
            down += 4 * r * n
        print(
            f"stock {label} rows={sum(counts)} macs={macs} up_B={up} down_B={down}"
            f" body_B={up + down}"
        )
        return macs

    plain = cost("direct", [ROWS] * len(geometry))
    needed = cost("basis", ranks)
    print(f"max_worker_saving={(plain - needed) / plain:.6%}")
    for prefix in (16, 63):
        cached = [len(set(ids[:prefix]))] + [prefix] * (len(ranks) - 1)
        cost(
            f"remaining_after_{prefix}",
            [r - c for r, c in zip(ranks, cached, strict=True)],
        )
    cost("one_free_constant", [r - 1 for r in ranks])
    cost("eight_free_features", [r - 8 for r in ranks])
    cost(
        "free_ID_predictor",
        [ranks[0] - distinct] + [ROWS - distinct] * (len(geometry) - 1),
    )
    print(f"literal_ID_response_table_B={4 * HEAD[1] * sum(n for _, n in geometry)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    control()
    recorded()
