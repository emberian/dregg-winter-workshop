"""Round/disclosure frontier for a clear, replayable client solver.

Run with Python 3.10+ and NumPy. Public seeded test data only. This is
finite-field arithmetic, not an implementation of cryptographic setup.
"""

import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from graph_trace import digest, graph_check
from ports import F, L, P, columns

D, HEAD = 5120, 4
N = L + HEAD


def schedule(rounds):
    """Minimize the number of within-batch scalar coefficients, including head."""
    # Stage L reads four scores and has no output write.
    best = {0: (0, [])}
    for _ in range(rounds):
        updated = {}
        for start, (cost, stops) in best.items():
            for stop in range(start + 1, L + 2):
                gates = min(stop, L) - start
                new = cost + gates * (gates - 1) // 2
                if stop == L + 1:
                    new += HEAD * gates
                item = (new, stops + [stop])
                if stop not in updated or item < updated[stop]:
                    updated[stop] = item
        best = updated
    cost, stops = best[L + 1]
    stops[-1] = N
    return cost, list(zip([0] + stops, stops))


def clear(base, t):
    """Supports a batch of columns, including the single-column case."""
    reads = base.copy()
    writes = np.empty_like(base[:L])
    for i in range(N):
        k = min(i, L)
        reads[i] = (reads[i] + t[i, :k] @ writes[:k]) % P
        if i < L:
            writes[i] = reads[i] ** 2 % P
    return reads, writes


def test_schedule(rng, q, t, x, reference, rounds):
    count, plan = schedule(rounds)
    local = np.zeros_like(t)
    for a, b in plan:
        local[a:b, a:b] = t[a:b, a:b]
    assert sum(min(i, L) - a for a, b in plan for i in range(a, b)) == count
    remote = t - local
    # Trusted setup. Each random pad is used once. The challenge and both
    # transpose products stay secret from the provider even after setup.
    last = plan[-1][0]
    pad = rng.integers(P, size=D, dtype=F)
    blind = rng.integers(P, size=last, dtype=F)
    correction = (q @ pad + remote[:, :last] @ blind) % P
    challenge = rng.integers(P, size=N, dtype=F)
    w, v = (challenge @ q) % P, (challenge @ t) % P
    request = (x + pad) % P

    def resolve(edit=None):
        reads, writes = np.empty(N, F), np.empty(L, F)
        inbox = np.empty(last, F)
        for a, b in plan:
            # Each input coordinate crosses once. The provider caches old
            # masked values. No message depends on a partial verifier result.
            reply = (q[a:b] @ request + remote[a:b, :a] @ inbox[:a]) % P
            if edit is not None and a <= edit < b:
                reply[edit - a] = (reply[edit - a] + 1) % P
            base = reply - correction[a:b]
            for i in range(a, b):
                k = min(i, L)
                reads[i] = (base[i - a] + local[i, a:k] @ writes[a:k]) % P
                if i < L:
                    writes[i] = reads[i] ** 2 % P
            if b <= last:
                inbox[a:b] = (writes[a:b] + blind[a:b]) % P
        ok = (challenge @ reads - w @ x - v @ writes) % P == 0
        return ok, reads, writes

    ok, reads, writes = resolve()
    assert ok and np.array_equal(reads, reference)
    assert np.array_equal(writes, reads[:L] ** 2 % P)
    for index in (0, L // 2, N - 1):
        assert not resolve(index)[0]
    print(
        f"rounds={rounds} local={count} remote={q.size + L * (L - 1) // 2 + L * HEAD - count}"
        f" payload_bytes={2 * (D + last + N)} terminal_batch_gates={L - last}"
        f" winner={reads[L:].argmax()} edits_rejected=3"
    )


def disclosure(q, t):
    # Direct Q reads for unit inputs and the first L doubled units, avoiding
    # a dense identity matrix. Eliminate the known input rows in the rank test.
    y, u = clear(q, t)
    z, v = clear(2 * q[:, :L] % P, t)
    delta = (v - 2 * u[:, :L]) % P
    rank = len(columns(delta)[0])
    assert rank == L
    assert np.array_equal((z - 2 * y[:, :L]) % P, (t @ delta) % P)
    assert np.array_equal((y - t @ u) % P, q)
    # Negating a gate's entire row preserves all writes and all four scores
    # for every possible input. Clear gate reads still distinguish the models.
    i = L // 2
    alt_q, alt_t = q.copy(), t.copy()
    alt_q[i], alt_t[i] = -q[i] % P, -t[i] % P
    other, other_u = clear(alt_q, alt_t)
    assert np.array_equal(u, other_u)
    assert np.array_equal(y[L:], other[L:])
    assert np.any(y[i] != other[i])
    # Repeat inputs cannot add a new independent equation.
    _, repeated = clear(q[:, :L], t)
    assert not np.any((repeated - u[:, :L]) % P)
    print(
        f"clear_read_design_rank={D + rank} doubled_residual_rank={rank}"
        f" repeat_residual_rank=0 independent_weights={q.size + L * (L - 1) // 2 + L * HEAD}"
        f" sign_flip_read_changes={np.count_nonzero(y[i] != other[i])} score_changes=0"
    )


def bonsai():
    graph = json.loads((HERE / "bonsai_catgrad/graph.json").read_text())
    record = json.loads(
        (HERE.parents[1] / "docs/notes/epoch27-graph-trace.json").read_text()
    )
    trunk = graph_check(graph)[:-1]
    assert digest("epoch27/catgrad-static/v1", graph) == record["graph_pin"]
    assert graph["gguf_sha256"] == record["model_sha256"]

    def depth(client):
        level = dict.fromkeys(graph["inputs"], 0)
        for op in graph["ops"]:
            step = max(level[j] for j in op["inputs"])
            if op["op"] == "project" and op["index"] < len(trunk):
                step += int(op["index"] not in client)
            level.update(dict.fromkeys(op["outputs"], step))
        return level[graph["token_output"]]

    passes = len(record["passes"])
    rows = sum(p["rows"] for p in record["passes"])
    assert depth(set()) * passes == record["serial_trunk_calls"]
    assert depth(set()) == record["batch"]["trunk_calls"]
    sizes = sorted((p["k"] * p["n"], p["index"]) for p in trunk)
    words = record["batch"]["equal_binary32_words"]
    for role, key in [("rotated_trunk_inputs", "k"), ("trunk_outputs", "n")]:
        assert words[role] == rows * sum(p[key] for p in trunk)
    for target in (256, 128, 64, 32, 8, 1, 0):
        chosen = sizes[: len(sizes) - target]
        assert depth({i for _, i in chosen}) == target
        print(
            f"bonsai_remote={target} five_draw_rounds={target * passes}"
            f" local_trunk_entries={sum(n for n, _ in chosen)}"
        )


def fixture():
    """The public model and input shared with confidential_input.py."""
    rng = np.random.default_rng(122769)
    q = rng.integers(P, size=(N, D), dtype=F)
    t = np.tril(rng.integers(P, size=(N, L), dtype=F), -1)
    x = rng.integers(P, size=D, dtype=F)
    return q, t, x, rng


def main():
    if not __debug__:
        raise SystemExit("retain assertions, run without -O")
    q, t, x, rng = fixture()
    reference, _ = clear(q @ x % P, t)
    for rounds in (1, 2, 4, 8, 16, 32, 65):
        test_schedule(rng, q, t, x, reference, rounds)
    disclosure(q, t)
    # A one-step delay has cut rank one but every adjacent pair depends on
    # the intervening secret. With no local coefficient it needs all stages.
    chain = np.eye(N, L, k=-1, dtype=F) * rng.integers(1, P, size=L, dtype=F)
    assert all(len(columns(chain[i:, :i])[0]) == 1 for i in range(1, L + 1))
    assert not np.array_equal(clear(q @ x % P, chain)[0], q @ x % P)
    print("chain_peak_cut_rank=1 adjacent_dependencies=64")
    bonsai()


if __name__ == "__main__":
    main()
