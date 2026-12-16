"""Price a private residual and test an exact sparse reranker. No cryptography."""
import argparse
from csv import DictReader
from fractions import Fraction
from hashlib import sha256, shake_256
from heapq import nlargest
from itertools import product
import json
from math import ceil, floor, isfinite
from pathlib import Path
from struct import unpack

D, V, K, R = 5120, 248320, 32, 8
BOUND = D * 511 * R


def shapes():
    notes = Path(__file__).resolve().parents[3] / "docs/notes"
    fixture = json.loads((notes / "trajectory-replay.json").read_text())
    draws = len(fixture["answer"])
    steps = draws - 1 + len(fixture["prompt"])
    with (notes / "trajectory-precision.csv").open() as f:
        matrices = [(int(r["inputs"]), int(r["outputs"])) for r in DictReader(f)]
    assert (steps, draws, len(matrices)) == (70, 64, 256)
    assert all(m == (17408, D) for m in matrices[3::4])
    for cut in (-1, 0, 31, 62, 63):
        suffix = matrices[4 * (cut + 1):]
        print(dict(after=cut, matrices=len(suffix), entries=sum(a*b for a,b in suffix),
                   outputs=steps * sum(b for a,b in suffix),
                   macs=steps * sum(a*b for a,b in suffix),
                   input_output_bytes_32bit=steps * 4 * sum(a+b for a,b in suffix)))
    print(dict(head_macs=draws*D*V, head_outputs=draws*V, adapter_rank=R,
               down_weights=R*(17408+D), reranker_weights=R*(D+K),
               reranker_macs=draws*R*(D+K), hidden_products=draws*R*K))


def wins(scores, delta, c, q, bound=BOUND, counted=None):
    """An integer comparison for each rival, including the best untouched one."""
    if c not in scores:
        return False
    for j in scores:
        if j == c:
            continue
        diff = (scores[j] - scores[c]) * q
        threshold = floor(diff) + 1 if j < c else ceil(diff)
        if threshold <= -2 * bound:
            continue
        if threshold > 2 * bound:
            return False
        if counted is not None:
            counted.append(j)
        if delta[c] - delta[j] < threshold:
            return False
    return True


def controls():
    n = 0
    for base in product((-1, 0, 1), repeat=3):
        scores = {j: Fraction(x, 4) for j, x in enumerate(base)}
        a, b, outsider = sorted(scores, key=lambda j: (-scores[j], j))
        for u, v in product(range(-2, 3), repeat=2):
            delta = {a:u, b:v, outsider:0}
            for q in (2, 4, 8):
                true = max(scores, key=lambda j: (scores[j]*q + delta[j], -j))
                assert [j for j in range(4) if wins(scores, delta, j, q)] == [true]
                n += 1
    scores = {0:Fraction(0), 1:Fraction(0), 2:Fraction(0)}
    delta = {0:-1, 1:-1, 2:0}
    assert wins({0:0, 1:0}, delta, 0, 1) and not wins(scores, delta, 0, 1)
    assert wins(scores, delta, 2, 1)
    print(dict(tie_controls=n, outsider_control=True))


def fixture(path):
    # Same weights on all examples. Slot j addresses rank j under the public head.
    stream = shake_256(b"syndropil/split/rank8/v1").digest(R * (D + K))
    coeff = iter(1 if b & 1 else -1 for b in stream)
    a = [[next(coeff) for _ in range(D)] for _ in range(R)]
    b = [[next(coeff) for _ in range(R)] for _ in range(K)]
    digest = sha256()
    changes = {p:[] for p in (12, 14, 16, 18, 20, 22, 24)}
    outsiders = {p:0 for p in changes}
    pending = {p:[] for p in changes}
    with open(path, "rb") as f:
        for t in range(72):
            buf = f.read(8 + 2*D + 4*V)
            digest.update(buf)
            ref, scale = unpack("<If", buf[:8])
            x = unpack(f"<{D}h", buf[8:8+2*D])
            y = unpack(f"<{V}f", buf[8+2*D:])
            assert 0 < scale and isfinite(scale) and max(map(abs, x)) <= 511
            assert all(map(isfinite, y))
            # nlargest is stable. The input order puts smaller IDs first.
            top = nlargest(K + 1, range(V), key=y.__getitem__)
            assert ref == top[0]
            scores = {j:Fraction(y[j]) for j in top}
            z = [sum(u*v for u,v in zip(row,x)) for row in a]
            delta = {j:sum(u*v for u,v in zip(row,z)) for j,row in zip(top,b)}
            delta[top[-1]] = 0
            h = R * sum(map(abs, x))
            assert max(map(abs, delta.values())) <= h <= BOUND
            for p in changes:
                q = 1 << p
                # Independent full-vocabulary argmax. A float plus this dyadic
                # increment is exactly representable on the observed top rows.
                revised = list(y)
                for j in top[:-1]:
                    revised[j] += delta[j] / q
                    assert Fraction(revised[j]) == scores[j] + Fraction(delta[j], q)
                true = max(range(V), key=revised.__getitem__)
                assert [j for j in top if wins(scores, delta, j, q)] == [true]
                counted = []
                assert wins(scores, delta, true, q, h, counted)
                pending[p].append(len(counted))
                if true != ref:
                    changes[p].append(t)
                outsiders[p] += true == top[-1]
        assert not f.read(1)
    print(dict(capture_sha256=digest.hexdigest()))
    for p, altered in changes.items():
        first = [next((t-i for t in altered if i <= t < i+24), None) for i in (0,24,48)]
        print(dict(bits=p, changed=len(altered), outside=outsiders[p], first_zero_based=first,
                   range_checks=sum(pending[p]), public_only=pending[p].count(0)))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--capture", type=Path, help="72-row refine_head.rs binary capture")
    args = ap.parse_args()
    controls()
    if args.capture is None:
        shapes()
    else:
        fixture(args.capture)
