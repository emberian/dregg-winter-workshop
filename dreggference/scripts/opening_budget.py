"""Measure JSPQ and screen single-stage BinPcs settings. No security certification."""
from math import ceil, expm1, log1p
from typing import NamedTuple

from settlement_budget import FIXTURES, costs, immediate_call


class Parts(NamedTuple):
    paths: float
    samples: float
    coefficients: int


def fixture_parts(proof, tree):
    """Check the seeded Quarter layout against the expanded tree fixture.

    Mirrors write_vectors in evm_joinsplit.rs and BinPcsProof::to_bytes in pcs.rs.
    For accounting only. Does not verify hashes or derive challenges.
    """
    prefix = 8 + 4000 + 1632 + 16032
    opening = proof[prefix:]
    if not proof.startswith(b"JSPQ") or not opening.startswith(b"ZKU1"):
        raise ValueError("Expected a Quarter spend with a uniform opening")
    if opening[16:64] != tree[:48]:
        raise ValueError("Tree commitment differs")

    offset = 64

    def vector(count, width):
        nonlocal offset
        if opening[offset:offset+8] != count.to_bytes(8, "little"):
            raise ValueError(f"Expected count {count} at opening offset {offset}")
        offset += 8
        offset += count * width
        return opening[offset-count*width:offset]

    vector(20, 2 * 40)  # batch rounds
    offset += 40  # batched value
    vector(1, 64 * 40)  # lane evaluations
    vector(14, 2 * 40)  # sumcheck
    vector(6, 2 * 40)   # fold terms
    vector(0, 48)       # inner roots
    coefficients = vector(257, 40)
    vector(1, 0)        # one opening follows
    distinct = int.from_bytes(tree[48:80], "big")
    samples = vector(distinct * (64 - 5), 8)
    vector(0, 40)       # no extension-field fibers
    indices = {int.from_bytes(tree[i:i+32], "big")
               for i in range(80, 80 + distinct * 544, 544)}
    if not 1 <= distinct <= 58 or len(indices) != distinct or max(indices) >= 2**17:
        raise ValueError("Unexpected Quarter leaf indices")
    siblings = 0
    for _ in range(17):
        parents = {i >> 1 for i in indices}
        siblings += 2 * len(parents) - len(indices)
        indices = parents
    paths = vector(siblings, 48)
    if paths != tree[80 + distinct * 544:]:
        raise ValueError("Sibling digests differ")
    offset += 8  # nonce
    vector(0, 0)  # no canopies
    if offset != len(opening):
        raise ValueError("Unexpected opening length")
    return prefix, Parts(len(paths), len(samples), len(coefficients))


def occupied(depth, queries):
    """Expected occupied nodes under independent uniform sampling with replacement."""
    if depth == 0:
        return 1.0
    n = 1 << depth
    return -n * expm1(queries * log1p(-1 / n))


def staged(r, folds, queries, digest=48):
    """Fixed rate, merged paths. Count only coefficients, samples and siblings."""
    height = 14 + r
    nodes = [occupied(i, queries) for i in range(height + 1)]
    paths = samples = 0
    for stage, k in enumerate(folds):
        height -= k
        paths += digest * sum(2 * nodes[i] - nodes[i + 1] for i in range(height))
        if stage == 0:
            # pcs_reduced.rs supports one stage of width 8 to 256 words.
            pivots = 5 if len(folds) == 1 and k >= 3 else 0
            samples = 8 * (2**k - pivots) * nodes[height]
        else:
            # pcs.rs for_each_inner_symbol omits symbols computed in the last stage.
            samples += 40 * (2**k * nodes[height] - nodes[height + k])
    return Parts(paths, samples, 40 * (2**(height - r) + 1))


def estimate(r, k, queries, digest=48):
    return staged(r, (k,), queries, digest)


def quarter_layouts(queries, digest=48):
    """Expected complete wire bytes for two fixed shapes at the same sampling cost.

    Independent uniform draws with replacement and merged paths. The 64-row
    layout has a smaller terminal message, the 32-row code shorter samples.
    This prices the supplied knobs. It does not qualify a security profile.
    """
    quarter = 21_672 + (5_960 - 48) + digest + sum(estimate(9, 6, queries, digest))
    # The row code commits 32 words per position in a height-18 tree.
    # Recover five per distinct sample from the 456-element projection.
    siblings = sum(2 * occupied(i, queries) - occupied(i + 1, queries) for i in range(18))
    rows = (21_672 + (4_760 - 48) + digest + 456 * 40
            + 27 * 8 * occupied(18, queries) + digest * siblings)
    return quarter, rows


def schedules(prefix=()):
    """All ordered folds leaving 6..12 terminal variables out of 14."""
    used = sum(prefix)
    if used >= 2:
        yield prefix
    for k in range(1, 9 - used):
        yield from schedules(prefix + (k,))


def room(k, queries):
    """Necessary UniformPlan capacity at 16 wholly random rows."""
    pad = 1 << (queries + 1).bit_length()  # round (queries + 2) up to a power of two
    return max(0, 2**k - 16) * max(0, 2**(14 - k) - pad)


def fitted(loss, digest, multi):
    candidates = []
    for r in range(1, 10):
        q = ceil(255 * loss / r)
        for folds in schedules():
            if (len(folds) > 1) != multi or room(folds[0], q) < 6176 + 2944:
                continue
            parts = staged(r, folds, q, digest)
            candidates.append((sum(parts), r, folds, q))
    return min(candidates)


def sweep(loss, digest):
    # Idealized agreement 2^(-r/loss). Ignore finite slack and all other errors.
    # BinPcsPlan.lean credits 9 of 18 grinding bits against 264 in the QROM.
    for r in range(1, 10):
        q = ceil((264 - 9) * loss / r)
        for k in range(3, 9):
            yield (r, k, q), estimate(r, k, q, digest)


def report():
    call, proof = immediate_call()
    prefix, measured = fixture_parts(proof, (FIXTURES / "jsp2-tree.bin").read_bytes())
    print(f"JSPQ {len(proof):,} B = {prefix:,} before opening + {sum(measured):,} below"
          f" + {len(proof)-prefix-sum(measured):,} other opening bytes")
    print(f"Proposed call {len(call):,} B, calldata floor {costs(call)[1]:,} gas")
    print("Wire shape sensitivities (no security recalibration)")
    print("Draws   digest   64 rows   32 rows")
    for q, width in [(19, 32), (40, 48), (56, 48), (58, 48)]:
        first, second = quarter_layouts(q, width)
        print(f"{q:5} {width:8} {first:9,.0f} {second:9,.0f}")
    print("Three terms only         r k  q     paths   samples     coeff     total")

    def row(label, shape, parts):
        print(f"{label:24} {' '.join(map(str, shape))}"
              + "".join(f"{x:10,.0f}" for x in (*parts, sum(parts))))

    row("Fixture", (9, 6, 58), measured)
    row("Expected", (9, 6, 58), estimate(9, 6, 58))
    print("Optimistic minima over 54 settings each, no security or hiding check")
    for loss, name in [(2, "Johnson"), (1, "Capacity")]:
        for digest in (48, 32, 0):
            best = min(sweep(loss, digest), key=lambda item: sum(item[1]))
            row(f"{name}, {digest} B digest", *best)
    print("Filtering for 9,120 usable words, same three terms. Rank and security unchecked.")
    for loss, name in [(2, "Johnson"), (1, "Capacity")]:
        for digest in (48, 0):
            for multi in (False, True):
                total, r, folds, q = fitted(loss, digest, multi)
                print(f"{name:8} {digest:2} B digest   r={r} q={q} folds={str(folds):12} {total:8,.0f}")


if __name__ == "__main__":
    report()
