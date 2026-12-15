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


def estimate(r, k, queries, digest=48):
    # 2^20 bits packed into 2^14 words. Five reconstructed words per leaf.
    nodes = [occupied(i, queries) for i in range(14 + r - k + 1)]
    siblings = sum(2 * parent - child for parent, child in zip(nodes, nodes[1:]))
    return Parts(digest * siblings, 8 * (2**k - 5) * nodes[-1], 40 * (2**(14-k) + 1))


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


if __name__ == "__main__":
    report()
