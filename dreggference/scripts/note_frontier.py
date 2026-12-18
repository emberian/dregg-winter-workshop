"""Screen a variable-amount, 2-in/3-out Quarter spend against a public frontier.

For private depth h, supply every nonempty aligned subtree root in order.
Finish the depth-16 root publicly with canonical empty nodes and compare with
knownRoots. Bind the entire vector and h in the circuit transcript. For each
real input prove its lower h levels against one selected root and use
absolute_index = local_index + 4**h * selector_index in the SAME nullifier.
Use the same public vector for both inputs, even dummy slots. No decoy choice.

Projection uses CHP1's prefix parity adapted to 256-bit roots. One new u64
selector per input. Project bits directly against the existing private path
result and high index bits, gating equality on real inputs. Do not allocate a
second copy of either. Require nonempty real commitments and enforce the
usual dummy, conservation, scope and output checks. Accept the full depth
route at any occupancy. An earlier accepted root still needs available data.

Shape estimates only. No new verifier, security validation or wire changes.
The one-block lock proposal needs its own note version. Existing notes use
two blocks. No proof of typed policy satisfaction is included here.
"""
import gzip
from math import expm1, log1p
from pathlib import Path
import struct
from typing import NamedTuple

# Opening-size model carried over from opening_budget.py, retired in 11aa17576.
# Only estimate and room are used here.


class Parts(NamedTuple):
    paths: float
    samples: float
    coefficients: int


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


def room(k, queries):
    """Necessary UniformPlan capacity at 16 wholly random rows."""
    pad = 1 << (queries + 1).bit_length()  # round (queries + 2) up to a power of two
    return max(0, 2**k - 16) * max(0, 2**(14 - k) - pad)

ARTIFACT = Path(__file__).resolve().parents[1] / (
    "crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz"
)


def shape(h, blocks):
    if not 1 <= h <= 16 or blocks not in (1, 2):
        raise ValueError("invalid depth or note shape")
    # pool5_joinsplit_evm.rs, EvmTrace. Retain all original ordinary note
    # fields even for the one-block experiment. Each private level adds
    # 20 ordinary words per path and one full permutation per path.
    full = 2*h + 5*blocks
    selectors = 2 if h < 16 else 0
    live = 220 + 40*h + 117*full + 67*6 + selectors
    stride = 6 + (live - 1).bit_length()
    ports_log = (full + 6 - 1).bit_length()
    # Pessimistically keep all 2195 SLBC rows. Each selector adds parity,
    # occupancy, 256 projected root bits, and at most 32 index projections.
    # 12 row variables still suffice, with room for nonzero checks.
    assert 2195 + selectors*(3 + 256 + 32) < 4096
    # WordAndCo, Wiring, KeccakInPlaceCo HiddenShape::slots, then the
    # batch mask. Each product incurs three slots. Quarter uses six rounds.
    words = 3*(6+12) + 3 + 2*stride + 1 + 3
    wiring = 2*stride + 2
    gkr = 8 + 6*(2*(ports_log+2) + 3*11 + 3) + 2*11
    keccak = gkr + 2*stride + 1 + 3*6
    slots = words + wiring + keccak + 2*20
    # build_tiled_plan drops the implicit zero suffix. place_with_reserved
    # rounds the bank of 5-word field elements to a 64-word pad boundary.
    bank = ((slots*5 + 63)//64)*64
    return live, bank, slots


def frontier(h, count):
    if not 1 <= h <= 16 or not 1 <= count <= 4**16:
        raise ValueError("invalid depth or occupancy")
    n = (count + 4**h - 1)//4**h
    if n > 64:
        raise ValueError("use greater private depth or the full spend")
    # The full route already supplies the accepted root.
    wire = 32*n if h < 16 else 0
    parents = 0
    for _ in range(16-h):
        n = (n+3)//4
        parents += n
    return wire, parents


def report():
    # Cross-check against the Lean-emitted ordinary row and port layout.
    b = gzip.decompress(ARTIFACT.read_bytes())
    offset = 4 + 100*(5*42 + 3*6)
    assert b[:4] == b"JSP2" and b[offset:offset+4] == b"SLBC"
    assert struct.unpack_from("<4I", b, offset+4) == (1, 6176, 44, 2195)
    assert shape(16, 2) == (6176, 2944, 578)
    assert frontier(10, 1) == frontier(10, 4**10) == (32, 6)
    assert frontier(10, 4**10+1) == (64, 6)
    assert frontier(10, 64*4**10) == (2048, 24)
    assert frontier(16, 4**16) == (0, 0)
    # Both pinned BinPcsParams(20, 9, [k], 14-k, Qrom128, 18) have q=58.
    # Compare only samples + auth + terminal polynomial and change in
    # hidden field messages (products and batch unchanged). Ignore other
    # opening fields, any ABI/framing changes, execution and prover cost.
    print("blocks depth  eligible   live  bank fold5-room  delta@1  delta@64")
    for blocks, h in [(2, 8), (2, 9), (1, 10), (1, 11), (1, 12)]:
        live, bank, slots = shape(h, blocks)
        slack = room(5, 58) - live - bank
        k = 5 if slack >= 0 else 6
        delta = sum(estimate(9,k,58)) - sum(estimate(9,6,58)) + 40*(slots-578)
        diffs = [round(delta + frontier(h, n*4**h)[0]) for n in (1,64)]
        print(f"{blocks:6} {h:5} {64*4**h:10,} {live:5} {bank:5} {slack:10} {diffs[0]:8} {diffs[1]:9}")
    print("Negative deltas mean fewer modeled bytes vs d16 JSPQ at 1 / 64 public roots.")


if __name__ == "__main__":
    report()
