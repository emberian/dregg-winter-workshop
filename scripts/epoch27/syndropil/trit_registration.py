"""Prove that the registered private rows contain only -1, 0, 1.

Run python3 -B scripts/epoch27/syndropil/trit_registration.py --large.
Variable-time proof experiment. See docs/notes/syndropil/trit-registration.md.
"""
from hashlib import shake_256
from secrets import token_bytes
import sys
from time import perf_counter

import private_readout_fold as fold
import hidden_linear as g
import private_scales as scale
from weight_opening import P, fresh, scalar_commit

DOMAIN = b"epoch27/trit-registration/difference/v1"


def query(root, n, d):
    """Fix both projection vectors after the bit and release commitments."""
    def derive(A):
        ctx = g._digest(DOMAIN, root, g.scalar(n), g.scalar(d), A)
        left = [g.challenge(DOMAIN, b"row", ctx, g.scalar(i)) for i in range(n)]
        right = [g.challenge(DOMAIN, b"column", ctx, g.scalar(i)) for i in range(d)]
        f = []
        for a in left:
            for r in right:
                v = a*r % P
                f.extend((v, -v % P))
        f.extend([0]*((1 << (len(f)-1).bit_length())-len(f)))
        return ctx, left, right, (0, f)
    return derive


def encode_trits(weights):
    b = []
    for row in weights:
        for v in row:
            if type(v) is not int or v not in (-1, 0, 1):
                raise ValueError("outside signed trit domain")
            b.extend((int(v == 1), int(v == -1)))
    return b + [0]*((1 << (len(b)-1).bit_length())-len(b))


def prove(root, raw, weights, blinds):
    n, d = len(weights), len(weights[0])
    pin = g.release_id(raw, d)
    return fold._prove_affine(pin, weights, blinds, encode_trits(weights), query(root, n, d))


def verify(root, raw, d, proof, *, backend=None):
    n = len(raw)
    if (not n or type(d) is not int or not 0 < d < 2**64
            or not isinstance(root, bytes) or len(root) != 64
            or not all(map(g.valid, raw)) or not isinstance(proof, bytes)
            or len(proof) != 32*(13 + 2*(d-1).bit_length() + 2*(2*n*d-1).bit_length())):
        return False
    return fold._verify_affine(g.release_id(raw,d), raw, d, proof, query(root, n, d),
                               backend=backend)


def enrolled(root, width, raw, scales, effective, link, trits, *, backend=None):
    """Public enrollment. The application selects the expected release root."""
    if (type(width) is not int or not 0 < width < 2**64 or not raw
            or len(raw) != len(scales) or len(raw) != len(effective)
            or not all(map(g.valid, [*raw, *scales, *effective]))
            or not isinstance(link, bytes)):
        return False
    return (root == scale.statement(width, raw, scales, effective)
            and verify(root, raw, width, trits, backend=backend)
            and scale.valid_link(width, raw, scales, effective, link))


def controls():
    # Build fresh log and bit transcripts for the malformed row itself.
    weights, blinds = [[1, 2, -1]], [fresh()]
    raw = [g.commit(weights[0], blinds[0])]
    root, pin = token_bytes(64), g.release_id(raw, 3)
    try:
        prove(root, raw, weights, blinds)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted illegal prover input")
    for b in ([1,0,1,0,0,1,0,0], [1,0,2,0,0,1,0,0]):
        # False trit with valid bits vs true scalar with a non-bit.
        packet = fold._prove_affine(pin, weights, blinds, b, query(root, 1, 3))
        assert not verify(root, raw, 3, packet)

    # The redundant representation 1-1 is legal for zero.
    weights = [[0, 1, -1]]
    raw = [g.commit(weights[0], blinds[0])]
    packet = fold._prove_affine(g.release_id(raw,3), weights, blinds,
                                [1,1,1,0,0,1,0,0], query(root,1,3))
    assert verify(root, raw, 3, packet)
    assert not verify(root, raw, 3, packet[:-1])
    assert not verify(root, raw, 4, packet)
    assert not verify(token_bytes(64), raw, 3, packet)
    print("false trit, non-bit, redundant zero, width, length and root controls passed",
          flush=True)


def run(width, draws):
    import private_block as block
    trits = [[v % 3 - 1 for v in shake_256(b"fixed trits"+bytes([i])).digest(width)]
             for i in range(block.N)]
    multipliers = [46, 55, 62]
    beta = [fresh() for _ in trits]
    raw = [g.commit(w, r) for w, r in zip(trits, beta, strict=True)]
    pairs = [(s, fresh()) for s in multipliers]
    scales = [scalar_commit(*pair) for pair in pairs]
    effective, blinds, link = scale.link(width, raw, scales, pairs, beta)
    root = scale.statement(width, raw, scales, effective)
    start = perf_counter()
    packet = prove(root, raw, trits, beta)
    mid = perf_counter()
    print("width",width,"trit_bytes",len(packet),"link_bytes",len(link),
          "trit_prove_s",round(mid-start,4),flush=True)
    assert enrolled(root, width, raw, scales, effective, link, packet)
    stop = perf_counter()
    print("joint_enrollment_verify_s",round(stop-mid,4),flush=True)
    assert not enrolled(root, width, raw[::-1], scales, effective, link, packet)
    assert not enrolled(root, width, raw, scales, effective[::-1], link, packet)
    if width <= 8:
        assert not enrolled(root, width, raw, scales, effective, link[:-1], packet)
        assert not enrolled(root, width, raw, scales, effective, link, packet[:-1])

    # The receiver derives its readout pin only from the checked release.
    pin = g.release_id(effective, width)
    weights = [[s*v for v in row] for s,row in zip(multipliers,trits,strict=True)]
    prompt, job = bytes(range(32)), token_bytes(32)
    ctx = g._digest(fold.DOMAIN, b"chain", job, prompt, root, g.scalar(draws))
    xs, labels = [], b""
    for _ in range(draws):
        xs.append(block.inputs(prompt,labels,width))
        scores = [sum(a*b for a,b in zip(w,xs[-1],strict=True)) for w in weights]
        labels += bytes([max(range(len(scores)),key=lambda j: scores[j]//256)])
    winners, proof = fold.prove(pin, ctx, weights, blinds, xs)
    assert bytes(winners) == labels
    public = [block.inputs(prompt,labels[:i],width) for i in range(draws)]
    assert fold.verify(pin, ctx, effective, public, labels, proof)
    print("draws",draws,"readout_bytes",len(proof),
          "histogram",[winners.count(i) for i in range(block.N)],flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    controls()
    run(8,8)
    if "--large" in sys.argv:
        run(5120,64)
