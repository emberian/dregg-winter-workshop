"""One hidden evaluation for a block of first-max signed floor-256 readouts.

Run python3 -B scripts/epoch27/syndropil/private_readout_fold.py [--large] [--baseline].
Variable-time Ristretto research control. Assumes a separately authenticated
release with coefficient bound 255. See private-readout-fold.md.
"""
from functools import lru_cache
from pathlib import Path
from secrets import token_bytes
import sys
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import hidden_linear as g
import log_opening as log
from weight_opening import P, U, dot, encode, fresh

DOMAIN = b"epoch27/readout-fold/first-i32-floor256/v1"
OFFSET = 1 << 31


def size(t, n, d):
    return 32 * (13 + 2*(d-1).bit_length() + 2*(32*t*n-1).bit_length())


def nz(state, label, i=0):
    v = g.challenge(DOMAIN, label, state, g.scalar(i))
    while not v:
        state = g._digest(DOMAIN, b"retry", state)
        v = g.challenge(DOMAIN, label, state, g.scalar(i))
    return v


@lru_cache(maxsize=32768)
def base(label, i):
    return g.generator(DOMAIN + label + g.scalar(i))


def bases(m):
    return tuple([base(label, i) for i in range(m)] for label in (b"G", b"J"))


def bind(pin, job, xs, n, winners, A):
    ctx = g._digest(DOMAIN, b"mix", pin, job, g.scalar(n), encode(winners),
                    *map(encode, xs), A)
    alpha = [g.challenge(DOMAIN, b"row", ctx, g.scalar(i)) for i in range(n)]
    u = [g.challenge(DOMAIN, b"time", ctx, g.scalar(i)) for i in range(len(xs))]
    right = [dot(u, col) for col in zip(*xs, strict=True)]
    return ctx, alpha, u, right


def bits(v, width):
    if not 0 <= v < 1 << width:
        raise ValueError("outside range")
    return [(v >> j) & 1 for j in range(width)]


def witness(weights, xs):
    winners, b = [], []
    for x in xs:
        scores = [OFFSET + sum(a*r for a, r in zip(row, x, strict=True)) for row in weights]
        c = max(range(len(scores)), key=lambda j: scores[j] // 256)
        winners.append(c)
        q = scores[c] // 256
        b.extend(bits(q, 24))
        for j, s in enumerate(scores):
            gap = q*256 + (255 if j >= c else -1) - s
            b.extend(bits(gap, 8 if j == c else 32))
    return winners, b + [0]*((1 << (len(b)-1).bit_length())-len(b))


def affine(winners, alpha, u):
    # Mixed dot = k + <f,b>. All weights on the left and all public inputs
    # on the right are fixed before the two independent mixtures.
    k, f = 0, []
    total = sum(alpha)
    for c, wt in zip(winners, u, strict=True):
        f.extend((wt*total << (8+j)) % P for j in range(24))
        for i, a in enumerate(alpha):
            k += wt*a*((-1 if i < c else 255) - OFFSET)
            f.extend((-wt*a << j) % P for j in range(8 if i == c else 32))
    return k % P, f + [0]*((1 << (len(f)-1).bit_length())-len(f))


def params(ctx, packet, m):
    state = g._digest(DOMAIN, b"bits", ctx, packet)
    y = [nz(state, b"y", j) for j in range(m)]
    return state, y, nz(state, b"z"), nz(state, b"scale")


def step(state, pair):
    state = g._digest(DOMAIN, b"fold", state, pair)
    x = nz(state, b"x")
    return state, x, pow(x, -1, P)


def combine(a, b, t):
    return [(v + t*w) % P for v, w in zip(a, b, strict=True)]


def fold_bases(B, t):
    h = len(B)//2
    return [g.add(a, g.mul(t, b)) for a, b in zip(B[:h], B[h:], strict=True)]


def cross(l, r, G, J, V, blind):
    return g.msm([*l, *r, dot(l,r), blind], [*G, *J, V, g.H])


def compress(state, l, r, G, J, V, blind):
    out = bytearray()
    while len(l) > 1:
        h = len(l)//2
        a, d = fresh(), fresh()
        L = cross(l[h:], r[:h], G[:h], J[h:], V, a)
        R = cross(l[:h], r[h:], G[h:], J[:h], V, d)
        out.extend(L + R)
        state, x, inv = step(state, L + R)
        blind = (blind + x*a + inv*d) % P
        l, r = combine(l[:h], l[h:], x), combine(r[:h], r[h:], inv)
        G, J = fold_bases(G, inv), fold_bases(J, x)

    # The remaining two coefficients stay hidden. Open only two affine
    # masks and one quadratic mask of the leaf's representation.
    a, d, s, w = (fresh() for _ in range(4))
    M = g.msm([a, d, a*r[0]+d*l[0], s], [G[0], J[0], V, g.H])
    N = g.msm([a*d, w], [V, g.H])
    t = nz(state, b"leaf"+M+N)
    return bytes(out) + M + N + encode([l[0]+t*a, r[0]+t*d, blind+t*s+t*t*w])


def prove(pin, job, weights, blinds, xs):
    winners, b = witness(weights, xs)
    return winners, _issue(pin, job, weights, blinds, xs, winners, b)


def _issue(pin, job, weights, blinds, xs, winners, b):
    def query(A):
        ctx, alpha, u, right = bind(pin, job, xs, len(weights), winners, A)
        return ctx, alpha, right, affine(winners, alpha, u)
    return _prove_affine(pin, weights, blinds, b, query)


def _prove_affine(pin, weights, blinds, b, query):
    """Both protocols derive the linear form only after the bit commitment."""
    G, J = bases(len(b))
    blind = fresh()
    A = g.msm([*b, *(v-1 for v in b), blind], [*G, *J, g.H])
    ctx, alpha, right, (_, f) = query(A)
    packet, (_, gamma) = log.prove(pin, ctx, weights, blinds, alpha, right)
    state, y, z, scale = params(ctx, packet, len(b))
    l = [(v-z) % P for v in b]
    r = [((v-1+z)*yi+fi) % P for v, yi, fi in zip(b, y, f, strict=True)]
    J = [g.mul(pow(yi,-1,P), j) for yi,j in zip(y,J,strict=True)]
    return A + packet + compress(state, l, r, G, J, g.mul(scale,U), (blind+scale*gamma)%P)


def verify(pin, job, rows, xs, winners, proof, *, backend=None):
    if not rows or not xs or not xs[0] or not isinstance(job, bytes) or not job:
        return False
    t, n, d = len(xs), len(rows), len(xs[0])
    if (d*511*255 >= OFFSET or len(winners) != t
            or any(type(c) is not int or not 0 <= c < n for c in winners)
            or any(len(x) != d or any(type(v) is not int or abs(v)>511 for v in x)
                   for x in xs)
            or not isinstance(proof,bytes) or len(proof) != size(t,n,d)):
        return False
    def query(A):
        ctx, alpha, u, right = bind(pin, job, xs, n, winners, A)
        return ctx, alpha, right, affine(winners, alpha, u)
    return _verify_affine(pin, rows, d, proof, query, backend=backend)


def _verify_affine(pin, rows, d, proof, query, *, backend=None):
    """The caller fixes the query function, public claim and packet size."""
    end = 32*(8 + 2*(d-1).bit_length())
    A, packet, ipa = proof[:32], proof[32:end], proof[end:]
    if not g.valid(A):
        return False
    ctx, alpha, right, (const, f) = query(A)
    column_sum = None if backend is None else backend.column_sum
    if not log.verify(pin, ctx, rows, alpha, right, packet, column_sum=column_sum):
        return False
    if not all(g.valid(ipa[i:i+32]) for i in range(0,len(ipa)-96,32)):
        return False
    s, h, k = [int.from_bytes(ipa[i:i+32],"little") for i in range(len(ipa)-96,len(ipa),32)]
    if max(s,h,k) >= P:
        return False
    state, y, z, scale = params(ctx, packet, len(f))
    delta = ((z-z*z)*sum(y) - z*sum(f) - const) % P
    points, scalars = [A, packet[:32], U], [1, scale, scale*delta]
    gl, jr = [1], [1]
    for i in range(0,len(ipa)-160,64):
        pair = ipa[i:i+64]
        state, x, inv = step(state, pair)
        points.extend([pair[:32], pair[32:]])
        scalars.extend([x,inv])
        gl = [w for v in gl for w in (v,v*inv%P)]
        jr = [w for v in jr for w in (v,v*x%P)]
    ann = ipa[-160:-96]
    e = nz(state, b"leaf"+ann)
    points.extend([ann[:32], ann[32:], U, g.H])
    scalars.extend([e, e*e, -s*h*scale, -k])
    # The optional local backend replaces only public arithmetic.
    inv_y = (pow(yi,-1,P) for yi in y) if backend is None else backend.inverses(y)
    gs = [-z-s*v for v in gl]
    js = [z+(fi-h*v)*inv for v,fi,inv in zip(jr,f,inv_y,strict=True)]
    if backend is not None:
        return g.add(g.msm(scalars, points), backend.bit_sum(gs, js)) == g.ZERO
    G,J = bases(len(f))
    return g.msm([*scalars,*gs,*js], [*points,*G,*J]) == g.ZERO


def experiment(t,n,d, controls=False):
    # Three dense rows. Last paired columns cancel for every public query.
    tail = [v for _ in range((d-3)//2) for v in (1,-1)] + [0]*((d-3)%2)
    weights = [[int(i==j) for i in range(3)] + tail for j in range(3)]
    weights += [[-1,0,0]+tail for _ in range(n-3)]
    queries = [[-257,-256,-1], [300, 511, 10], [-1, 0, 256], [0,0,0]]
    xs = [queries[i%4]+[i%512]*(d-3) for i in range(t)]
    blinds = [fresh() for _ in weights]
    rows = [g.commit(row,b) for row,b in zip(weights,blinds,strict=True)]
    pin,job = g.release_id(rows,d), token_bytes(32)
    start = perf_counter()
    winners,proof = prove(pin,job,weights,blinds,xs)
    mid = perf_counter()
    assert verify(pin,job,rows,xs,winners,proof)
    stop = perf_counter()
    if n==3:
        assert winners == [[1,0,2,0][i%4] for i in range(t)]
    print(t,n,d,len(proof),round(mid-start,4),round(stop-mid,4),flush=True)
    if not controls:
        return

    def check(p, cs=winners):
        return verify(pin,job,rows,xs,cs,p)

    assert not check(proof[:-1]) and not check(proof+b"!")
    assert not check(proof[:-32]+P.to_bytes(32,"little"))
    assert not check(proof,[2,*winners[1:]])
    assert not verify(pin,job+b"!",rows,xs,winners,proof)
    assert not verify(pin,job,rows[::-1],xs,winners,proof)
    assert not verify(pin,job,rows,xs[::-1],winners,proof)
    assert not verify(pin,job,rows,[[512]*d,*xs[1:]],winners,proof)
    for j in [0,32,len(proof)-224,len(proof)-160,len(proof)-128]:
        assert not check(proof[:j]+g.add(proof[j:j+32],g.H)+proof[j+32:])

    _, b = witness(weights,xs)
    # Rebuild real transcripts for a wrong tie, opposite time errors and
    # a radix-preserving non-bit. All use a fresh honest model opening.
    bad = [2,*winners[1:]]
    # With non-strict comparison at the earlier tied row, its gap would
    # be 255. The required strict gap there is -1.
    tie = bits(OFFSET//256-1,24)+bits(0,32)+bits(255,32)+bits(0,8)+b[96:]
    assert not check(_issue(pin,job,weights,blinds,xs,bad,tie), bad)
    wrong = b.copy()
    wrong[24:56] = bits(1,32)       # first earlier gap was 0
    wrong[96+24:96+32] = bits(210,8)  # second winner upper gap was 211
    for u, should_match in [([1,1],True),([1,2],False)]:
        _, f = affine(winners,[3,7,11],u)
        assert (dot(b,f)==dot(wrong,f)) == should_match
    assert not check(_issue(pin,job,weights,blinds,xs,winners,wrong))
    wrong = b.copy()
    wrong[24:26] = [2,-1]
    assert dot(b,f)==dot(wrong,f)
    assert not check(_issue(pin,job,weights,blinds,xs,winners,wrong))
    # A cell above all scores admits any candidate under upper bounds
    # alone. For c=2, q=2^23+1 forces its upper gap 512, outside 8 bits.
    gaps = [255-v for v in [-257,-256]] + [511-(-1)]
    assert min(gaps)>=0 and gaps[2] == 512
    wrong = bits(OFFSET//256+1,24)+bits(gaps[0],32)+bits(gaps[1],32)+bits(0,8)+b[96:]
    assert not check(_issue(pin,job,weights,blinds,xs,bad,wrong),bad)
    print("replay, encoding, tie, time, compensated bit and lower-link checks passed")


def baseline(draws=64, d=5120):
    """Compare the identical enrollment, prompt and generated prefix chain."""
    import private_block as block
    from hashlib import shake_256
    from weight_opening import scalar_commit

    scales = [46,55,62]
    trits = [[v%3-1 for v in shake_256(b"fixed trits"+bytes([i])).digest(d)]
             for i in range(block.N)]
    raw_blinds = [fresh() for _ in trits]
    raw = [g.commit(w,a) for w,a in zip(trits,raw_blinds,strict=True)]
    pairs = [(s,fresh()) for s in scales]
    S = [scalar_commit(*pair) for pair in pairs]
    rows,blinds,pre = block.link(d,raw,S,pairs,raw_blinds)
    assert block.valid_link(d,raw,S,rows,pre)
    root = block.statement(d,raw,S,rows)
    weights = [[s*v for v in row] for s,row in zip(scales,trits,strict=True)]
    pin = g.release_id(rows,d)
    prompt, job = bytes(range(32)), token_bytes(32)

    start = perf_counter()
    labels, prior = block.prove(job,prompt,d,root,rows,weights,blinds,draws)
    mid = perf_counter()
    assert block.verify(job,prompt,d,root,rows,labels,prior,draws)
    end = perf_counter()
    print("baseline",draws,len(rows),d,len(prior),round(mid-start,4),round(end-mid,4),flush=True)

    context = g._digest(DOMAIN,b"chain",job,prompt,root,g.scalar(draws))
    start = perf_counter()
    xs, prefix = [], b""
    for _ in range(draws):
        xs.append(block.inputs(prompt,prefix,d))
        cs,_ = witness(weights,[xs[-1]])
        prefix += bytes(cs)
    winners,proof = prove(pin,context,weights,blinds,xs)
    mid = perf_counter()
    assert bytes(winners) == prefix == labels
    public = [block.inputs(prompt,labels[:i],d) for i in range(draws)]
    assert verify(pin,context,rows,public,labels,proof)
    end = perf_counter()
    print("folded",draws,len(rows),d,len(proof),round(mid-start,4),round(end-mid,4),
          "histogram",[winners.count(i) for i in range(block.N)],flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    print("draws rows width proof_bytes prove_s verify_s")
    experiment(2,3,5,True)
    experiment(8,3,5120)
    if "--large" in sys.argv:
        experiment(64,3,5120)
    if "--baseline" in sys.argv:
        baseline()
