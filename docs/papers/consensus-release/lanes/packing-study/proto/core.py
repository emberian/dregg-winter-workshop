# Toy model of the packed checks. Run with python3 -I. No dependencies.
# Field GF(3329); challenge field K = GF(3329^11) = F[X]/(X^11 + X + 10).
import random, hashlib

q = 3329
E = 11
inv = lambda a: pow(a % q, q - 2, q)

# ---------- K arithmetic (lists of E ints) ----------
def emb(x): return [x % q] + [0] * (E - 1)
KZ = [0] * E
def kadd(a, b): return [(x + y) % q for x, y in zip(a, b)]
def ksub(a, b): return [(x - y) % q for x, y in zip(a, b)]
def ksc(c, a): return [(c * x) % q for x in a]          # c in F
def kmul(a, b):
    r = [0] * (2 * E - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    for d in range(2 * E - 2, E - 1, -1):                # X^11 = -X - 10
        c = r[d] % q
        if c:
            r[d - E + 1] -= c
            r[d - E] -= 10 * c
    return [x % q for x in r[:E]]
def kis0(a): return not any(x % q for x in a)
def kinv(a):
    r, b, e = emb(1), a, q ** E - 2
    while e:
        if e & 1: r = kmul(r, b)
        b = kmul(b, b); e >>= 1
    return r
def K(v): return v if isinstance(v, list) else emb(v)
def gadd(a, b):
    if isinstance(a, list) or isinstance(b, list): return kadd(K(a), K(b))
    return (a + b) % q
def gsub(a, b):
    if isinstance(a, list) or isinstance(b, list): return ksub(K(a), K(b))
    return (a - b) % q
def gmul(a, b):
    if isinstance(a, list):
        return kmul(a, b) if isinstance(b, list) else ksc(b, a)
    return ksc(a, b) if isinstance(b, list) else (a * b) % q
def gis0(a): return kis0(a) if isinstance(a, list) else a % q == 0
def gsum(vs):
    s = 0
    for v in vs: s = gadd(s, v)
    return s
def lin(coeffs, vals):                                   # sum c_i * v_i, c_i in F or K
    s = 0
    for c, v in zip(coeffs, vals):
        if isinstance(c, list) or c: s = gadd(s, gmul(c, v))
    return s

# ---------- interpolation over F-points ----------
_lm = {}
def lag(xs, ts):
    """M[t][i] = L_i(ts[t]) for the Lagrange basis on xs."""
    key = (tuple(xs), tuple(ts))
    if key in _lm: return _lm[key]
    den = []
    for i, xi in enumerate(xs):
        d = 1
        for j, xj in enumerate(xs):
            if i != j: d = d * (xi - xj) % q
        den.append(inv(d))
    M = []
    for t in ts:
        row = []
        for i, xi in enumerate(xs):
            if t in xs:
                row.append(1 if t == xi else 0); continue
            num = 1
            for j, xj in enumerate(xs):
                if i != j: num = num * (t - xj) % q
            row.append(num * den[i] % q)
        M.append(row)
    _lm[key] = M
    return M
def interp(xs, vals, ts):
    return [lin(row, vals) for row in lag(xs, ts)]

class Params:
    def __init__(s, n, l):
        s.n, s.l = n, l
        s.f = (n - 1) // 3
        s.D = s.f + l - 1                 # packed sharing, privacy f
        s.Dc = s.f + 2 * l - 2            # after multiplying by a public interpolant
        s.Dt = s.f + 3 * l - 3            # after two
        s.al = list(range(1, n + 1))      # party points
        s.be = [q - 1 - u for u in range(l)]  # slot points
        assert 2 * s.D + 1 <= n and s.Dt <= 2 * s.f, (s.D, s.Dt, s.f)
    def share(s, slots, d, rng, be=None):
        """random polynomial of degree <= d with the given slot values (F or K)."""
        be = s.be[:len(slots)] if be is None else be
        isk = any(isinstance(v, list) for v in slots)
        free = d + 1 - len(slots)
        xs = be + s.al[:free]
        rv = [[rng.randrange(q) for _ in range(E)] if isk else rng.randrange(q) for _ in range(free)]
        return interp(xs, list(slots) + rv, s.al)
    def slots_of(s, sh, d, parties=None, be=None):
        ps = list(range(d + 1)) if parties is None else parties[:d + 1]
        return interp([s.al[j] for j in ps], [sh[j] for j in ps], s.be if be is None else be)
    def deg_ok(s, sh, d, parties=None):
        """all posted values lie on one polynomial of degree <= d (None entries = silent -> fail)."""
        ps = list(range(s.n)) if parties is None else parties
        if any(sh[j] is None for j in ps) or len(ps) < d + 1: return False
        base = ps[:d + 1]; rest = ps[d + 1:]
        if not rest: return True
        pred = interp([s.al[j] for j in base], [sh[j] for j in base], [s.al[j] for j in rest])
        return all(gis0(gsub(a, sh[j])) for a, j in zip(pred, rest))
    def pub(s, slots, be=None):
        """evaluations at party points of the degree-(len-1) interpolant of public slot values."""
        be = s.be[:len(slots)] if be is None else be
        return interp(be, slots, s.al)

class Coin:
    """Coins fixed only when asked for. peek() models a predictable challenge (the old bug)."""
    def __init__(s, seed): s.seed, s.asked = seed, set()
    def _k(s, label, i):
        h = hashlib.shake_256(f"{s.seed}/{label}/{i}".encode()).digest(4 * E)
        return [int.from_bytes(h[4 * j:4 * j + 4], "big") % q for j in range(E)]
    def get(s, label, m=1):
        s.asked.add(label); return [s._k(label, i) for i in range(m)]
    def peek(s, label, m=1): return [s._k(label, i) for i in range(m)]

def extract(P, dealt, nout):
    """Vandermonde extraction: dealt[i][j] = share of dealer i's sharing at party j."""
    assert nout <= P.n - P.f
    return [[lin([pow(i + 1, k, q) for i in range(P.n)], [dealt[i][j] for i in range(P.n)])
             for j in range(P.n)] for k in range(nout)]

def deal_family(P, rng, count, make, adv=None, tag=""):
    """Every party deals ceil(count/(n-f)) objects; make(rng) returns a list of sharings (one object).
    adv(tag, dealer, obj) may rewrite what a corrupt dealer sends. Returns count extracted objects."""
    per = -(-count // (P.n - P.f))
    out = []
    for b in range(per):
        objs = []
        for i in range(P.n):
            o = make(rng)
            if adv: o = adv(tag, b, i, o) or o
            objs.append(o)
        width = len(objs[0])
        ext = [extract(P, [objs[i][w] for i in range(P.n)], P.n - P.f) for w in range(width)]
        out += [[ext[w][k] for w in range(width)] for k in range(P.n - P.f)]
    return out[:count]

def sqrt_table():
    t = {}
    for c in range(1, (q + 1) // 2): t[c * c % q] = c     # canonical root <= (q-1)/2
    return t
SQ = sqrt_table()

def king_open(P, sent, d, basis=None):
    """king interpolates the degree-d polynomial through the basis members' messages; returns slot values."""
    ps = list(range(d + 1)) if basis is None else basis
    return interp([P.al[j] for j in ps], [sent[j] for j in ps], P.be)

# ---------- packed Extend-Mult over K with a king (GS20 Protocol 4, packed) ----------
def ext_mult(P, rng, av, bv, st, tag):
    """av, bv: lists of sharings (degree D). Returns a degree-D sharing of the slot-wise inner product.
    Double sharing ([r]_D, [r]_2D) is honest randomness here; st.adv hooks model additive attacks."""
    rs = [[rng.randrange(q) for _ in range(E)] for _ in range(P.l)]
    rD, r2D = P.share(rs, P.D, rng), P.share(rs, 2 * P.D, rng)
    sent = [gadd(gsum(gmul(a[j], b[j]) for a, b in zip(av, bv)), r2D[j]) for j in range(P.n)]
    h = st.adv.get("mult_send")
    if h: sent = h(tag, sent) or sent
    w = king_open(P, sent, 2 * P.D)
    h = st.adv.get("mult_king")
    if h: w = h(tag, w) or w
    W = P.pub(w)
    return [gsub(W[j], rD[j]) for j in range(P.n)]

def gs_inner_product_check(P, rng, coin, st, xs, ys, z, label):
    """Claim: for every slot, sum_m xs[m]*ys[m] = z (sharings of degree <= D; z may be a public sharing).
    GS20 dimension reduction with k = 2, then randomisation and a public opening of one tuple."""
    a, b = list(xs), list(ys)
    lvl = 0
    while len(a) > 1:
        if len(a) % 2: a.append([0] * P.n); b.append([0] * P.n)
        h_ = len(a) // 2
        a1, a2, b1, b2 = a[:h_], a[h_:], b[:h_], b[h_:]
        c1 = ext_mult(P, rng, a1, b1, st, f"{label}/{lvl}/c1")
        c2 = [gsub(z[j], c1[j]) for j in range(P.n)]
        f3 = [[gsub(gmul(2, y[j]), x[j]) for j in range(P.n)] for x, y in zip(a1, a2)]
        g3 = [[gsub(gmul(2, y[j]), x[j]) for j in range(P.n)] for x, y in zip(b1, b2)]
        c3 = ext_mult(P, rng, f3, g3, st, f"{label}/{lvl}/c3")
        r = coin.get(f"{label}/r{lvl}")[0]                 # after c1, c3 are fixed
        l1, l2 = ksub(emb(2), r), ksub(r, emb(1))          # f(r) = (2-r) f(1) + (r-1) f(2)
        a = [[gadd(gmul(l1, x[j]), gmul(l2, y[j])) for j in range(P.n)] for x, y in zip(a1, a2)]
        b = [[gadd(gmul(l1, x[j]), gmul(l2, y[j])) for j in range(P.n)] for x, y in zip(b1, b2)]
        i2 = inv(2)                                        # h(r) through (1,c1),(2,c2),(3,c3)
        h1 = ksc(i2, kmul(ksub(r, emb(2)), ksub(r, emb(3))))
        h2 = ksc(q - 1, kmul(ksub(r, emb(1)), ksub(r, emb(3))))
        h3 = ksc(i2, kmul(ksub(r, emb(1)), ksub(r, emb(2))))
        z = [gsum([gmul(h1, c1[j]), gmul(h2, c2[j]), gmul(h3, c3[j])]) for j in range(P.n)]
        lvl += 1
    # randomisation: compress with a random tuple, then open
    kr = lambda: P.share([[rng.randrange(q) for _ in range(E)] for _ in range(P.l)], P.D, rng)
    a0, b0 = kr(), kr()
    c0 = ext_mult(P, rng, [a0], [b0], st, f"{label}/rand")
    a1, b1, c1 = a[0], b[0], z
    f3 = [gsub(gmul(2, a1[j]), a0[j]) for j in range(P.n)]
    g3 = [gsub(gmul(2, b1[j]), b0[j]) for j in range(P.n)]
    c3 = ext_mult(P, rng, [f3], [g3], st, f"{label}/rand3")
    r = coin.get(f"{label}/rfin")[0]
    l1, l2 = ksub(emb(2), r), ksub(r, emb(1))
    A = [gadd(gmul(l1, a0[j]), gmul(l2, a1[j])) for j in range(P.n)]
    B = [gadd(gmul(l1, b0[j]), gmul(l2, b1[j])) for j in range(P.n)]
    i2 = inv(2)
    h1 = ksc(i2, kmul(ksub(r, emb(2)), ksub(r, emb(3))))
    h2 = ksc(q - 1, kmul(ksub(r, emb(1)), ksub(r, emb(3))))
    h3 = ksc(i2, kmul(ksub(r, emb(1)), ksub(r, emb(2))))
    C = [gsum([gmul(h1, c0[j]), gmul(h2, c1[j]), gmul(h3, c3[j])]) for j in range(P.n)]
    h = st.adv.get("gs_post")
    if h: A, B, C = h(A, B, C)
    if not (P.deg_ok(A, P.D) and P.deg_ok(B, P.D) and P.deg_ok(C, P.D)): return False
    sa, sb, sc = P.slots_of(A, P.D), P.slots_of(B, P.D), P.slots_of(C, P.D)
    return all(gis0(gsub(gmul(K(x), K(y)), w)) for x, y, w in zip(sa, sb, sc))

# ---------- square-root bits on packed rows ----------
class State:
    def __init__(s, adv=None): s.adv = adv or {}

def bit_stage(P, rng, st, nrows):
    """Returns (x rows, U evals, C evals, sign sharings of degree Dc). One king per row (rotating).
    Rows with a zero slot are dropped and replaced (row-level spares; production uses slot masks)."""
    xr, U, C, sig = [], [], [], []
    spare = nrows + 8
    xs = deal_family(P, rng, spare, lambda g: [P.share([g.randrange(q) for _ in range(P.l)], P.D, g)],
                     st.adv.get("deal"), "x")
    os_ = deal_family(P, rng, spare, lambda g: [P.share([0] * P.l, 2 * P.D, g)], st.adv.get("deal"), "o")
    m = 0
    while len(xr) < nrows:
        x, o = xs[m][0], os_[m][0]; row = len(xr); m += 1
        sent = [(x[j] * x[j] + o[j]) % q for j in range(P.n)]
        h = st.adv.get("sq_send")
        if h: sent = h(row, sent) or sent
        y = king_open(P, sent, 2 * P.D)
        if any(v == 0 or v not in SQ for v in y):
            if any(v == 0 for v in y) and all(v == 0 or v in SQ for v in y): continue   # drop the row
            c = [SQ.get(v, 1) for v in y]             # a non-residue: someone cheated; checks will fail
        else:
            c = [SQ[v] for v in y]
        u = [inv(v) for v in c]
        h = st.adv.get("king_uc")
        if h: u, c = h(row, u, c, y)
        Ue, Ce = P.pub(u), P.pub(c)
        h = st.adv.get("king_uc_evals")
        if h: Ue, Ce = h(row, Ue, Ce)
        xr.append(x); U.append(Ue); C.append(Ce)
        sig.append([Ue[j] * x[j] % q for j in range(P.n)])
    return xr, U, C, sig

def bit_checks(P, rng, coin, st, xr, U, C):
    """(1) U, C are degree <= l-1 and U*C = 1 on slots (public data, posted combination);
       (2) x^2 = C^2 on slots by the inner-product check on degree-D sharings only."""
    M = len(xr)
    g1, g2, g3 = coin.get("uc/deg", M), coin.get("uc/deg2", M), coin.get("uc/prod", M)
    post_deg = [gadd(lin(g1, [U[m][j] for m in range(M)]), lin(g2, [C[m][j] for m in range(M)])) for j in range(P.n)]
    post_prod = [lin(g3, [(U[m][j] * C[m][j] - 1) % q for m in range(M)]) for j in range(P.n)]
    h = st.adv.get("uc_post")
    if h: post_deg, post_prod = h(post_deg, post_prod)
    if not P.deg_ok(post_deg, P.l - 1): return "uc-degree"
    if not P.deg_ok(post_prod, 2 * P.l - 2): return "uc-product-degree"
    if not all(gis0(v) for v in P.slots_of(post_prod, 2 * P.l - 2)): return "uc-product"
    gam = coin.get("sq/gamma", M)
    a = [[gmul(gam[m], xr[m][j]) for j in range(P.n)] for m in range(M)]
    z = [lin(gam, [C[m][j] * C[m][j] % q for m in range(M)]) for j in range(P.n)]   # public, degree 2l-2 <= D
    if not gs_inner_product_check(P, rng, coin, st, a, xr, z, "sq"): return "squares"
    return None

def naive_square_check(P, rng, coin, st, xr, C):
    """The unsound shape: open B + sum gamma (x^2 - C^2) at degree 2D and test the slots.
    st.adv['naive_post'](honest posts) lets a rushing adversary choose the corrupt posts last."""
    M = len(xr)
    gam = coin.get("naive/gamma", M)
    Bl = P.share([KZ] * P.l, 2 * P.D, rng)
    post = [gadd(Bl[j], lin(gam, [(xr[m][j] ** 2 - C[m][j] ** 2) % q for m in range(M)])) for j in range(P.n)]
    h = st.adv.get("naive_post")
    if h: post = h(post)
    return P.deg_ok(post, 2 * P.D) and all(gis0(v) for v in P.slots_of(post, 2 * P.D))

# ---------- toy ML-KEM: R = F[X]/(X^N + 1), N = 8, four quadratic fibres X^2 - zeta_i ----------
class Toy:
    def __init__(s, N=8, kk=2):
        s.N, s.kk = N, kk
        w = pow(17, 256 // N, q)                     # order N (17 has order 256)
        assert pow(w, N // 2, q) == q - 1
        s.z = [pow(w, 2 * i + 1, q) for i in range(N // 2)]          # zeta_i, primitive N-th roots
        s.ntt_m = [[0] * N for _ in range(N)]        # out[2i+c] = sum_k in[2k+c] zeta_i^k
        for i in range(N // 2):
            for k in range(N // 2):
                for c in (0, 1): s.ntt_m[2 * i + c][2 * k + c] = pow(s.z[i], k, q)
        s.intt_m = matinv(s.ntt_m)
    def ntt(s, v): return [sum(a * b for a, b in zip(r, v)) % q for r in s.ntt_m]
    def intt(s, v): return [sum(a * b for a, b in zip(r, v)) % q for r in s.intt_m]
    def gen_A(s, rng): return [[[rng.randrange(q) for _ in range(s.N)] for _ in range(s.kk)] for _ in range(s.kk)]
    def base(s, a, v):                               # a o v in the NTT domain
        r = [0] * s.N
        for i in range(s.N // 2):
            a0, a1, v0, v1 = a[2 * i], a[2 * i + 1], v[2 * i], v[2 * i + 1]
            r[2 * i] = (a0 * v0 + s.z[i] * a1 * v1) % q
            r[2 * i + 1] = (a0 * v1 + a1 * v0) % q
        return r
    def that(s, A, sh, eh):
        out = []
        for j in range(s.kk):
            acc = list(eh[j])
            for p in range(s.kk):
                acc = [(x + y) % q for x, y in zip(acc, s.base(A[j][p], sh[p]))]
            out.append(acc)
        return out
    def key_valid(s, A, th, sh):
        small = lambda v: all(min(x, q - x) <= 2 for x in v)
        if not all(small(s.intt(v)) for v in sh): return False
        full = s.that(A, sh, [[0] * s.N] * s.kk)
        return all(small(s.intt([(a - b) % q for a, b in zip(th[j], full[j])])) for j in range(s.kk))

def matinv(M):
    n = len(M); A = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] % q)
        A[c], A[p] = A[p], A[c]
        iv = inv(A[c][c]); A[c] = [x * iv % q for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] % q:
                fct = A[r][c]; A[r] = [(x - fct * y) % q for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]

def kernel_vector(chals, rng):
    """nonzero delta in F^m with sum delta_i * chal_i = 0 in K (needs m >= E + 1): the 12-row kernel shift."""
    m = len(chals); assert m >= E + 1
    rows = [[chals[i][e] for i in range(m)] for e in range(E)]        # E equations, m unknowns
    piv = []; r = 0
    A = [list(x) for x in rows]
    for c in range(m):
        p = next((i for i in range(r, E) if A[i][c] % q), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        iv = inv(A[r][c]); A[r] = [x * iv % q for x in A[r]]
        for i in range(E):
            if i != r and A[i][c] % q:
                fct = A[i][c]; A[i] = [(x - fct * y) % q for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == E: break
    free = [c for c in range(m) if c not in piv]
    d = [0] * m
    d[free[0]] = 1 + rng.randrange(q - 1)
    for i, c in enumerate(piv): d[c] = (-A[i][free[0]] * d[free[0]]) % q
    assert kis0(lin(d, chals))
    return d

def commit(salt, vals):
    return hashlib.sha3_256(repr((salt, vals)).encode()).hexdigest()
