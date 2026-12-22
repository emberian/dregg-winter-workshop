# Two toy end-to-end runs. python3 -I.
#   PK ("P2-lite"): slot = key. CBD, NTT, A-hat are local; t-hat is a native packed sharing; ONE transpose into
#        per-key storage blocks, checked end to end.
#   PF ("P1/fibre"): slot = coefficient of one key; ONE NTT step per key into the fibre layout (slot = NTT fibre),
#        which is both the storage layout and the layout in which A-hat is slot-wise; checked end to end.
from core import *
from flow import *

def coeff_rows(P, sig, nrows):
    i2 = inv(2)
    return [[(sig[4 * r][j] + sig[4 * r + 1][j] - sig[4 * r + 2][j] - sig[4 * r + 3][j]) * i2 % q
             for j in range(P.n)] for r in range(nrows)]

def finish(P, T, rng, coin, st, res, Trows, dT, kingfail=None):
    """commit -> fingerprint -> open to a king -> king posts -> claim check. Returns slot values or None."""
    # A product with a public interpolant is not a fresh sharing: re-randomise before anything is opened.
    # Mask = Z(X) * r(X), Z the vanishing polynomial of the slots: zero on the slots by construction.
    Zv = [1] * P.n
    for j in range(P.n):
        for b_ in P.be: Zv[j] = Zv[j] * (P.al[j] - b_) % q
    if not st.adv.get("no_remask"):
        rr = deal_family(P, rng, len(Trows), lambda g: [interp(P.al[:dT - P.l + 1], [g.randrange(q) for _ in range(dT - P.l + 1)], P.al)],
                         st.adv.get("deal"), "tmask")
        Trows = [[(t[j] + Zv[j] * r_[0][j]) % q for j in range(P.n)] for t, r_ in zip(Trows, rr)]
    ok, pre = preopen(P, rng, coin, st, Trows, dT)
    if not ok: res["abort"] = "fingerprint"; return None
    msgs = [dict(m) for m in pre["open"]]
    h = st.adv.get("open_send")
    if h: msgs = h(msgs) or msgs
    truth, good = king_open_rows(P, pre, msgs, len(Trows), dT)
    res["authentic"] = good
    if truth is None: res["abort"] = "open-stuck"; return None        # must never happen after the checks
    res["truth"] = truth
    predicted = coin.peek("claim/eta", len(Trows)) if st.adv.get("predict_claim") else None
    for attempt in range(3):                                          # kings rotate; t-hat never changes
        claimed = [list(r) for r in truth]
        h = st.adv.get("king_ek")
        if h and attempt == 0: claimed = h(claimed, predicted) or claimed
        verdict, liars = claim_check(P, coin, st, Trows, claimed, dT, msgs, pre,
                                     predicted if st.adv.get("predict_claim") else None)
        res.setdefault("claims", []).append(verdict); res["liars"] = liars
        if verdict == "accept": return claimed
    return None

def run_pk(seed, adv=None, n=31, l=4, pad=False):
    """Pack across keys. With pad=True the tile height does not divide the row count (padding slots)."""
    rng = random.Random(seed); P = Params(n, l); T = Toy(); st = State(adv); coin = Coin(seed * 7919 + 1)
    res = {"abort": None}
    NP = 2 * T.kk; RS = T.kk * T.N
    xr, U, C, sig = bit_stage(P, rng, st, NP * T.N * 4)
    coef = coeff_rows(P, sig, NP * T.N)
    hat = []
    for p in range(NP):
        rows = coef[p * T.N:(p + 1) * T.N]
        for o in range(T.N):
            hat.append([sum(T.ntt_m[o][k] * rows[k][j] for k in range(T.N)) % q for j in range(n)])
    Shat, Ehat = hat[:RS], hat[RS:]
    A = [T.gen_A(rng) for _ in range(l)]
    That = []
    for jj in range(T.kk):
        for o in range(T.N):
            i, c = divmod(o, 2)
            acc = list(Ehat[jj * T.N + o])
            for p in range(T.kk):
                a0 = [A[u][jj][p][2 * i] for u in range(l)]
                a1 = [A[u][jj][p][2 * i + 1] for u in range(l)]
                terms = [(2 * i, a0), (2 * i + 1, [T.z[i] * x % q for x in a1])] if c == 0 else [(2 * i + 1, a0), (2 * i, a1)]
                for src, consts in terms:
                    pe = P.pub(consts); row = Shat[p * T.N + src]
                    acc = [(acc[j] + pe[j] * row[j]) % q for j in range(n)]
            That.append(acc)
    # transpose: tiles of l rows; out sharing (key u, tile b) carries rows b*l .. b*l+l-1 of key u
    ntile = -(-RS // l)
    L = {}
    for b in range(ntile):
        for v in range(l):
            if b * l + v < RS:
                for u in range(l): L[(u * ntile + b, v)] = [((b * l + v, u), 1)]
    stored = transform(P, rng, st, Shat, L, l * ntile, "tp", P.Dc)
    if stored is None: res["abort"] = "king-complaint"; return res
    r1 = bit_checks(P, rng, coin, st, xr, U, C)
    r2 = transform_check(P, rng, coin, st, Shat, stored, L, "tp", P.Dc,
                         lam=st.adv.get("predict_lam") and adv["lam"])
    res["bit"], res["map"] = r1, r2
    if r1 or r2: res["abort"] = r1 or r2; return res
    posted = finish(P, T, rng, coin, st, res, That, P.Dt)
    if posted is None: return res
    keys = []
    for u in range(l):
        th = [[posted[jj * T.N + o][u] for o in range(T.N)] for jj in range(T.kk)]
        sh_flat = []
        for b in range(ntile):
            bound = min(l, RS - b * l)
            s = release_block(P, stored[u * ntile + b], P.D, bound)
            if s is None: sh_flat = None; break
            sh_flat += s[:bound]
        sh = sh_flat and [sh_flat[p * T.N:(p + 1) * T.N] for p in range(T.kk)]
        keys.append({"A": A[u], "that": th, "shat": sh, "valid": bool(sh) and T.key_valid(A[u], th, sh)})
    res["keys"] = keys; res["stored"] = stored; res["P"] = P; res["ntile"] = ntile; res["RS"] = RS
    return res

def run_pf(seed, adv=None, n=31, l=4, nkeys=3):
    """Pack along one key's coefficients; one NTT step into the fibre layout. Fibre blocks of l fibres;
    when l does not divide the fibre count the last block has padding slots (bound to zero by the check)."""
    rng = random.Random(seed); P = Params(n, l); T = Toy(); st = State(adv); coin = Coin(seed * 7919 + 1)
    res = {"abort": None, "keys": []}
    NP = 2 * T.kk; NF = T.N // 2
    cb = -(-T.N // l)                       # coefficient blocks per polynomial
    fb = -(-NF // l)                        # fibre blocks per (polynomial, parity)
    allT, per = [], []
    for key in range(nkeys):
        xr, U, C, sig = bit_stage(P, rng, st, NP * cb * 4)
        coef = coeff_rows(P, sig, NP * cb)            # sharing (p, b): slots = coefficients b*l .. of poly p
        # L: out sharing index (p, c, g) -> slots = fibres g*l..; value = NTT coordinate 2*phi + c of poly p
        L = {}
        oi = lambda p, c, g: (p * 2 + c) * fb + g
        for p in range(NP):
            for c in (0, 1):
                for phi in range(NF):
                    g, v = divmod(phi, l)
                    L[(oi(p, c, g), v)] = [((p * cb + k // l, k % l), T.ntt_m[2 * phi + c][k])
                                           for k in range(T.N) if T.ntt_m[2 * phi + c][k]]
        fib = transform(P, rng, st, coef, L, NP * 2 * fb, f"ntt{key}", P.Dc)
        if fib is None: res["abort"] = "king-complaint"; return res
        r1 = bit_checks(P, rng, coin, st, xr, U, C)
        r2 = transform_check(P, rng, coin, st, coef, fib, L, f"ntt{key}", P.Dc,
                             lam=st.adv.get("predict_lam") and adv["lam"])
        res["bit"], res["map"] = r1, r2
        if r1 or r2: res["abort"] = r1 or r2; return res
        A = T.gen_A(rng)
        Trows = []                                    # t-hat sharing (j, c, g): degree D + l - 1
        for jj in range(T.kk):
            for c in (0, 1):
                for g in range(fb):
                    phis = [g * l + v for v in range(l) if g * l + v < NF]
                    padz = [0] * (l - len(phis))
                    acc = list(fib[oi(T.kk + jj, c, g)])
                    for p in range(T.kk):
                        a0 = [A[jj][p][2 * f_] for f_ in phis] + padz
                        a1 = [A[jj][p][2 * f_ + 1] for f_ in phis] + padz
                        za1 = [T.z[f_] * A[jj][p][2 * f_ + 1] % q for f_ in phis] + padz
                        terms = [(0, a0), (1, za1)] if c == 0 else [(1, a0), (0, a1)]
                        for sc, consts in terms:
                            pe = P.pub(consts); row = fib[oi(p, sc, g)]
                            acc = [(acc[j] + pe[j] * row[j]) % q for j in range(n)]
                    Trows.append(acc)
        allT += Trows; per.append((A, fib))
    posted_all = finish(P, T, rng, coin, st, res, allT, P.Dc)
    if posted_all is None: return res
    nper = len(allT) // nkeys
    for key, (A, fib) in enumerate(per):
        posted = posted_all[key * nper:(key + 1) * nper]
        th = [[0] * T.N for _ in range(T.kk)]; sh = [[0] * T.N for _ in range(T.kk)]; okrel = True
        ti = 0
        for jj in range(T.kk):
            for c in (0, 1):
                for g in range(fb):
                    for v in range(l):
                        if g * l + v < NF: th[jj][2 * (g * l + v) + c] = posted[ti][v]
                    ti += 1
        for p in range(T.kk):
            for c in (0, 1):
                for g in range(fb):
                    bound = min(l, NF - g * l)
                    s = release_block(P, fib[oi(p, c, g)], P.D, bound)
                    if s is None: okrel = False; continue
                    for v in range(bound): sh[p][2 * (g * l + v) + c] = s[v]
        res["keys"].append({"A": A, "that": th, "shat": sh, "valid": okrel and T.key_valid(A, th, sh)})
        res["fib"] = fib; res["P"] = P
    return res
