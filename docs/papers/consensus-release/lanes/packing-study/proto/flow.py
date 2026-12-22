# Shared protocol pieces: the linear-map step with one end-to-end check, the committed opening of t-hat,
# the claim check on the king's posted key, and release. python3 -I.
from core import *

# ---------- linear map between packed sharings ----------
# L is sparse: L[(o, v)] = [((r, u), coeff), ...]  meaning  out_o(slot v) = sum coeff * in_r(slot u).
# Output slots absent from L are padding and must be zero.

def transform(P, rng, st, ins, L, n_out, tag, din):
    """Semi-honest step: pairs ([R_in] degree din, [L(R_in)] degree D) dealt and extracted, masked inputs
    opened to a king, king returns the degree-(l-1) interpolants of L(opened). NOTHING is checked here."""
    n_in = len(ins)
    def make(g):
        r = [[g.randrange(q) for _ in range(P.l)] for _ in range(n_in)]
        ro = [[sum(c * r[ru[0]][ru[1]] for ru, c in L.get((o, v), [])) % q for v in range(P.l)] for o in range(n_out)]
        return [P.share(x, din, g) for x in r] + [P.share(x, P.D, g) for x in ro]
    pair = deal_family(P, rng, 1, make, st.adv.get("deal"), tag)[0]
    Rin, Rout = pair[:n_in], pair[n_in:]
    sent = [[(ins[r][j] + Rin[r][j]) % q for j in range(P.n)] for r in range(n_in)]
    h = st.adv.get("tr_send")
    if h: sent = h(tag, sent) or sent
    if not all(P.deg_ok(s, din) for s in sent): return None          # king complains -> dispute
    opened = [P.slots_of(s, din) for s in sent]
    outv = [[sum(c * opened[ru[0]][ru[1]] for ru, c in L.get((o, v), [])) % q for v in range(P.l)] for o in range(n_out)]
    G = [P.pub(x) for x in outv]
    h = st.adv.get("king_g")
    if h: G = h(tag, G) or G
    return [[(G[o][j] - Rout[o][j]) % q for j in range(P.n)] for o in range(n_out)]

def slot_sum_zero_blind(P, rng, d):
    s = [[rng.randrange(q) for _ in range(E)] for _ in range(P.l - 1)]
    last = KZ
    for x in s: last = ksub(last, x)
    return P.share(s + [last], d, rng)

def transform_check(P, rng, coin, st, ins, outs, L, tag, din, lam=None):
    """End-to-end: outs = L(ins) on slots, outs have degree <= D, padding slots are zero.
    One posted K-polynomial of degree <= din + l - 1 (must be <= 2f) whose slot-sum must vanish,
    plus one posted combination for the degree of outs. Coins are drawn after outs are fixed."""
    n_in, n_out = len(ins), len(outs)
    lam = lam or [coin.get(f"{tag}/lam{o}", P.l) for o in range(n_out)]
    Lin = [[KZ] * P.l for _ in range(n_in)]
    for (o, v), terms in L.items():
        for (r, u), c in terms:
            Lin[r][u] = kadd(Lin[r][u], ksc(c, lam[o][v]))
    LinE = [P.pub(x) for x in Lin]; LoutE = [P.pub(x) for x in lam]
    dchk = din + P.l - 1
    assert dchk <= 2 * P.f
    Bl = slot_sum_zero_blind(P, rng, dchk)
    post = []
    for j in range(P.n):
        acc = Bl[j]
        for r in range(n_in): acc = gadd(acc, gmul(LinE[r][j], ins[r][j]))
        for o in range(n_out): acc = gsub(acc, gmul(LoutE[o][j], outs[o][j]))
        post.append(acc)
    kap = coin.get(f"{tag}/kap", n_out)
    Bd = P.share([[rng.randrange(q) for _ in range(E)] for _ in range(P.l)], P.D, rng)
    post_d = [gadd(Bd[j], lin(kap, [outs[o][j] for o in range(n_out)])) for j in range(P.n)]
    h = st.adv.get("tr_post")
    if h: post, post_d = h(tag, post, post_d)
    if not P.deg_ok(post_d, P.D): return "out-degree"
    if not P.deg_ok(post, dchk): return "map-degree"
    if not gis0(gsum(P.slots_of(post, dchk))): return "map"
    return None

# ---------- committed opening of t-hat, with no abort once it is visible ----------
def preopen(P, rng, coin, st, rows, d):
    """Each party hash-commits to its shares of the rows to be opened (and a blind share), THEN the coin,
    then posts Phi_j = B_j + <eta, shares_j>. Passing means: every commitment that will open and satisfy
    its own Phi_j holds the true shares, except with probability 1/|K|."""
    Bf = P.share([[rng.randrange(q) for _ in range(E)] for _ in range(P.l)], d, rng)
    com = []
    for j in range(P.n):
        salt = rng.getrandbits(128)
        vals = [r[j] for r in rows]
        com.append({"salt": salt, "vals": vals, "blind": Bf[j]})
    h = st.adv.get("commit")
    if h: com = h(com) or com
    roots = [commit(c["salt"], (c["vals"], c["blind"])) for c in com]     # posted before the coin
    eta = coin.get("fp/eta", len(rows))
    phi = [gadd(Bf[j], lin(eta, [r[j] for r in rows])) for j in range(P.n)]
    h = st.adv.get("fp_post")
    if h: phi = h(phi, com, eta) or phi
    ok = P.deg_ok(phi, d)
    return ok, {"roots": roots, "phi": phi, "eta": eta, "open": com}

def open_valid(P, pre, msgs):
    """Which openings are authentic: hash matches the posted root and Phi_j = blind + <eta, vals>."""
    good = []
    for j, m in enumerate(msgs):
        if m is None: continue
        if commit(m["salt"], (m["vals"], m["blind"])) != pre["roots"][j]: continue
        if not gis0(gsub(gadd(m["blind"], lin(pre["eta"], m["vals"])), pre["phi"][j])): continue
        good.append(j)
    return good

def king_open_rows(P, pre, msgs, nrows, d):
    good = open_valid(P, pre, msgs)
    if len(good) < d + 1: return None, good
    ps = good[:d + 1]
    xs = [P.al[j] for j in ps]
    return [interp(xs, [msgs[j]["vals"][r] for j in ps], P.be) for r in range(nrows)], good

def claim_check(P, coin, st, rows, claimed, d, msgs, pre, predicted=None):
    """After the king posts `claimed` (slot values per row), a fresh coin; every party posts the same
    combination of its shares. All posts on one polynomial of degree <= d (<= 2f) decide the claim.
    If posts are inconsistent, authentic openings identify the lying posters and the rest decide."""
    eta = predicted or coin.get("claim/eta", len(rows))
    post = [lin(eta, [r[j] for r in rows]) for j in range(P.n)]
    h = st.adv.get("claim_post")
    if h: post = h(post) or post
    want = [lin(eta, [claimed[r][u] for r in range(len(rows))]) for u in range(P.l)]
    liars = []
    ps = list(range(P.n))
    if not P.deg_ok(post, d):
        good = open_valid(P, pre, msgs)
        liars = [j for j in good if not gis0(gsub(lin(eta, msgs[j]["vals"]), post[j]))]
        liars += [j for j in range(P.n) if j not in good]            # withheld or bad opening
        ps = [j for j in range(P.n) if j not in liars]
        if len(ps) < d + 1 or not P.deg_ok(post, d, ps): return "stuck", liars
    got = P.slots_of(post, d, ps)
    return ("accept" if all(gis0(gsub(a, b)) for a, b in zip(got, want)) else "reject"), liars

# ---------- release ----------
def release_block(P, votes, d, bound):
    """Votes on one stored block. Returns slot values if all n votes lie on one polynomial of degree <= d
    whose padding slots (index >= bound) are zero. (The production decoder is Guruswami-Sudan + KeyValid.)"""
    if not P.deg_ok(votes, d): return None
    s = P.slots_of(votes, d)
    if any(v % q for v in s[bound:]): return None
    return s

def evidence_verify(P, witnesses, accused, accused_share, dk_slots, d, bound, bind_padding=True):
    """witnesses: {party: share}, at least 2f of them, all on one polynomial of degree <= d that carries
    dk_slots on the bound slots (and zero padding when bind_padding). Guilty iff the accused's signed
    share is off that polynomial."""
    if len(witnesses) < 2 * P.f or accused in witnesses: return False
    ps = sorted(witnesses)
    xs = P.be[:bound] + (P.be[bound:] if bind_padding else [])
    vals = list(dk_slots[:bound]) + ([0] * (P.l - bound) if bind_padding else [])
    need = d + 1 - len(xs)
    base = ps[:need]
    px = xs + [P.al[j] for j in base]; pv = vals + [witnesses[j] for j in base]
    rest = ps[need:]
    pred = interp(px, pv, [P.al[j] for j in rest] + [P.al[accused]])
    if any((a - witnesses[j]) % q for a, j in zip(pred, rest)): return False
    return (pred[-1] - accused_share) % q != 0
