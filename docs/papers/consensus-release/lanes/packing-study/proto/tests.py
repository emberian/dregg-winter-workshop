import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# Adversarial tests on the toy models. python3 -I tests.py
# Corrupt parties are 0..f-1 (all inside every king's interpolation basis). Each test states what the
# adversary does, what must happen, and (for the "mutation" lines) that the attack WORKS when the defence
# is removed, so the test is not vacuous.
from designs import *

OUT = []
def rec(name, ok, detail):
    OUT.append((name, ok, detail)); print(("PASS " if ok else "FAIL ") + name + " :: " + detail, flush=True)

def unit(P, v, scale=1):
    e = [0] * P.l; e[v] = scale
    return P.pub(e)

def allvalid(r): return bool(r.get("keys")) and all(k["valid"] for k in r["keys"])

def t_honest():
    for name, fn, kw in (("PK", run_pk, {}), ("PF", run_pf, {}), ("PK-pad(l=3)", run_pk, {"l": 3}), ("PF-pad(l=3)", run_pf, {"l": 3})):
        r = fn(11, **kw)
        rec(f"honest {name}", r["abort"] is None and allvalid(r) and all(c == "accept" for c in r["claims"]),
            f"abort={r['abort']} keys_valid={[k['valid'] for k in r['keys']]} claims={r['claims']}")

def t_bits():
    def bad_deal(tag, b, i, o):
        if tag == "x" and b == 0 and i == 0: o[0][20] = (o[0][20] + 1) % q
        return o
    r = run_pk(12, {"deal": bad_deal})
    rec("corrupt dealer: off-polynomial x share to an honest party", r["abort"] is not None, f"abort={r['abort']}")
    def sq(row, sent):
        if row == 5: sent[0] = (sent[0] + 1) % q
        return sent
    r = run_pk(13, {"sq_send": sq})
    rec("additive attack on a degree-2D square opening (one corrupt share shifted)", r["abort"] == "squares", f"abort={r['abort']}")
    def k1(row, u, c, y):
        if row == 3: u[0] = 2 * u[0] % q
        return u, c
    r = run_pk(14, {"king_uc": k1})
    rec("collector sends a wrong inverse root U", r["abort"] == "uc-product", f"abort={r['abort']}")
    def k2(row, u, c, y):
        if row == 3: c[0] = 2 * c[0] % q; u[0] = u[0] * inv(2) % q
        return u, c
    r = run_pk(15, {"king_uc": k2})
    rec("collector sends a consistent wrong pair (U, C) with U*C = 1", r["abort"] == "squares", f"abort={r['abort']}")
    def k3(row, u, c, y):
        if row % 2: u[1] = -u[1] % q; c[1] = -c[1] % q
        return u, c
    r = run_pk(16, {"king_uc": k3})
    rec("collector flips root signs (harmless: it never knows the sign of x)", r["abort"] is None and allvalid(r), f"abort={r['abort']} valid={allvalid(r)}")
    def k4(row, Ue, Ce):
        if row == 7: Ue[20] = (Ue[20] + 1) % q
        return Ue, Ce
    r = run_pk(17, {"king_uc_evals": k4})
    rec("collector sends one party an off-polynomial U evaluation", r["abort"] in ("uc-degree", "king-complaint"), f"abort={r['abort']}")
    P = Params(31, 4); rng = random.Random(18); coin = Coin(5); st = State({"king_uc_evals": k4})
    xr, U, C, sig = bit_stage(P, rng, st, 16); v = bit_checks(P, rng, coin, st, xr, U, C)
    rec("  the same, bit checks alone", v == "uc-degree", f"abort={v}")

def t_masks_and_gs():
    P = Params(31, 4)
    def bad_mask(tag, b, i, o):
        if tag == "o" and i == 0: o[0] = [(a + b_) % q for a, b_ in zip(o[0], unit(P, 2, 11))]
        return o
    r = run_pk(31, {"deal": bad_mask})
    rec("corrupt dealer's zero-mask has a nonzero slot (masks have no check of their own)", r["abort"] == "squares", f"abort={r['abort']}")
    def ms(tag, sent):
        if tag == "sq/2/c1": sent[1] = gadd(sent[1], emb(1))
        return sent
    r = run_pk(32, {"mult_send": ms})
    rec("additive attack inside the check's own multiplication (honest squares): aborts, never accepts", r["abort"] == "squares", f"abort={r['abort']}")
    # cheat on a square, then try to hide it inside the compression
    seed = 33; M = 128; ys = {}
    def k2(row, u, c, y):
        if row == 3: ys[0] = y[0]; c[0] = 2 * c[0] % q; u[0] = u[0] * inv(2) % q
        return u, c
    def hide(known_r):
        def mk(tag, w):
            if tag == "sq/0/c3":
                coin = Coin(seed * 7919 + 1)
                gam3 = coin.peek("sq/gamma", M)[3]
                e = ksc(3 * ys[0] % q, gam3)                              # claimed - true inner product, slot 0
                r_ = coin.peek("sq/r0")[0] if known_r else [7] * E
                d3 = kmul(ksc(2, kmul(ksub(r_, emb(3)), e)), kinv(ksub(r_, emb(2))))
                w[0] = gadd(w[0], d3)
            return w
        return mk
    r = run_pk(seed, {"king_uc": k2, "mult_king": hide(True)})
    rec("MUTATION compression coin known before the extra product is fixed: a wrong square is hidden",
        r["abort"] is None and not allvalid(r), f"abort={r['abort']} keys_valid={[k['valid'] for k in r.get('keys', [])]}")
    r = run_pk(seed, {"king_uc": k2, "mult_king": hide(False)})
    rec("same compensation without knowing the coin", r["abort"] == "squares", f"abort={r['abort']}")

def t_remask():
    """A sharing multiplied by a public interpolant is not fresh: one share beyond f gives away the row's bits."""
    P = Params(31, 4); rng = random.Random(51); st = State({})
    xr, U, C, sig = bit_stage(P, rng, st, 4)
    x, sg = xr[0], sig[0]
    c = P.slots_of(C[0], P.l - 1); true = [s_ * inv(c_) % q for s_, c_ in zip(P.slots_of(x, P.D), c)]   # x/c = +-1
    corrupt = list(range(P.f)); extra = 20                       # the adversary's f shares of x, plus ONE share of U*x
    hits = []
    for pat in range(1 << P.l):
        signs = [1 if pat >> u & 1 else q - 1 for u in range(P.l)]
        cand = interp(P.be + [P.al[j] for j in corrupt], [s_ * c_ % q for s_, c_ in zip(signs, c)] + [x[j] for j in corrupt], [P.al[extra]])[0]
        if U[0][extra] * cand % q == sg[extra]: hits.append(signs)
    Zv = 1
    for b_ in P.be: Zv = Zv * (P.al[extra] - b_) % q
    masked = (sg[extra] + Zv * rng.randrange(q)) % q
    hits_m = sum(1 for pat in range(1 << P.l) if True)           # every pattern stays possible: the mask value is free
    rec("MUTATION product sharing opened without re-randomising: one extra share reveals all bits of the row",
        hits == [true], f"sign patterns consistent with the opened share: {len(hits)} of {1 << P.l}; it is the true one: {hits == [true]}")
    def bad(tag, b, i, o):
        if tag == "tmask" and i == 0: o[0][22] = (o[0][22] + 1) % q
        return o
    r = run_pk(52, {"deal": bad})
    rec("corrupt dealer's re-randomising mask is off-polynomial at an honest party", r["abort"] == "fingerprint", f"abort={r['abort']} (before t-hat is visible)")

def t_naive():
    """Why degree-2D openings must stay out of the checks."""
    P = Params(31, 4); rng = random.Random(21); coin = Coin(77)
    def k2(row, u, c, y):
        if row == 3: c[0] = 2 * c[0] % q; u[0] = u[0] * inv(2) % q
        return u, c
    corrupt = list(range(P.f)); honest = list(range(P.f, P.n))
    def rush(post):
        # corrupt parties post last: choose Q of degree <= 2D - l through post_j / Z(alpha_j) on the honest points
        Z = lambda x: __import__("functools").reduce(lambda a, b: a * (x - b) % q, P.be, 1)
        dq = 2 * P.D - P.l
        pts = honest + corrupt[:dq + 1 - len(honest)]
        vals = [gmul(inv(Z(P.al[j])), post[j]) for j in honest] + [KZ] * (dq + 1 - len(honest))
        rest = [j for j in corrupt if j not in pts]
        qv = interp([P.al[j] for j in pts], vals, [P.al[j] for j in corrupt])
        for j, v in zip(corrupt, qv): post[j] = gmul(Z(P.al[j]), v)
        return post
    st = State({"king_uc": k2, "naive_post": rush})
    xr, U, C, sig = bit_stage(P, rng, st, 16)
    fooled = naive_square_check(P, rng, coin, st, xr, C)
    st2 = State({"king_uc": k2})
    honest_only = naive_square_check(P, rng, coin, State({}), xr, C)
    real = bit_checks(P, rng, coin, st2, xr, U, C)
    rec("MUTATION naive degree-2D square check is passed by a rushing adversary", fooled and not honest_only,
        f"naive check with rushing corrupt posts: {'accepts' if fooled else 'rejects'}; without them: {'accepts' if honest_only else 'rejects'}")
    rec("same cheat against the degree-D inner-product check", real == "squares", f"abort={real}")

def t_map(fn, tag, name, seed):
    P = Params(31, 4)
    def bad_pair(tg, b, i, o):
        if tg.startswith(tag) and i == 0:
            nin = len(o) // 2; u = unit(P, 1, 19)
            o[nin] = [(a + b_) % q for a, b_ in zip(o[nin], u)]           # R_out[0] slot 1 shifted by 19
        return o
    r = fn(seed, {"deal": bad_pair})
    rec(f"{name}: corrupt dealer's pair with R_out != L(R_in)", r["abort"] == "map", f"abort={r['abort']}")
    def badg(tg, G):
        G[2] = [(a + b_) % q for a, b_ in zip(G[2], unit(P, 0, 5))]
        return G
    r = fn(seed + 1, {"king_g": badg})
    rec(f"{name}: king returns a wrong image", r["abort"] == "map", f"abort={r['abort']}")
    def badg2(tg, G):
        G[2][25] = (G[2][25] + 1) % q
        return G
    r = fn(seed + 2, {"king_g": badg2})
    rec(f"{name}: king returns an off-polynomial evaluation to one party", r["abort"] in ("out-degree", "map-degree"), f"abort={r['abort']}")
    def send(tg, sent):
        sent[0][0] = (sent[0][0] + 1) % q
        return sent
    r = fn(seed + 3, {"tr_send": send})
    rec(f"{name}: corrupt party shifts its masked share to the king", r["abort"] == "king-complaint", f"abort={r['abort']}")
    # kernel shift with a predicted challenge
    g = random.Random(seed + 4)
    nout = 16 if fn is run_pk else 16
    lamfix = [[[g.randrange(q) for _ in range(E)] for _ in range(P.l)] for _ in range(nout)]
    chal = [lamfix[o][v] for o in range(3) for v in range(P.l)]           # 12 unknowns, 11 equations
    delta = kernel_vector(chal, g)
    def kern(tg, b, i, o):
        if tg.startswith(tag) and i == 0:
            nin = len(o) // 2
            for oo in range(3):
                sh = P.pub([delta[oo * P.l + v] for v in range(P.l)])
                o[nin + oo] = [(a + b_) % q for a, b_ in zip(o[nin + oo], sh)]
        return o
    r = fn(seed + 5, {"deal": kern, "predict_lam": True, "lam": lamfix})
    rec(f"MUTATION {name}: kernel shift of the pair, challenge known before dealing", r["abort"] is None and not allvalid(r),
        f"abort={r['abort']} keys_valid={[k['valid'] for k in r.get('keys', [])]}  (accepted key without a secret key)")
    r = fn(seed + 5, {"deal": kern})
    rec(f"{name}: same kernel shift, coin drawn after the outputs are fixed", r["abort"] == "map", f"abort={r['abort']}")
    def rushfix(tg, post, post_d):
        Pp = Params(31, 4); honest = list(range(Pp.f, Pp.n))
        fit = interp([Pp.al[j] for j in honest[:Pp.Dt + 1]], [post[j] for j in honest[:Pp.Dt + 1]], [Pp.al[j] for j in range(Pp.f)])
        for j in range(Pp.f): post[j] = fit[j]
        return post, post_d
    r = fn(seed + 1, {"king_g": badg, "tr_post": rushfix})
    rec(f"{name}: wrong image plus corrupt posts chosen after seeing honest posts", r["abort"] == "map", f"abort={r['abort']} (degree <= 2f: honest posts fix the polynomial)")

def t_padding():
    P = Params(31, 3)
    def badg(tg, G):                      # PK: last tile (index 5 of each key) has rows [15, pad, pad]
        G[5] = [(a + b_) % q for a, b_ in zip(G[5], unit(P, 2, 7))]
        return G
    r = run_pk(41, {"king_g": badg}, l=3)
    rec("PK-pad: nonzero value planted in a padding slot of a stored block (king)", r["abort"] == "map", f"abort={r['abort']}")
    def bad_pair(tg, b, i, o):
        if tg == "tp" and i == 0:
            nin = len(o) - 18
            o[nin + 5] = [(a + b_) % q for a, b_ in zip(o[nin + 5], unit(P, 1, 3))]
        return o
    r = run_pk(42, {"deal": bad_pair}, l=3)
    rec("PK-pad: nonzero padding planted through a dealt pair", r["abort"] == "map", f"abort={r['abort']}")
    def badg_f(tg, G):                    # PF: fibre block 1 of every (p, c) holds 1 fibre + 2 padding slots
        G[1] = [(a + b_) % q for a, b_ in zip(G[1], unit(P, 2, 7))]
        return G
    r = run_pf(43, {"king_g": badg_f}, l=3)
    rec("PF-pad: nonzero value planted in a padding slot of a fibre block", r["abort"] == "map", f"abort={r['abort']}")
    # release-time framing through a padding slot (the audit's P0-4 construction)
    r = run_pk(44, l=3); P = r["P"]; nt = r["ntile"]
    blk = r["stored"][0 * nt + 5]; dk = P.slots_of(blk, P.D)             # bound = 1: slots (s-hat_15, 0, 0)
    corrupt = list(range(P.f)); wit_h = list(range(P.f, 2 * P.f)); extra = 2 * P.f
    xs = [P.be[0], P.be[1]] + [P.al[j] for j in wit_h + [extra]]          # Q: 0 on the bound slot, 1 on padding, 0 on 11 honest
    Q = interp(xs, [0, 1] + [0] * (P.f + 1), P.al)
    wit = {j: (blk[j] + Q[j]) % q for j in corrupt}; wit.update({j: blk[j] for j in wit_h})
    victim = 25
    framed = evidence_verify(P, wit, victim, blk[victim], dk, P.D, 1, bind_padding=False)
    bound = evidence_verify(P, wit, victim, blk[victim], dk, P.D, 1, bind_padding=True)
    agree = sum(1 for j in range(P.n) if (blk[j] + (Q[j] if j in corrupt else 0)) % q == (blk[j] + Q[j]) % q)
    rec("MUTATION padding unbound: f corrupt witnesses frame an honest validator", framed,
        f"evidence against honest validator {victim} verifies={framed}; the forged polynomial agrees with {agree} of {P.n} votes (n-f={P.n - P.f})")
    rec("padding bound to zero: the same evidence is rejected", not bound, f"verifies={bound}")
    honest_ev = evidence_verify(P, {j: blk[j] for j in range(P.f, 3 * P.f)}, 0, (blk[0] + Q[0]) % q, dk, P.D, 1)
    rec("true evidence against a corrupt voter still verifies", honest_ev, f"verifies={honest_ev}")

def t_open(fn, name, seed):
    P = Params(31, 4); g = random.Random(seed)
    def ek_shift(claimed, predicted):
        ch = predicted or [[g.randrange(q) for _ in range(E)] for _ in range(len(claimed))]
        d = kernel_vector(ch[:12], g)
        for r_ in range(12): claimed[r_][0] = (claimed[r_][0] + d[r_]) % q
        return claimed
    r = fn(seed, {"king_ek": ek_shift, "predict_claim": True})
    rec(f"MUTATION {name}: king shifts 12 coefficients of t-hat in the kernel of a challenge it already knows",
        r["claims"][0] == "accept" and not allvalid(r), f"claims={r['claims']} keys_valid={[k['valid'] for k in r['keys']]}")
    r = fn(seed, {"king_ek": ek_shift})
    rec(f"{name}: same shift, claim coin drawn after the post; next king posts the same t-hat (no re-run)",
        r["claims"][:2] == ["reject", "accept"] and allvalid(r), f"claims={r['claims']} keys_valid={[k['valid'] for k in r['keys']]}")
    def com_bad(com):
        com[0]["vals"][0] = (com[0]["vals"][0] + 1) % q
        return com
    def fp_consistent(phi, com, eta):
        phi[0] = gadd(com[0]["blind"], lin(eta, com[0]["vals"]))
        return phi
    r = fn(seed + 1, {"commit": com_bad, "fp_post": fp_consistent})
    rec(f"{name}: corrupt party commits to a wrong share and posts the matching fingerprint", r["abort"] == "fingerprint",
        f"abort={r['abort']} (before t-hat is visible)")
    r = fn(seed + 1, {"commit": com_bad})
    rec(f"{name}: wrong commitment, true fingerprint: its opening is rejected, t-hat still opens", r["abort"] is None and allvalid(r) and 0 not in r["authentic"],
        f"authentic={len(r['authentic'])} of {P.n}, party 0 excluded={0 not in r['authentic']}, keys_valid={allvalid(r)}")
    def withhold(msgs):
        for j in range(P.f): msgs[j] = None
        return msgs
    r = fn(seed + 2, {"open_send": withhold})
    rec(f"{name}: all f corrupt parties withhold their openings after the checks", r["abort"] is None and allvalid(r),
        f"authentic={len(r['authentic'])}, claims={r['claims']}, keys_valid={allvalid(r)}")
    def lie(msgs):
        for j in range(P.f): msgs[j]["vals"][3] = (msgs[j]["vals"][3] + 5) % q
        return msgs
    r = fn(seed + 3, {"open_send": lie})
    rec(f"{name}: all f corrupt parties open shares that differ from their commitments", r["abort"] is None and allvalid(r) and len(r["authentic"]) == P.n - P.f,
        f"authentic={len(r['authentic'])}, keys_valid={allvalid(r)}")
    def cp(post):
        post[0] = gadd(post[0], emb(1)); post[3] = gadd(post[3], emb(9))
        return post
    r = fn(seed + 4, {"claim_post": cp})
    rec(f"{name}: corrupt parties post wrong claim-check values for an honest king", r["claims"] == ["accept"] and sorted(r["liars"]) == [0, 3] and allvalid(r),
        f"claims={r['claims']} identified={sorted(r['liars'])}")

if __name__ == "__main__":
    t_honest(); t_bits(); t_masks_and_gs(); t_remask(); t_naive()
    t_map(run_pk, "tp", "PK transpose", 100); t_map(run_pf, "ntt", "PF NTT step", 200)
    t_padding()
    t_open(run_pk, "PK", 300); t_open(run_pf, "PF", 400)
    bad = [o for o in OUT if not o[1]]
    print(f"\n{len(OUT) - len(bad)} of {len(OUT)} as expected")
    sys.exit(1 if bad else 0)
