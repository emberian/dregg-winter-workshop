# Cost model, bytes per validator per key. python3 -I cost.py
# Elements of GF(3329) are 1.5 B; K = GF(3329^11) elements 16.5 B; hashes 32 B. Every figure is a formula, not a measurement.
import math
EL, KE, H = 1.5, 16.5, 32
BITS, COEF, EK = 6144, 768, 1184

def params(n, l):
    f = (n - 1) // 3; D = f + l - 1
    return dict(n=n, f=f, l=l, D=D, Dc=f + 2 * l - 2, Dt=f + 3 * l - 3, e=n / (n - f))

def batch_overhead(n, f, l, K, levels=3):
    """per validator per batch: (p2p bytes, chain bytes posted)."""
    N = BITS * K / l
    k = N ** (1 / levels)
    em = 2 * levels * k + 4                      # Extend-Mults of the square check
    p2p = em * 2 * KE                            # one K element to the king, one back
    p2p += em * 2 * 11 * EL * n / (n - f)        # double sharings over K, dealt and extracted
    p2p += 8 * 11 * EL * n / (n - f)             # blinds
    chain = 2 * H + (levels + 2) * KE + 10 * KE + H   # coin commit/reveal, opened shared coins, 10 check posts, opening root
    return p2p, chain

def pk(n, l, K, d1p=False, levels=3):
    p = params(n, l); f, D, Dc, Dt, e = p["f"], p["D"], p["Dc"], p["Dt"], p["e"]
    assert 2 * D + 1 <= n and Dt <= 2 * f and D <= (n - f) ** 2 / n and COEF % l == 0, (n, l)
    rows = BITS / l * 1.002
    phx = (n - D - 2) / n if d1p else 1
    pho = l / n if d1p else 1          # mask defined on the 2D+1 basis only: l explicit shares per dealt mask
    phin = (n - Dc - 2) / n if d1p else 1
    phout = (n - f - 1) / n if d1p else 1
    it = {}
    it["x rows dealt"] = rows * e * phx
    it["zero masks dealt"] = rows * e * pho
    it["squares to collector"] = rows * (2 * D + 1) / n
    it["U, C from collector"] = rows * 2
    it["transpose pairs dealt"] = COEF / l * e * (phin + phout)
    it["masked rows to king + images back"] = COEF / l * 2
    it["t-hat shares to king"] = COEF / l
    it["t-hat re-randomising masks dealt"] = COEF / l * e * ((n - (Dt - l) - 2) / n if d1p else 1)
    sent = sum(it.values()) * EL
    bp, bc = batch_overhead(n, f, l, K, levels)
    return dict(p, K=K, items={k: v * EL for k, v in it.items()}, sent=sent, batch_p2p=bp / K, chain_post=bc / K + EK / n,
                recv_chain=EK + n * bc / K, vote=COEF / l * EL, deg_store=D)

def pf(n, lb, lf, K, d1p=False, levels=3):
    p = params(n, lb); f, D, Dc, e = p["f"], p["D"], p["Dc"], p["e"]
    Df = f + lf - 1
    assert 2 * D + 1 <= n and f + 3 * lb - 3 <= 2 * f and f + 2 * lf - 2 <= 2 * f and Df <= (n - f) ** 2 / n
    rows = BITS / lb * 1.002
    fbl = 6 * math.ceil(128 / lf)                # fibre blocks per key for s-hat (same for e-hat, t-hat)
    phx = (n - D - 2) / n if d1p else 1
    pho = lb / n if d1p else 1
    phin = (n - Dc - 2) / n if d1p else 1
    phout = (n - f - 1) / n if d1p else 1
    it = {}
    it["x rows dealt"] = rows * e * phx
    it["zero masks dealt"] = rows * e * pho
    it["squares to collector"] = rows * (2 * D + 1) / n
    it["U, C from collector"] = rows * 2
    it["NTT pairs dealt (s and e)"] = e * (2 * COEF / lb * phin + 2 * fbl * phout)
    it["masked rows to king + images back"] = 2 * COEF / lb + 2 * fbl
    it["t-hat shares to king"] = fbl
    it["t-hat re-randomising masks dealt"] = fbl * e * ((n - (f + lf - 2) - 2) / n if d1p else 1)
    sent = sum(it.values()) * EL
    bp, bc = batch_overhead(n, f, lb, K, levels)
    return dict(p, K=K, items={k: v * EL for k, v in it.items()}, sent=sent, batch_p2p=bp / K, chain_post=bc / K + EK / n,
                recv_chain=EK + n * bc / K, vote=fbl * EL, deg_store=Df)

def unpacked(n, d1=False, d1p=False):
    f = (n - 1) // 3; e = n / (n - f)
    x = BITS * e * ((n - f - 2) / n if d1p else 1)
    o = 0 if d1 else BITS * e
    sq = BITS * ((2 * f + 1) / n if d1 else 1)
    sent = (x + o + sq) * EL
    chain = COEF * EL + 210                      # t-hat shares + the measured ~210 B of other posts
    return dict(sent=sent + chain, chain_post=chain, recv_chain=n * chain, vote=COEF * EL)

def show(name, r, note=""):
    tot_sent = r["sent"] + r.get("batch_p2p", 0) + r["chain_post"] - (EK / r["n"] if "n" in r else 0)
    print(f"{name:44s} sent {tot_sent:8.0f} B   chain received {r['recv_chain']:9.0f} B   vote {r['vote']:6.1f} B  {note}")
    return tot_sent

if __name__ == "__main__":
    for n in (100, 2000):
        f = (n - 1) // 3
        print(f"\n=== n = {n}, f = {f} ===  (per validator per key; 'sent' = p2p + own chain posts, excluding the king's ek post)")
        for nm, d1, d1p in (("unpacked (today)", False, False), ("unpacked + D1", True, False), ("unpacked + D1 + D1'", True, True)):
            u = unpacked(n, d1, d1p)
            print(f"{nm:44s} sent {u['sent']:8.0f} B   chain received {u['recv_chain']:9.0f} B   vote {u['vote']:6.1f} B")
        l = 12 if n == 100 else 192
        lf = 12 if n == 100 else 128
        for K in ((96, 7200) if n == 100 else (1536, 7296)):
            for d in (False, True):
                r = pk(n, l, K, d); show(f"PK  l={l} K={K}{' +D1p' if d else ''}", r, f"D={r['D']} Dc={r['Dc']} Dt={r['Dt']} 2f={2*f}")
                r2 = pf(n, l, lf, K, d); show(f"PF  l={l}/{lf} K={K}{' +D1p' if d else ''}", r2)
        r = pk(n, l, 7200 if n == 100 else 7296, False)
        print("  PK breakdown (B/key):", {k: round(v, 1) for k, v in r["items"].items()}, "batch p2p/key", round(r["batch_p2p"], 1), "chain posts/key", round(r["chain_post"] - EK / n, 2))
        r = pk(n, l, 7200 if n == 100 else 7296, True)
        print("  PK+D1p breakdown (B/key):", {k: round(v, 1) for k, v in r["items"].items()})
        r = pf(n, l, lf, 7200 if n == 100 else 7296, False)
        print("  PF breakdown (B/key):", {k: round(v, 1) for k, v in r["items"].items()})
        print("  constraints at l: 2D+1 =", 2 * r["D"] + 1, "<= n; silent tolerated in the squaring step:", n - 2 * r["D"] - 1,
              "; GS release bound (n-f)^2/n =", round((n - f) ** 2 / n, 1), ">= D =", r["D"])
        # the trade line for the stored sharing
        for ls in ((1, 4, 6, 8, 10, 12, 16) if n == 100 else (1, 64, 128, 160, 192, 223, 256)):
            D = f + ls - 1
            uniq = (n - D - 1) // 2
            gs = n - math.isqrt(n * D) - 1
            ratio = (n - f) ** 2 / (n * D)
            mult = "-" if ratio <= 1 else str(math.floor(1 / (ratio - 1)) + 1)
            print(f"    stored width {ls:4d}: degree {D:5d}, vote {COEF / ls * EL:7.1f} B, reconstruct from {D + 1}, wrong votes corrected: unique {uniq}, list+KeyValid {gs} ({'covers f' if gs >= f else 'below f'}), GS multiplicity needed for f wrong votes: {mult}")
