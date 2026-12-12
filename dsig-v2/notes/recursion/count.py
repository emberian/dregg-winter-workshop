import re, sys
R = 136
class T:
    def __init__(s): s.pos = 0; s.perms = 0; s.buf = 0
    def raw(s, n):
        for _ in range(n):
            s.pos += 1
            if s.pos == R: s.perms += 1; s.pos = 0
    def absorb(s, label, n): s.raw(8 + len(label) + 8 + n); s.buf = 0
    def refill(s): s.perms += 1; s.raw(7 + 136); s.buf = 17
    def u64(s):
        if s.buf < 1: s.refill()
        s.buf -= 1
    def ext(s):
        for _ in range(5): s.u64()

def transcript(proto, n, K, folds, fv, Q, pow_bits):
    t = T(); t.absorb("dsig-v2/bin-transcript", len(proto))
    t.absorb("binpcs/params", 14 + 8 * (8 + len(folds)))
    t.absorb("binpcs/root0", 50); t.absorb("binpcs/num_claims", 8)
    for _ in range(K): t.absorb("binpcs/point", 40 * n); t.absorb("binpcs/value", 40)
    p_bind = t.perms
    for _ in range(K): t.absorb("binpcs/lanes", 2560)
    t.ext(); t.ext()
    p_lanes = t.perms - p_bind
    for s, k in enumerate(folds):
        for _ in range(k):
            t.absorb("binpcs/sumcheck", 80); t.absorb("binpcs/fold_terms", 80); t.ext(); t.ext()
        if s + 1 < len(folds): t.absorb("binpcs/inner_root", 50)
    p_fold = t.perms - p_bind - p_lanes
    t.absorb("binpcs/final", 40 * (2 ** fv + 1))
    for _ in range(fv): t.absorb("binpcs/sumcheck", 80); t.ext()
    p_final = t.perms - p_bind - p_lanes - p_fold
    if pow_bits: t.absorb("binpcs/pow", 8); t.u64()
    for _ in range(Q): t.u64()
    p_q = t.perms - p_bind - p_lanes - p_fold - p_final
    return dict(bind=p_bind, lanes=p_lanes, fold=p_fold, final_tail=p_final, pow_queries=p_q, total=t.perms)

def leafp(nbytes): return nbytes // R + 1

rows = []
for line in open(sys.argv[1]):
    m = re.match(r"row (\d+) claims (\d+) rate (\d+) folds \[([\d, ]+)\] final (\d+) queries (\d+) pow (\d+) d0 (\d+) proof_bytes (\d+) ops \[([\d, ]+)\](.*)", line)
    n, K, rate = int(m[1]), int(m[2]), int(m[3]); folds = [int(x) for x in m[4].split(",")]
    fv, Q, pw, d0, pb = int(m[5]), int(m[6]), int(m[7]), int(m[8]), int(m[9]); ops = [int(x) for x in m[10].split(",")]
    st = [dict(k=int(a), L=int(b), sibs=int(c), nodes=int(d)) for a, b, c, d in re.findall(r"k=(\d+),fibers=(\d+),sent=\d+,sibs=(\d+),nodes=(\d+)", m[11])]
    w = n - 6; tf = sum(folds); proto = f"binpcs-count/c{n}k{K}"
    tr = transcript(proto, n, K, folds, fv, Q, pw)
    leaves = sum(s["L"] * leafp((8 if i == 0 else 40) * 2 ** s["k"]) for i, s in enumerate(st))
    nodes = sum(s["nodes"] for s in st)
    perm_total = tr["total"] + leaves + nodes
    # GF(2^320) products as the model computes them (Horner rounds; squarings are Frobenius, free)
    cols = K * (63 + 64)
    sigma = (K - 1) + (K - 1) * 64 + 319 + 320
    sc = 4 * tf + 2 * fv
    fin = 2 ** fv - 1
    frobc_const = 64 * 64; frobc = 320
    weval = K * 320 * (w + 1) + (K - 1)
    fold = sum(s["L"] * 2 * (2 ** s["k"] - 1) for s in st)
    dF = fv + rate; fcw_const = (fv + 1) * 2 ** (dF - 1)
    data_mults = cols + sigma + sc + fin + frobc + weval + fold
    rows.append((n, K, folds, fv, rate, Q, pw, pb, ops, st, tr, leaves, nodes, perm_total,
                 dict(cols=cols, sigma=sigma, sumcheck=sc, finalEval=fin, wEval=frobc + weval, wEval_const=frobc_const,
                      folds=fold, fcw_const=fcw_const, data=data_mults, with_const=data_mults + frobc_const + fcw_const)))
for r in rows:
    n, K, folds, fv, rate, Q, pw, pb, ops, st, tr, leaves, nodes, pt, f = r
    print(f"row {n} K={K} folds={folds} fv={fv} rate=1/{2**rate} Q={Q} pow={pw} proof={pb}B")
    print(f"  perms: transcript {tr} leaves {leaves} nodes {nodes} total {pt}  | rust Perm12 {ops[5]} (diff {ops[5]-pt})")
    print(f"  ext mults: {f}  | rust ExtMul {ops[0]} ExtScalarMul {ops[1]} ExtSquare {ops[2]} BaseMul {ops[3]}")
