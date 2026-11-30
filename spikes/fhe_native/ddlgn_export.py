"""Export a discretized DDLGN drafter (drafter_acceptance.py --which ddlgn) as a panzk-xorand circuit.

Every gate is a two-input Boolean function f(a, b). Over GF(2) it is
    f = c0 + ca a + cb b + cab a b,   c0 = f00, ca = f00+f10, cb = f00+f01, cab = f00+f01+f10+f11.
With cab = 0 the gate is affine and is folded into an XOR form (no row, no commitment). With cab = 1
    f = (a + cb)(b + ca) + (c0 + ca cb),
one row `w(out) = A(w) B(w) + C(w)` of the panzk-xorand circuit. So the row count is the number of
live AND-family gates and the circuit's AND depth is the body's AND depth.

The circuit's outputs are the head gates, class-major (class j owns gates j*G .. j*G+G-1). The
group sums and argmax are not in the circuit: the verifier recomputes them from the public output
bits. An output whose form is not a single wire gets one more row `0 * 0 + form`.

Writes <out>.xorand (circuit text) and <out>.io.json (input bits, expected output bits and class
for one test position, from the torch model's hard forward pass). Before writing, it evaluates the
circuit text and refuses to write if its outputs differ from the torch hard forward on any of
--check positions.
"""
import argparse, json
import numpy as np, torch

ap = argparse.ArgumentParser()
ap.add_argument("--model", required=True, help="the .pt written by drafter_acceptance.py")
ap.add_argument("--data", required=True)
ap.add_argument("--out", required=True)
ap.add_argument("--check", type=int, default=256)
a = ap.parse_args()
S = torch.load(a.model)
st, codes, top, args = S["state"], S["codes"], S["top"], S["args"]
L = args["layers"]; classes = args["classes"]; k = args["k"]
if args.get("hidden_feat"):
    raise SystemExit("export of the hidden-feature variant is not implemented")
G = args["width"] // (classes + 1)
gates = [st[f"L.{i}.w"].argmax(1) for i in range(L)]
ias = [st[f"L.{i}.ia"] for i in range(L)]
ibs = [st[f"L.{i}.ib"] for i in range(L)]
n_in = codes.shape[1] * k
n_out = G * (classes + 1)

def anf(g):
    f00, f01, f10, f11 = g & 1, (g >> 1) & 1, (g >> 2) & 1, (g >> 3) & 1
    return f00, f00 ^ f10, f00 ^ f01, f00 ^ f01 ^ f10 ^ f11

# liveness, backwards from the head
live = [None] * L
need = torch.zeros(args["width"], dtype=torch.bool); need[:n_out] = True
for i in reversed(range(L)):
    live[i] = need.clone()
    g = gates[i]
    ua = torch.tensor([anf(int(x))[1] | anf(int(x))[3] for x in range(16)], dtype=torch.bool)[g]
    ub = torch.tensor([anf(int(x))[2] | anf(int(x))[3] for x in range(16)], dtype=torch.bool)[g]
    prev = n_in if i == 0 else args["width"]
    need = torch.zeros(prev, dtype=torch.bool)
    need[ias[i][live[i] & ua]] = True; need[ibs[i][live[i] & ub]] = True

# forms: (const bit, frozenset of wires)
forms = [(0, frozenset([j])) for j in range(n_in)]
rows = []

def fmt(f):
    return " ".join([str(f[0])] + [str(w) for w in sorted(f[1])])

def xor(f, g):
    return (f[0] ^ g[0], f[1] ^ g[1])

ZERO = (0, frozenset())
for i in range(L):
    nf = [None] * len(gates[i])
    for j in torch.nonzero(live[i]).flatten().tolist():
        c0, ca, cb, cab = anf(int(gates[i][j]))
        A, B = forms[int(ias[i][j])], forms[int(ibs[i][j])]
        if cab == 0:
            f = (c0, frozenset())
            if ca: f = xor(f, A)
            if cb: f = xor(f, B)
        else:
            out = n_in + len(rows)
            rows.append((out, xor(A, (cb, frozenset())), xor(B, (ca, frozenset())), (c0 ^ (ca & cb), frozenset())))
            f = (0, frozenset([out]))
        nf[j] = f
    forms = nf
outs = []
for j in range(n_out):
    f = forms[j]
    if f[0] == 0 and len(f[1]) == 1:
        outs.append(f)
    else:
        out = n_in + len(rows)
        rows.append((out, ZERO, ZERO, f))
        outs.append((0, frozenset([out])))
text = "\n".join([f"xorand inputs {n_in} rows {len(rows)} outputs {len(outs)}"]
                 + [f"{o} | {fmt(A)} | {fmt(B)} | {fmt(C)}" for o, A, B, C in rows]
                 + [fmt(f) for f in outs]) + "\n"

def eval_circuit(bits):
    w = list(bits)
    ev = lambda f: (f[0] + sum(w[x] for x in f[1])) & 1
    for o, A, B, C in rows:
        w.append((ev(A) & ev(B)) ^ ev(C))
    return [ev(f) for f in outs]

# torch hard forward on test positions, same features as drafter_acceptance.py
Z = np.load(a.data)
tok, ds = Z["tokens"].astype(np.int64), Z["doc_start"]
docid = np.cumsum(ds) - 1
pos = np.arange(len(tok)) - np.flatnonzero(ds)[docid]
V = codes.shape[0] - 1
te = np.flatnonzero(docid % 10 == 9)
rng = np.random.default_rng(0)
pick = rng.choice(te, a.check, replace=False)
def feat(t):
    ctx = [tok[t - j] if pos[t] >= j else V for j in range(k)]
    return codes[torch.tensor(ctx)].flatten()
COEF_TT = torch.tensor([[(g >> 0) & 1, (g >> 1) & 1, (g >> 2) & 1, (g >> 3) & 1] for g in range(16)])
def torch_hard(x):
    for i in range(L):
        A, B = x[ias[i]].long(), x[ibs[i]].long()
        tt = COEF_TT[gates[i]]  # f00 f01 f10 f11
        x = tt.gather(1, (2 * A + B).unsqueeze(1)).squeeze(1)
    return x[:n_out].tolist()
bad = 0
for t in pick:
    x = feat(int(t))
    if eval_circuit([int(v) for v in x.tolist()]) != torch_hard(x):
        bad += 1
if bad:
    raise SystemExit(f"circuit disagrees with the torch hard forward on {bad}/{a.check} positions")
t = int(pick[0]); x = feat(t)
ob = torch_hard(x)
sums = np.array(ob).reshape(classes + 1, G).sum(1)
cls = int(sums.argmax())
open(a.out + ".xorand", "w").write(text)
json.dump({"inputs": "".join(str(int(v)) for v in x.tolist()), "outputs": "".join(map(str, ob)), "group": G,
           "classes": classes + 1, "class": cls, "token": int(top[cls]) if cls < classes else None,
           "label": int(Z["labels"][t]), "position": t,
           "rows": len(rows), "live_and_rows": sum(1 for r in rows if r[1] != ZERO), "inputs_n": n_in},
          open(a.out + ".io.json", "w"))
print(f"rows {len(rows)} outputs {len(outs)} inputs {n_in}; circuit == torch hard forward on {a.check} positions")
