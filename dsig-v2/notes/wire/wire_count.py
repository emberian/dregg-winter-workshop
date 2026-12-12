#!/usr/bin/env python3
"""Counts for dsig-v2/notes/wire.md from an event trace of the transparent verifier
(`apply_patch.py`: `A label bytes perms`, `S perms`, `U`, `C name perms`, `Q ...`, `M h leaves sibs perms idx`, `m perms`).

Before: the measured Keccak-p[1600,12] count of each event (differences of the cumulative counter).
After: the same messages and draws under the format of wire.md section 2: a turn (the absorbs
between two draws, then the draws) of W data words and D drawn words costs ceil(W/16) + max(0, ceil(D/17) - 1)
permutations; a message of b bytes is ceil(b/8) words, a 50-byte digest 6 words. `--skip` drops
absorbs wire.md removes (labels given as a comma list)."""
import sys, math, collections, argparse

ap = argparse.ArgumentParser()
ap.add_argument("trace")
ap.add_argument("--skip", default="")
ap.add_argument("--replace", default="", help="label=words,...: absorb that many words in place of the label's data")
ap.add_argument("--turns", action="store_true", help="print every turn shape with its count")
ap.add_argument("--labels", action="store_true", help="print bytes and count per label and part")
args = ap.parse_args()
skip = set(x for x in args.skip.split(",") if x)
repl = dict((x.split("=")[0], int(x.split("=")[1])) for x in args.replace.split(",") if x)

def words(b):
    return 6 if b == 50 else (b + 7) // 8

events = []  # (kind, part, label, bytes, perms)
part, last = "init", None
merkle, q = [], None
for line in open(args.trace):
    f = line.split()
    if not f:
        continue
    k = f[0]
    if k == "A":
        cum = int(f[3]); events.append(("A", part, f[1], int(f[2]), cum - (last if last is not None else cum))); last = cum
    elif k == "S":
        cum = int(f[1]); events.append(("S", part, "", 0, cum - last)); last = cum
    elif k == "U":
        events.append(("U", part, "", 0, 0))
    elif k == "C":
        part = f[1]
    elif k == "Q":
        q = dict(x.split("=", 1) for x in f[1:])
        q["cum"] = int(q["perms"])
    elif k == "M":
        merkle.append(dict(h=int(f[1]), leaves=int(f[2]), sibs=int(f[3]), cum0=int(f[4]), idx=[int(x) for x in f[5].split(",")]))
    elif k == "m":
        merkle[-1]["cum1"] = int(f[1])

# The first absorb's own cost is not in the log (no earlier counter): it is `with_domain`, under one block.
first = events[0]
# Turns: absorbs up to the next draw, then draws up to the next absorb.
turns = []  # (part, [(label, bytes)], draws, measured perms, replayed perms)
cur = None
pos = 0  # the byte sponge's position in its 136-byte rate (today's framing, replayed)
def feed(n):
    global pos
    p = (pos + n) // 136
    pos = (pos + n) % 136
    return p
for (k, p, label, b, perms) in events:
    if k == "A":
        if cur is None or cur["draws"] > 0:
            if cur: turns.append(cur)
            cur = dict(part=p, abs=[], draws=0, perms=0, replay=0)
        cur["abs"].append((label, b)); cur["perms"] += perms
        cur["replay"] += feed(8 + len(label) + 8 + b)
    elif k == "S":
        cur["perms"] += perms
        cur["replay"] += 1 + feed(7 + 136)   # the padded copy, then "squeeze" | block absorbed back
    elif k == "U":
        cur["draws"] += 1
if cur: turns.append(cur)

def after(turn):
    w = sum(repl.get(l, words(b)) for (l, b) in turn["abs"] if l not in skip)
    d = turn["draws"]
    if d == 0:
        return (w + 15) // 16 if False else 0, w  # trailing absorbs with no draw need no permutation
    return max(1, (w + 15) // 16) + max(0, (d + 16) // 17 - 1), w

parts = collections.OrderedDict()
shape = collections.Counter(); shape_perm = collections.Counter(); shape_after = collections.Counter()
labels = collections.OrderedDict()
odd = collections.Counter()
for t in turns:
    a, w = after(t)
    s = parts.setdefault(t["part"], dict(turns=0, rounds=0, before=0, replay=0, after=0, bytes=0, words=0, draws=0))
    s["turns"] += 1; s["before"] += t["perms"]; s["replay"] += t["replay"]; s["after"] += a; s["words"] += w; s["draws"] += t["draws"]
    s["bytes"] += sum(8 + len(l) + 8 + b for (l, b) in t["abs"])
    if t["draws"] and w <= 20:
        s["rounds"] += 1
    key = (t["part"], tuple((l, b) for (l, b) in t["abs"]), t["draws"])
    shape[key] += 1; shape_perm[key] += t["perms"]; shape_after[key] += a
    for (l, b) in t["abs"]:
        x = labels.setdefault((t["part"], l), [0, 0]); x[0] += 1; x[1] += b
        if b % 8 and b != 50: odd[(l, b)] += 1

tot = dict(turns=0, rounds=0, before=0, replay=0, after=0, bytes=0, words=0, draws=0)
print(f"{'part':<16}{'turns':>7}{'small':>7}{'framed B':>10}{'words':>8}{'drawn':>7}{'measured':>10}{'transcript':>11}{'after':>7}")
for p, s in parts.items():
    print(f"{p:<16}{s['turns']:>7}{s['rounds']:>7}{s['bytes']:>10}{s['words']:>8}{s['draws']:>7}{s['before']:>10}{s['replay']:>11}{s['after']:>7}")
    for k in tot: tot[k] += s[k]
print(f"{'total':<16}{tot['turns']:>7}{tot['rounds']:>7}{tot['bytes']:>10}{tot['words']:>8}{tot['draws']:>7}{tot['before']:>10}{tot['replay']:>11}{tot['after']:>7}")
print(f"measured between transcript events {tot['before']}; of it the transcript's own (today's framing replayed) {tot['replay']}; other hashing between the events {tot['before'] - tot['replay']}")
small = [(t["replay"], after(t)[0]) for t in turns if t["draws"] and after(t)[1] <= 20]
big = sorted(((sum(repl.get(l, words(b)) for (l, b) in t["abs"] if l not in skip), t["replay"], after(t)[0], t["part"], " ".join(sorted(set(l for (l, b) in t["abs"] if b >= 400)))) for t in turns), reverse=True)[:8]
print("largest turns (words, transcript before, after, part, big labels):", "; ".join(f"{w} {r} {a} {p} [{ls}]" for (w, r, a, p, ls) in big))
if small:
    print(f"turns of at most 20 words (rounds): {len(small)}, before {sum(a for a, _ in small)} ({sum(a for a, _ in small)/len(small):.2f} each), after {sum(b for _, b in small)} ({sum(b for _, b in small)/len(small):.2f} each)")
wh = collections.Counter(after(t)[1] for t in turns if t["draws"])
print("words absorbed per turn -> turns:", " ".join(f"{w}:{n}" for w, n in sorted(wh.items())))
dh = collections.Counter(t["draws"] for t in turns)
print("words drawn per turn -> turns:", " ".join(f"{w}:{n}" for w, n in sorted(dh.items())))
if odd:
    print("absorbs not a whole number of words (label, bytes -> count):", "; ".join(f"{l} {b}: {n}" for (l, b), n in sorted(odd.items())))
if args.labels:
    for (p, l), (n, b) in labels.items():
        print(f"  {p:<14} {l:<40} x{n:<6} {b} B")
if args.turns:
    for key, n in shape.items():
        p, abs_, d = key
        desc = " ".join(f"{l.rsplit('/', 1)[-1]}:{b}" for (l, b) in abs_)
        if len(desc) > 110: desc = desc[:107] + "..."
        print(f"  {p:<12} x{n:<5} draw {d:<4} before {shape_perm[key]:<6} after {shape_after[key]:<5} | {desc}")

# The opening's Merkle part.
if q:
    folds = [int(x) for x in q["folds"].strip("[]").split(";")]
    raw = [int(x) for x in q["raw"].split(",")]
    tq, rate, n = int(q["queries"]), int(q["rate"]), int(q["bit_vars"])
    print(f"opening: 2^{n} bits, rate 1/{1<<rate}, folds {folds}, final {q['final']}, {tq} queries, {q['claims']} claims")
    prev = q["cum"]
    tot_b = tot_o = tot_r = tot_full = 0; leaf_b = leaf_r = 0; dig_o = dig_r = dig_full = 0
    cur_raw = raw[:]
    for s, m in enumerate(merkle):
        k = folds[s]
        if s > 0:
            cur_raw = [x >> k for x in cur_raw]
        leafw = (1 << k) * (1 if s == 0 else 5)
        per_leaf = leafw // 17 + 1
        lp = m["cum0"] - prev; nodes = m["cum1"] - m["cum0"]; prev = m["cum1"]
        assert lp == m["leaves"] * per_leaf, (lp, m["leaves"], per_leaf)
        assert sorted(set(cur_raw)) == m["idx"]
        h = m["h"]
        best = min(range(0, h + 1), key=lambda c: tq * (h - c) + (1 << c) - 1)
        rn = tq * (h - best) + (1 << best) - 1
        print(f"  stage {s}: height {h}, leaf {leafw} words ({per_leaf} perm), distinct fibers {m['leaves']} of {tq}; merged: {nodes} nodes, {m['sibs']} siblings; "
              f"full paths: {tq*h} nodes; canopy at depth {best}: {rn} nodes, {tq*(h-best) + (1<<best)} digests")
        tot_b += nodes; tot_full += tq * h; tot_r += rn; leaf_b += lp; leaf_r += tq * per_leaf
        dig_o += m["sibs"]; dig_r += tq * (h - best) + (1 << best); dig_full += tq * h
    print(f"  nodes: merged {tot_b}, full paths {tot_full}, canopy paths {tot_r}; leaf permutations: distinct {leaf_b}, per query {leaf_r}")
    print(f"  digests sent: merged {dig_o} ({dig_o*50} B at 50, {dig_o*48} B at 48), full paths {dig_full} ({dig_full*48} B), canopy paths {dig_r} ({dig_r*48} B)")
    print(f"  per query (merged, today): {(tot_b+leaf_b)/tq:.1f} permutations; canopy paths: {(tot_r+leaf_r)/tq:.1f}; full paths: {(tot_full+leaf_r)/tq:.1f}")
    print(f"total before: between transcript events {tot['before']} (transcript {tot['replay']}) + leaves {leaf_b} + nodes {tot_b} = {tot['before']+leaf_b+tot_b}")
    print(f"total after : transcript {tot['after']} + leaves {leaf_b} + nodes {tot_b} = {tot['after']+leaf_b+tot_b} (merged);  {tot['after']+leaf_r+tot_r} (canopy paths);  {tot['after']+leaf_r+tot_full} (full paths)")
