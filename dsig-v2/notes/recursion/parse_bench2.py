"""Summarise lane-v bench 2 (sem_vm hiding mode, Ligero vs CosetBaseFold) from logs/bench2."""
import os, re, sys
D = sys.argv[1]
rows = []
for f in sorted(os.listdir(D)):
    m = re.match(r"t(\d+)-(ligero|basefold)-(e80|s128)-(tree|merkle)(\d+)\.out$", f)
    if not m:
        continue
    th, mode, prof, book, size = m.groups()
    out = open(os.path.join(D, f)).read()
    err = open(os.path.join(D, f[:-4] + ".err")).read()
    g = lambda pat, s=out: (re.search(pat, s) or [None, None])[1]
    bits = g(r"data half 2\^(\d+) bits")
    proof = g(r"^proof (\d+) B", )
    proof = re.search(r"^proof (\d+) B, opening (\d+) B", out, re.M)
    pm = re.search(r"prove min ([\d.]+) s(?: \(over (\d+)\))?, verify min ([\d.]+) ms", out)
    rss = g(r"maxrss_kb (\d+)", err)
    phases = {}
    co = []
    cur = []
    for line in err.splitlines():
        if line.startswith("-- rep") and "prove" in line:
            if cur:
                co.append(cur)
            cur = []
        t = re.match(r"\[slab\]\s+([\d.]+) ms\s+(.*?)\s{2}", line)
        if not t:
            continue
        ms, name = float(t.group(1)), t.group(2)
        key = "commit" if name == "zk commit" else "batch" if name == "zk batch" else "open" if name == "zk open" else "co"
        cur.append((key, ms))
    if cur:
        co.append(cur)
    per = {}
    for rep in co:
        agg = {}
        for k, ms in rep:
            agg[k] = agg.get(k, 0.0) + ms
        for k, v in agg.items():
            per.setdefault(k, []).append(v)
    mins = {k: min(v) for k, v in per.items()}
    rows.append(dict(th=int(th), mode=mode, prof=prof, wl=f"{book} {size}", bits=bits,
                     proof=int(proof.group(1)) if proof else None, opening=int(proof.group(2)) if proof else None,
                     prove=float(pm.group(1)) if pm else None, preps=pm.group(2) if pm else None,
                     verify=float(pm.group(3)) if pm else None, rss=int(rss) if rss else None, **mins))
order = {"tree 10": 0, "tree 13": 1, "merkle 512": 2, "merkle 4096": 3}
rows.sort(key=lambda r: (r["th"] != 8, r["prof"], order[r["wl"]], r["mode"]))
print("| threads | profile | workload | table | backend | proof B | opening B | prove s | commit | coprocs | batch | open | rest | verify ms | peak RSS GB |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    if r["prove"] is None:
        print(f"| {r['th']} | {r['prof']} | {r['wl']} | | {r['mode']} | (incomplete) |")
        continue
    ph = sum(r.get(k, 0) for k in ("commit", "co", "batch", "open")) / 1e3
    f = lambda k: f"{r.get(k, 0)/1e3:.2f}"
    print(f"| {r['th']} | {r['prof']} | {r['wl']} | 2^{r['bits']} | {r['mode']} | {r['proof']:,} | {r['opening']:,} | {r['prove']:.2f} (x{r['preps']}) | {f('commit')} | {f('co')} | {f('batch')} | {f('open')} | {r['prove']-ph:.2f} | {r['verify']:.1f} | {r['rss']/1048576:.2f} |")
