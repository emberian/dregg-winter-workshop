"""Section 1.8 tables: Ligero against CosetBaseFold per workload and profile (bench 2)."""
import os, re, sys
D = sys.argv[1]
def rd(f):
    p = os.path.join(D, f)
    return open(p).read() if os.path.exists(p) else ""
ops = {}
for mode in ("ligero", "basefold"):
    for prof in ("e80", "s128"):
        for book in ("tree", "merkle"):
            txt = rd(f"ops-{mode}-{prof}-{book}.out")
            for blk in re.split(r"^=== ", txt, flags=re.M)[1:]:
                wl = blk.split(" |")[0]
                m = re.search(r"ExtMul=(\d+) ExtScalarMul=(\d+) ExtSquare=(\d+) BaseMul=(\d+) Clmul=(\d+) Permutation12=(\d+)", blk)
                if m:
                    ops[(mode, prof, wl)] = tuple(map(int, m.groups()))
def timing(th, mode, prof, wl):
    tag = f"t{th}-{mode}-{prof}-{wl.replace(' ', '')}"
    out, err = rd(tag + ".out"), rd(tag + ".err")
    pm = re.search(r"prove min ([\d.]+) s(?: \(over (\d+)\))?, verify min ([\d.]+) ms", out)
    pr = re.search(r"^proof (\d+) B, opening (\d+) B", out, re.M)
    rss = re.search(r"maxrss_kb (\d+)", err)
    bits = re.search(r"data half 2\^(\d+)", out)
    return dict(prove=float(pm.group(1)) if pm else None, verify=float(pm.group(3)) if pm else None,
                proof=int(pr.group(1)) if pr else None, opening=int(pr.group(2)) if pr else None,
                rss=int(rss.group(1)) / 1048576 if rss else None, bits=bits.group(1) if bits else "?")
for prof in ("e80", "s128"):
    print(f"\n{prof}:\n")
    print("| workload (hiding table) | backend | proof (opening share) | prove 8t / 1t (s) | verify 8t / 1t (ms) | verifier GF(2^320) mults (+ by GF(2^64)) | GF(2^64) mults | permutations | peak RSS 8t / 1t (GB) |")
    print("|---|---|---|---|---|---|---|---|---|")
    for wl in ("tree 10", "tree 13", "merkle 512", "merkle 4096"):
        for mode in ("ligero", "basefold"):
            a, b = timing(8, mode, prof, wl), timing(1, mode, prof, wl)
            o = ops.get((mode, prof, wl))
            f = lambda x, fmt: (fmt % x) if x is not None else "?"
            name = "Ligero" if mode == "ligero" else "BaseFold"
            proof = f"{a['proof']/1e6:.2f} MB ({100*a['opening']/a['proof']:.0f}%)" if a["proof"] else "?"
            print(f"| `{wl}` (2^{a['bits']}) | {name} | {proof} | {f(a['prove'],'%.2f')} / {f(b['prove'],'%.1f')} | {f(a['verify'],'%.0f')} / {f(b['verify'],'%.0f')} | "
                  f"{o[0] if o else '?':,} (+{o[1] if o else '?':,}) | {o[3] if o else '?':,} | {o[5] if o else '?':,} | {f(a['rss'],'%.2f')} / {f(b['rss'],'%.2f')} |")
