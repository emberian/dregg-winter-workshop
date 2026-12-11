"""Group the hiding verifier's op marks (bench 2, ops phase) into coprocessors / batch / opening."""
import os, re, sys
D = sys.argv[1]
pat = re.compile(r"\[ops\] (.*?)\s+extmul\s+(\d+) extscal\s+(\d+) extsq\s+(\d+) basemul\s+(\d+) clmul\s+(\d+) p12\s+(\d+)")
for f in sorted(os.listdir(D)):
    m = re.match(r"ops-(ligero|basefold)-(e80|s128)-(tree|merkle)\.err$", f)
    if not m:
        continue
    blocks = re.split(r"^=== (.*?) ===$", open(os.path.join(D, f)).read(), flags=re.M)
    for i in range(1, len(blocks), 2):
        title, body = blocks[i], blocks[i + 1]
        groups = {}
        detail = []
        for line in body.splitlines():
            g = pat.search(line)
            if not g:
                continue
            label = g.group(1).strip()
            vals = list(map(int, g.groups()[1:]))
            key = "co" if label.startswith(("zk co", "zk: validate")) else "batch" if label.startswith("zk: batch") else "open"
            acc = groups.setdefault(key, [0] * 6)
            for j in range(6):
                acc[j] += vals[j]
            if key == "open":
                detail.append((label, vals[0], vals[1], vals[3], vals[5]))
            if label == "zk: opening tail":
                break
        print(f"## {title}")
        for k in ("co", "batch", "open"):
            v = groups.get(k, [0] * 6)
            print(f"  {k:<6} extmul {v[0]:>9,} extscal {v[1]:>7,} basemul {v[3]:>9,} p12 {v[5]:>6,}")
        for d in detail:
            print(f"      {d[0]:<48} extmul {d[1]:>9,} extscal {d[2]:>7,} basemul {d[3]:>9,} p12 {d[4]:>6,}")
