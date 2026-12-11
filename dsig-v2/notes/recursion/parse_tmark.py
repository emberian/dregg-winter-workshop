"""Verifier wall time by phase (LANEV_TMARK=1): min over the honest verifications of each label."""
import os, re, sys
D = sys.argv[1]
for f in sorted(os.listdir(D)):
    if not f.endswith(".err"):
        continue
    txt = open(os.path.join(D, f)).read()
    out = open(os.path.join(D, f[:-4] + ".out")).read()
    vm = re.search(r"verify min ([\d.]+) ms", out)
    # Honest verifications are the "-- rep k verify" blocks; the tampered one follows the last.
    blocks = re.split(r"^-- rep \d+ verify$", txt, flags=re.M)[1:]
    best = {}
    order = []
    for b in blocks:
        seen = set()
        for m in re.finditer(r"\[time\] (.*?)\s+([\d.]+) ms", b):
            lab, ms = m.group(1).strip(), float(m.group(2))
            if lab in seen or lab == "(harness end)":
                break  # the tampered verification starts again at the first label
            seen.add(lab)
            if lab not in best:
                order.append(lab)
            best[lab] = min(best.get(lab, 1e18), ms)
    tot = sum(best.values())
    print(f"## {f[3:-4]}: verify min {vm.group(1) if vm else '?'} ms; sum of phase mins {tot:.1f} ms")
    for lab in order:
        print(f"   {lab:<48} {best[lab]:>9.3f} ms")
