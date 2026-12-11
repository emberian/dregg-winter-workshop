"""Aggregate the [ops] phase marks of sem_vm_verifier_ops (stderr) by component."""
import re, sys, collections
def parse(path):
    runs = collections.OrderedDict(); cur=None
    for line in open(path):
        m = re.match(r"=== (.*) ===", line)
        if m: cur=m.group(1); runs[cur]=[]; continue
        m = re.match(r"\[ops\] (.+?)\s+extmul\s+(\d+) extscal\s+(\d+) extsq\s+(\d+) basemul\s+(\d+) clmul\s+(\d+) p12\s+(\d+) p24\s+(\d+)", line)
        if m and cur: runs[cur].append((m.group(1).strip(),)+tuple(int(x) for x in m.groups()[1:]))
    return runs
def cat(label):
    if label.startswith("co: keccak"): return "keccak_gkr"
    if label.startswith("co: ") and "link" in label: return "links"
    if label in ("co: entry","co: regions"): return "regions+entry"
    if label=="co: wiring": return "wiring"
    if label=="slab: claim batch": return "claim_batch"
    if "leaves+fold" in label: return "pcs_query_leaves_folds"
    if "merkle nodes" in label: return "pcs_merkle_nodes"
    if label.startswith("pcs: lane") or label.startswith("pcs: ring"): return "pcs_ringswitch"
    if label.startswith("pcs: final codeword"): return "pcs_final_fft"
    if label.startswith("pcs: fold") or label.startswith("pcs: final absorb"): return "pcs_fold_sc+final"
    if label.startswith("pcs:") : return "pcs_other(bind,pow,sample)"
    if label.startswith("sem:") or label.startswith("slab:") or label.startswith("("): return "bind/setup"
    return "other:"+label
for path in sys.argv[1:]:
    for run, rows in parse(path).items():
        agg = collections.OrderedDict()
        for r in rows:
            c = cat(r[0]); a = agg.setdefault(c,[0]*7)
            for i in range(7): a[i]+=r[i+1]
        tot=[sum(a[i] for a in agg.values()) for i in range(7)]
        print(f"\n## {run}  total extmul {tot[0]} extscal {tot[1]} extsq {tot[2]} basemul {tot[3]} p12 {tot[5]}")
        for c,a in agg.items():
            print(f"  {c:<30} extmul {a[0]:>7} ({100*a[0]/max(tot[0],1):4.1f}%)  extscal {a[1]:>6}  extsq {a[2]:>5}  basemul {a[3]:>6}  p12 {a[5]:>5} ({100*a[5]/max(tot[5],1):4.1f}%)")
