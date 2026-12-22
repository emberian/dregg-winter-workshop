import gzip, json, re, sys
pats = [re.compile(p, re.I) for p in sys.argv[1:]]
for line in gzip.open("~/archive/IACR-eprint-mirror/.git/eprint/metadata.gz", "rt"):
    d = json.loads(line)
    if d["id"] < "2023": continue
    text = (d["title"] or "") + " " + (d.get("abstract") or "")
    if all(p.search(text) for p in pats):
        print(d["id"], d.get("status"), "|", d["title"])
