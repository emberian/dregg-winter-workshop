"""Offline run10 experiment. Build and consume are separate process roles.

Only build opens the original capture. Keep trusted/ local to the receiver.
The sender can supply packets/ and the registration but never select its pin.
"""
import argparse
from copy import deepcopy
import hashlib
import gzip
import json
from pathlib import Path
import subprocess
import tempfile
import time

from certified import HERE, certified, check, load

E = HERE.parents[2]/"consensus/agave"
B = HERE/"target/release/bank-xof"
DEPLOYMENT = HERE.parents[2]/"consensus/research/deployment/pins.json"
READS = {"credit": ["credit"], "expire": ["expire", "second"]}


def dump(path, data):
    path.write_text(json.dumps(data, separators=(",", ":")))
    return path


def build(d, public):
    pins = load(DEPLOYMENT)
    capture = load(E/"code-opening.json.gz")
    blobs = capture["blobs"]
    # The fixture supplies the approved bytes, never their expected digest.
    elf = next(bytes.fromhex(v)[45:] for v in blobs.values()
               if hashlib.sha256(bytes.fromhex(v)[45:]).hexdigest()==pins["anchor"]["elf"])
    trusted = d/"trusted"
    trusted.mkdir(parents=True)
    (d/"packets").mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        binary = tmp/"test.so"
        binary.write_bytes(elf)
        anchor = dump(tmp/"anchor", pins["anchor"])
        begin = time.monotonic()
        enrolled = subprocess.check_output([B, "enroll", anchor, binary, d/"registration.json"])
        print("enrollment ms", round(1000*(time.monotonic()-begin),2))
        (trusted/"anchor.json").write_bytes(enrolled)
        dump(trusted/"orders.json", pins["policy"])
        for label in READS:
            edge = capture[label]
            for row in edge["changes"]:
                for image in [row["old"],row["new"]]:
                    if image is None:
                        continue
                    ref = image.pop("data_ref")
                    data = blobs[ref]
                    check(hashlib.sha256(bytes.fromhex(data)).hexdigest()==ref, "source blob")
                    image["data"] = data
            target = d/"packets"/label
            if public:
                target.mkdir()
                raw = tmp/"public.json"
                subprocess.run([B,"public-export",dump(tmp/label,edge),d/"registration.json",raw],check=True)
                (target/"public.json.gz").write_bytes(gzip.compress(raw.read_bytes(), mtime=0))
            else:
                subprocess.run([B,"export",dump(tmp/label,edge),d/"registration.json",target],check=True)
            print(label, sum(f.stat().st_size for f in target.iterdir()), "bytes")
            check("record" not in load(target/("public.json.gz" if public else "manifest.json")), "producer supplied a record")


def consume(d, cert, controls, public):
    trusted = d/"trusted"
    anchor = load(trusted/"anchor.json")
    orders = load(trusted/"orders.json")
    registration = load(d/"registration.json")

    def read(label, *, pins=None, wire=None, edge=None, reg=None):
        packet = d/"packets"/label
        if pins is None:
            pins = [orders[k] for k in READS[label]]
        if edge is None:
            edge = load(packet/("public.json.gz" if public else "manifest.json"))
        return certified(anchor,pins,edge,None if public else (wire or packet/"proof.bin"),
                         "frontier" if public else "fragment",cert,
                         credit=True, registration=registration if reg is None else reg)

    results = {}
    for label, names in READS.items():
        begin = time.monotonic()
        result = read(label)
        print(label, "cold ms", round(1000*(time.monotonic()-begin),2), result["root"])
        for name, value in zip(names,result["records"],strict=True):
            single = result if len(names)==1 else read(label,pins=[orders[name]])
            check(single["records"]==[value], "batch projection")
            results[name] = {"root":single["root"],"checkpoint":value,"terms":orders[name]["terms"]}
    if not controls:
        return results

    def reject(**kwargs):
        try:
            read("credit", **kwargs)
        except (subprocess.CalledProcessError, ValueError):
            return
        raise ValueError("accepted substitution")

    if public:
        damaged = load(d/"packets/credit/public.json.gz")
        row = next(row for row in damaged["changes"] if len((row["new"] or {}).get("data",""))>256)
        row["new"]["data"] = "ff"*32
        reject(edge=damaged)
        reject(reg=dict(registration, prefix="00"*1016))
        return results
    base = load(d/"packets/credit/manifest.json")
    check(all("data" not in (a or {}) or len(a["data"])<=256 for row in base["changes"]
              for a in [row["old"],row["new"]]), "unnecessary data")
    altered = deepcopy(registration)
    altered["siblings"][0]="00"*32
    reject(reg=altered)
    reject(reg=dict(registration,prefix="00"*1016))
    reject(pins=[dict(orders["credit"], outcome="expiry")])
    reject(wire=d/"packets/expire/proof.bin")
    for fault in ["pivot", "identity", "same", "omit", "pointer", "balance"]:
        edge = deepcopy(base)
        rows = edge["changes"]
        row=next(r for r in rows if r.get("same_middle"))
        if fault=="pivot":
            row["new"]["body"][1]+=1
        elif fault=="identity":
            row["new"]=deepcopy(row["old"])
        elif fault=="same":
            del row["same_middle"]
        elif fault=="omit":
            rows.remove(row)
        elif fault=="pointer":
            next(r for r in rows if r["key"]==anchor["program"])["new"]["data"]="00"*36
        elif fault=="balance":
            next(r for r in rows if (r["new"] or {}).get("deployment"))["new"]["lamports"]+=1
        reject(edge=edge)
    return results


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["build","consume","compare"])
    p.add_argument("directory",type=Path)
    p.add_argument("--cert",type=Path,default=E/"target/debug/frozen-cert")
    p.add_argument("--controls",action="store_true")
    p.add_argument("--public", action="store_true", help="include all other account data for native replay")
    args=p.parse_args()
    if args.action=="build":
        build(args.directory,args.public)
    elif args.action=="consume":
        print(json.dumps(consume(args.directory,args.cert,args.controls,args.public)))
    else:
        got=consume(args.directory,args.cert,args.controls,args.public)
        expected=load(E/"code-opening.json.gz")["results"]
        for name, result in got.items():
            row=expected["fill" if name=="credit" else name]
            check(all(row[k]==v for k,v in result.items()),"settlement mismatch")
        print("all three funded checkpoints, singleton roots and terms match")
