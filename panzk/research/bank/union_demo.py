"""Compose separately issued subtree batches, with cold and incremental readers."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
from certified import certified, check, load
from fragment_demo import B, E, READS, dump


def run(d,cert):
    root=d/"ordinary"
    anchor=load(root/"trusted/anchor.json")
    orders=load(root/"trusted/orders.json")
    reg=load(root/"registration.json")
    out=d/"union"
    out.mkdir()
    ports=load(d/"certificate/ports.json")
    left,right=ports[::2],ports[1::2]
    check(left and right,"need two nonempty batches")
    capture=load(E/"code-opening.json.gz")
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        edge=capture["credit"]
        for row in edge["changes"]:
            for a in [row["old"],row["new"]]:
                if a:
                    a["data"]=capture["blobs"][a.pop("data_ref")]
        source=dump(tmp/"edge",edge)
        for label,subset in [("a",left),("b",right)]:
            selection=dump(tmp/label,subset)
            subprocess.run([B,"subtrees",source,root/"registration.json",out/label,selection],check=True)
    subprocess.run([B,"bundle-subtrees",out/"both",out/"a",out/"b"],check=True)
    subprocess.run([B,"admit-bundle",out/"a",out/"first"],check=True)
    subprocess.run([B,"extend-subtrees",out/"first",out/"b",out/"extended"],check=True)
    subprocess.run([B,"admit-bundle",out/"both",out/"cold"],check=True)
    check((out/"extended").read_bytes()==(out/"cold").read_bytes(),"order-dependent union")
    subprocess.run([B,"admit-bundle",out/"b",out/"reverse-first"],check=True)
    subprocess.run([B,"extend-subtrees",out/"reverse-first",out/"a",out/"reverse"],check=True)
    check((out/"reverse").read_bytes()==(out/"cold").read_bytes(),"noncommutative union")

    def read(label,mode,authority):
        return certified(anchor,[orders[n] for n in READS[label]],load(d/label/"manifest.json"),
                         d/label/"proof.bin",mode,cert,True,reg,authority)
    for label in READS:
        refs=[read(label,"reuse",out/"both"),read(label,"cached",out/"extended"),
              read(label,"reuse",d/"certificate")]
        check(all((x["records"],x["root"])==(refs[0]["records"],refs[0]["root"]) for x in refs),"changed bank")
        try:
            read(label,"cached",out/"first")
        except subprocess.CalledProcessError:
            pass
        else:
            raise ValueError("accepted incomplete union")
    bad=out/"bad"
    bad.mkdir()
    (bad/"ports.json").write_bytes((out/"b/ports.json").read_bytes())
    wire=bytearray((out/"b/proof.bin").read_bytes())
    wire[-1]^=1
    (bad/"proof.bin").write_bytes(wire)
    previous=(out/"first").read_bytes()
    result=subprocess.run([B,"extend-subtrees",out/"first",bad,out/"rejected"],capture_output=True)
    check(result.returncode!=0 and not (out/"rejected").exists()
          and (out/"first").read_bytes()==previous,"partial mixed admission")
    subprocess.run([B,"extend-subtrees",out/"first",out/"b",out/"extended"],check=True)
    print("two independent batches, both banks, order independence, incomplete and corrupted batch refusals passed")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--cert",type=Path,default=E/"target/debug/frozen-cert")
    a=p.parse_args()
    run(a.directory,a.cert)
