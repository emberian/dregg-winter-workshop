"""Independent cold and continuing bank readers with one reusable proof batch."""
import argparse
from pathlib import Path
import subprocess
import time
from certified import certified, load, check
from fragment_demo import B, E, build, READS

def produce(d):
    # Enrollment and underlying fixtures are already independently pinned.
    build(d/"ordinary",False)
    from fragment_demo import dump
    import tempfile, json
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        capture=load(E/"code-opening.json.gz")
        blobs=capture["blobs"]
        sources={}
        for name in READS:
            edge=capture[name]
            for row in edge["changes"]:
                for a in [row["old"],row["new"]]:
                    if a:
                        a["data"]=blobs[a.pop("data_ref")]
            sources[name]=dump(tmp/name,edge)
        reg=d/"ordinary/registration.json"
        subprocess.run([B,"subtrees",sources["credit"],reg,d/"certificate"],check=True)
        for name in READS:
            subprocess.run([B,"reuse-export",sources[name],reg,d/name,"unused",d/"certificate"],check=True)

def receive(d,cert,compare):
    import json
    root=d/"ordinary"
    anchor=load(root/"trusted/anchor.json")
    orders=load(root/"trusted/orders.json")
    reg=load(root/"registration.json")
    state=root/"trusted/checked-subtrees.json"
    check(state.is_file(),"run local admission first")
    def reject_import(edge):
        packet=d/"credit"
        try:
            certified(anchor,[orders["credit"]],edge,packet/"proof.bin","cached",cert,True,reg,state)
        except (subprocess.CalledProcessError,ValueError):
            return
        raise ValueError("accepted forged import")
    import copy
    base=load(d/"credit/manifest.json")
    for fault in ("missing","offset","value"):
        edge=copy.deepcopy(base)
        image=next(a for r in edge["changes"] for a in (r["old"],r["new"]) if a and a.get("imports"))
        if fault=="missing":image["imports"].pop()
        elif fault=="offset":image["imports"][0]["offset"]+=1024
        else:image["imports"][0]["cv"]="00"*32
        reject_import(edge)
    results=[]
    for mode,authority in [("reuse",d/"certificate"),("cached",state)]:
        for name in READS:
            start=time.monotonic()
            result=certified(anchor,[orders[k] for k in READS[name]],load(d/name/"manifest.json"),
                d/name/"proof.bin",mode,cert,True,reg,authority)
            print(mode,name,round(1000*(time.monotonic()-start),2),"ms",result["root"])
            if compare:
                ordinary=certified(anchor,[orders[k] for k in READS[name]],load(root/"packets"/name/"manifest.json"),
                    root/"packets"/name/"proof.bin","fragment",cert,True,reg)
                check(result["records"]==ordinary["records"] and result["root"]==ordinary["root"],"changed result")
            results.append((result["records"],result["root"]))
    check(results[:len(READS)]==results[len(READS):],"cache changed result")
    # Forged certificates never create local authority.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        proof=bytearray((d/"certificate/proof.bin").read_bytes())
        proof[-1]^=1
        (tmp/"bad").write_bytes(proof)
        bad=subprocess.run([B,"admit-subtrees",d/"certificate/ports.json",tmp/"bad",tmp/"state"],capture_output=True)
        check(bad.returncode!=0 and not (tmp/"state").exists(),"forged local receipt")
        # List order is part of the authenticated relation.
        ports=load(d/"certificate/ports.json")
        for mutated in [list(reversed(ports)), ports[:-1], ports+[ports[0]]]:
            (tmp/"ports").write_text(json.dumps(mutated))
            bad=subprocess.run([B,"admit-subtrees",tmp/"ports",d/"certificate/proof.bin",tmp/"state"],capture_output=True)
            check(bad.returncode!=0 and not (tmp/"state").exists(),"altered port set")
        # Change a port while keeping its valid proof. Rechecking must fail.
        ports=load(d/"certificate/ports.json")
        ports[0]["offset"]+=ports[0]["length"]
        (tmp/"ports").write_text(json.dumps(ports))
        bad=subprocess.run([B,"admit-subtrees",tmp/"ports",d/"certificate/proof.bin",tmp/"state"],capture_output=True)
        check(bad.returncode!=0 and not (tmp/"state").exists(),"wrong port")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=["produce","admit","receive"])
    p.add_argument("directory",type=Path)
    p.add_argument("--cert",type=Path,default=E/"target/debug/frozen-cert")
    p.add_argument("--compare",action="store_true")
    a=p.parse_args()
    if a.action=="produce":produce(a.directory)
    elif a.action=="admit":
        d=a.directory
        subprocess.run([B,"admit-subtrees",d/"certificate/ports.json",d/"certificate/proof.bin",
                        d/"ordinary/trusted/checked-subtrees.json"],check=True)
    else:receive(a.directory,a.cert,a.compare)
