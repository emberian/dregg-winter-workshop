"""Recursive existential chunk certificate from an actual Run10 account.

produce retains scratch in its own directory. receive needs only
claim.json and final.ssp. Expected CV comes from the independent native
BLAKE3 library before proving. mixed joins this recursive certificate with
the other native subtree ports under explicit Classical128 admission.
"""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import time
from certified import HERE, certified, check, load
from fragment_demo import E, B

R=HERE/"target/release/chunk-recursion"
IV=struct.pack("<8I",0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19).hex()

def produce(d):
    d.mkdir()
    source=load(E/"code-opening.json.gz")
    edge=source["credit"]
    row=next(r for r in edge["changes"] if r["new"] and len(source["blobs"][r["new"]["data_ref"]])==2*131097)
    image=row["new"]
    data=(struct.pack("<Q",image["lamports"])+bytes.fromhex(source["blobs"][image["data_ref"]])
          +bytes([image["executable"]])+bytes.fromhex(image["owner"])+bytes.fromhex(row["key"]))
    offset=1024
    block=data[offset:offset+1024]
    scratch=d/"producer"
    scratch.mkdir()
    (scratch/"input.bin").write_bytes(block)
    expected=subprocess.check_output([R,"pin",scratch/"input.bin",str(offset)],text=True).strip()
    claim={"offset":offset,"length":1024,"cv":expected}
    (d/"claim.json").write_text(json.dumps(claim))
    cv=IV
    for i in range(16):
        witness=scratch/f"{i}.block"
        witness.write_bytes(block[64*i:64*(i+1)])
        previous=scratch/f"{i-1}.ssp" if i else "-"
        out=scratch/f"{i}.ssp"
        result=json.loads(subprocess.check_output([R,"step",witness,str(offset),str(i),cv,previous,out],text=True))
        (scratch/f"{i}.json").write_text(json.dumps(result))
        cv=result["cv"]
        print(i,result,flush=True)
    check(cv==expected,"native differential")
    shutil.copyfile(scratch/"15.ssp",d/"final.ssp")

def receive(d):
    c=load(d/"claim.json")
    subprocess.run([R,"verify",d/"final.ssp",str(c["offset"]),"16",c["cv"]],check=True)
    for offset,count,cv in [(c["offset"]+1024,16,c["cv"]),(c["offset"],15,c["cv"]),
                            (c["offset"],16,"00"*32)]:
        result=subprocess.run([R,"verify",d/"final.ssp",str(offset),str(count),cv],capture_output=True)
        check(result.returncode!=0,"wrong recursive public statement")
    print("cold complete chunk and three statement refusals passed")

def ancestry(d):
    scratch=d/"producer"
    raw=bytearray((scratch/"0.ssp").read_bytes())
    raw[-1]^=1
    with tempfile.TemporaryDirectory() as temporary:
        temp=Path(temporary)
        parent=temp/"false-parent.ssp"
        parent.write_bytes(raw)
        before=load(scratch/"0.json")["cv"]
        after=load(scratch/"1.json")["cv"]
        child=temp/"false-child.ssp"
        # Issuance must complete. Native rejection before proving would not
        # test whether the recursive relation authenticates ancestry.
        subprocess.run([R,"step",scratch/"1.block","1024","1",before,parent,child],check=True)
        result=subprocess.run([R,"verify-prefix",child,"1024","2",after],capture_output=True)
        check(result.returncode!=0,"accepted false ancestry")
    print("complete false-parent child refused")

def mixed(d,bank,cert):
    claim=load(d/"claim.json")
    ports=load(bank/"certificate/ports.json")
    check(claim in ports,"chunk is not an existing required bank port")
    rest=[p for p in ports if p!=claim]
    with tempfile.TemporaryDirectory() as temporary:
        tmp=Path(temporary)
        source=load(E/"code-opening.json.gz")
        edge=source["credit"]
        for row in edge["changes"]:
            for a in [row["old"],row["new"]]:
                if a:a["data"]=source["blobs"][a.pop("data_ref")]
        (tmp/"edge").write_text(json.dumps(edge))
        (tmp/"rest").write_text(json.dumps(rest))
        subtree=d/"other-ports"
        subprocess.run([B,"subtrees",tmp/"edge",bank/"ordinary/registration.json",subtree,tmp/"rest"],check=True)
    recursive=d/"recursive-port"
    recursive.mkdir()
    (recursive/"ports.json").write_text(json.dumps({"format":"recursive-chunk/v1","ports":[claim]}))
    shutil.copyfile(d/"final.ssp",recursive/"proof.bin")
    bundle=d/"mixed"
    subprocess.run([B,"bundle-subtrees",bundle,subtree,recursive],check=True)
    # A stronger Qrom policy cannot accidentally inherit the classical proof.
    result=subprocess.run([B,"admit-bundle",bundle,d/"rejected"],capture_output=True)
    check(result.returncode!=0 and not (d/"rejected").exists(),"silent security downgrade")
    trusted=d/"classical-state.json"
    subprocess.run([B,"admit-classical-bundle",bundle,trusted],check=True)
    check(load(trusted)["security"]=="Classical128","missing assurance label")
    root=bank/"ordinary"
    anchor,orders,reg=[load(root/p) for p in ("trusted/anchor.json","trusted/orders.json","registration.json")]
    for label,names in [("credit",["credit"]),("expire",["expire","second"])]:
        packet=bank/label
        expected=certified(anchor,[orders[n] for n in names],load(packet/"manifest.json"),
            packet/"proof.bin","reuse",cert,True,reg,bank/"certificate")
        for mode,authority in [("classical-reuse",bundle),("classical-cached",trusted)]:
            got=certified(anchor,[orders[n] for n in names],load(packet/"manifest.json"),
                packet/"proof.bin",mode,cert,True,reg,authority)
            check(got["records"]==expected["records"] and got["root"]==expected["root"],"recursive import changed bank")
        try:
            certified(anchor,[orders[n] for n in names],load(packet/"manifest.json"),
                packet/"proof.bin","cached",cert,True,reg,trusted)
        except subprocess.CalledProcessError:pass
        else:raise ValueError("cached security downgrade")
    print("mixed recursive and native ports consumed by both independent banks")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=["produce","receive","mixed","ancestry"])
    p.add_argument("directory",type=Path)
    p.add_argument("--banks",type=Path)
    p.add_argument("--cert",type=Path,default=E/"target/debug/frozen-cert")
    a=p.parse_args()
    if a.action=="produce":produce(a.directory)
    elif a.action=="receive":receive(a.directory)
    elif a.action=="ancestry":ancestry(a.directory)
    else:mixed(a.directory,a.banks,a.cert)
