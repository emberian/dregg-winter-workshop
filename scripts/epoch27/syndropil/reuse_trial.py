"""Hold the reranker release and prefix dictionary fixed across four public prompts.

Use Python 3.11+, libsodium and the Linux trajectory_replay engine. Each
worker runs two distinct prompts in sequence. Pin the public engine and
model independently. Test signs are reproducible and not confidential.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest,sha256
from pathlib import Path
from secrets import token_bytes
from tempfile import TemporaryDirectory
from time import perf_counter

import decision_dictionary as dd
import prefix_receipt as p
from adapter_check import ids, signs

# First four distinct non-coffee prompts in epoch27-vulkan-varied.json.
PROMPTS = (
    (7734,264,11316,883,264,2526,14882,13),
    (760,2250,7736,353,1000,4992,513),
    (32,1623,15417,264,2236,321,15175),
    (814,20139,3069,279,12515,369,6105,13),
)
SEED, DEPTH = 2,14


def main(engine, model):
    with model.open("rb") as f:
        assert file_digest(f,"sha256").digest() == p.MODEL
    bits=signs(SEED)
    start=perf_counter()
    pin, reg, blinds = p.enroll(bits)
    points=p.register(pin,reg)
    assert points
    t0=perf_counter()
    packet,rs=dd.enroll(points,bits,blinds,DEPTH)
    tree=[0]*len(rs)+rs
    for j in reversed(range(1,len(rs))):
        tree[j]=(tree[2*j]+tree[2*j+1])%dd.g.Q
    t1=perf_counter()
    state=dd.register(points,DEPTH,packet)
    assert state
    t2=perf_counter()
    print(json.dumps(dict(seed=SEED,depth=DEPTH,pin=pin.hex(),table=state[0].hex(),
        base_bytes=len(reg),table_bytes=len(packet),base_seconds=t0-start,
        table_issue=t1-t0,table_register=t2-t1)),flush=True)

    def trial(i):
        prompt=PROMPTS[i]
        arg=','.join(map(str,prompt))
        cmd=["taskset","-c","0-5" if i%2==0 else "6-11",str(engine.resolve()),str(model.resolve()),"64"]
        job=token_bytes(32)
        record=dict(i=i,prompt=prompt)
        with TemporaryDirectory(dir=Path.cwd()) as tmp:
            def call(mode,request):
                out=Path(tmp)/mode
                t=perf_counter()
                result=subprocess.run(cmd+[mode,str(out),arg],input=request,stderr=subprocess.PIPE,stdout=subprocess.PIPE)
                elapsed=perf_counter()-t
                if result.returncode:
                    if mode=="--produce" and b"insufficient margin" in result.stderr:
                        return None,elapsed
                    raise RuntimeError(result.stderr.decode()[-500:])
                return out.read_bytes(),elapsed
            raw,record['generation_s']=call("--produce",bits)
            if raw is None:
                return dict(record,status="solver refusal")
            chosen=ids(raw)
            record.update(answer=sha256(chosen).hexdigest(),features=sha256(raw).hexdigest())
            pub=p.features(raw,prompt)
            replayed,record['replay_s']=call("--features",chosen)
            buyer=p.features(replayed,prompt)
            assert ids(replayed)==chosen
            # The provider uses its local rows. The verifier uses only
            # independent replay with the public prompt and supplied IDs.
            wrong=p.features(replayed,PROMPTS[(i+1)%len(PROMPTS)])
            def check(name,issue,verify):
                start=perf_counter()
                proof=issue()
                t=perf_counter()
                passed=verify(buyer,job,proof)
                end=perf_counter()
                assert passed == (proof is not None)
                if passed:
                    assert not verify(wrong,job,proof)
                    assert not verify(buyer,token_bytes(32),proof)
                    assert not verify(buyer,job,proof[:-1])
                record[name]=dict(bytes=len(proof or b''),issue_ms=(t-start)*1000,
                                  verify_ms=(end-t)*1000,verified=passed)
            for cap,name in [(1,"one"),(2,"two"),(0,"all")]:
                check(name,lambda:p.prove(points,job,pub,bits,blinds,depth=2,cap=cap),
                      lambda f,j,b:p.verify(points,j,f,b,depth=2,cap=cap))
            check("dictionary",lambda:dd.issue(points,state,DEPTH,job,pub,tree),
                  lambda f,j,b:dd.verify(points,state,DEPTH,j,f,b))
            assert raw==replayed
            claim=p.statement(points,job,buyer,depth=2)
            cases=claim[1] if claim else []
            record.update(status="generated",cases=len(cases),
                          eligible=sum(len(w)<=DEPTH for w in cases))
            # A matched prefix always belongs to the uncapped predicate.
            assert not record["dictionary"]["verified"] or record["all"]["verified"]
            return record

    def lane(first):
        for i in (first,first+2):
            print(json.dumps(trial(i)),flush=True)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lane,[0,1]))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    main(*map(Path,sys.argv[1:]))
