"""Check aggregates of a fixed-release public reranker experiment.

Read one complete JSONL result. This validates accounting, not the proofs.
"""
import json
import math
import sys
from pathlib import Path
from reuse_trial import PROMPTS, DEPTH, SEED


def summarize(lines):
    config,*records=[json.loads(line) for line in lines]
    if (config["seed"],config["depth"],config["base_bytes"],config["table_bytes"]) != (
            SEED,DEPTH,128*160,160*(1 << DEPTH)+128):
        raise ValueError("wrong registration")
    data=sorted(records,key=lambda r:r["i"])
    if [r["i"] for r in data] != list(range(len(PROMPTS))):
        raise ValueError("missing or duplicated prompt")
    generated=[]
    for r,prompt in zip(data,PROMPTS,strict=True):
        if tuple(r["prompt"]) != prompt:
            raise ValueError("prompt mismatch")
        if r["status"] == "solver refusal":
            continue
        if r["status"] != "generated" or not 0 <= r["eligible"] <= r["cases"]:
            raise ValueError("invalid public predicate")
        for name,count in [("one",1),("two",min(2,r["cases"])),("all",r["cases"]),("dictionary",1)]:
            result=r[name]
            if type(result["verified"]) is not bool or result["bytes"] != (
                    64*count if result["verified"] else 0):
                raise ValueError("unexpected proof size")
            if result["verified"] and (not result["bytes"] or not r["cases"]):
                raise ValueError("missing receipt")
            if not all(math.isfinite(result[t]) and result[t] > 0 for t in ["issue_ms","verify_ms"]):
                raise ValueError("invalid timing")
        one,two,full,table=(int(r[n]["verified"]) for n in ("one","two","all","dictionary"))
        if not one<=two<=full or table>full:
            raise ValueError("non-nested acceptance")
        # Stable length sort puts all depth-eligible branches first.
        for k,passed in [(1,one),(2,two)]:
            if r["eligible"]>=k and passed>table or r["eligible"]<=k and passed<table:
                raise ValueError("dictionary inconsistent with shortest-prefix proof")
        if r["eligible"]==0 and table or r["eligible"]==r["cases"] and table!=full:
            raise ValueError("wrong table coverage")
        generated.append(r)
    print("generated",len(generated),"unique answers",len({r["answer"] for r in generated}))
    for name in ("one","two","all","dictionary"):
        passed=[r for r in generated if r[name]["verified"]]
        print(name,"accepted",[r["i"] for r in passed],"bytes",sum(r[name]["bytes"] for r in passed))
    # OR over the *same* cases as the dictionary, including when the
    # benchmark's unrestricted baseline also covers deeper prefixes.
    saved=sum((r["eligible"]-1)*64 for r in generated if r["dictionary"]["verified"])
    print("sum of savings vs depth-matched direct OR",saved,
          "break-even repetitions of workload",math.ceil(config["table_bytes"]/saved) if saved else None)


if __name__=="__main__":
    summarize(Path(sys.argv[1]).read_text().splitlines())
