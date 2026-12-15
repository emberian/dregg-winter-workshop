"""Reconstruct the featured swap from finalized Devnet records. Cache outside the site."""
import base64
import hashlib
import json
import sys
import time
import urllib.request
from pathlib import Path

public = Path(__file__).resolve().parents[1] / "public"
example = json.loads((public / "coreceipt-devnet.json").read_text())
cache = Path(sys.argv[1])
cache.mkdir(exist_ok=True, parents=True)
verifier = "2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14"
stage = "FogdmSGfPamTyatZ7xG4sFLiixWLPQr2BKz83J912zRn"
vk = "8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X"
alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def decode(s):
    n = 0
    for c in s:
        n = n * 58 + alphabet.index(c)
    return bytes(len(s) - len(s.lstrip("1"))) + n.to_bytes((n.bit_length()+7)//8, "big")


def fetch(signature):
    f = cache / (signature + ".json")
    if not f.exists():
        msg = {"jsonrpc":"2.0","id":1,"method":"getTransaction","params":[signature,
            {"encoding":"json","maxSupportedTransactionVersion":0,"commitment":"finalized"}]}
        req = urllib.request.Request("https://api.devnet.solana.com", json.dumps(msg).encode(),
                                     {"Content-Type":"application/json"})
        with urllib.request.urlopen(req, timeout=30) as stream:
            t = json.load(stream)["result"]
        if not t:
            raise ValueError(signature)
        f.write_text(json.dumps(t))
        time.sleep(2)
    return json.loads(f.read_text())


if not __debug__:
    raise RuntimeError("Run without -O to check all assertions")
proof = bytearray()
rows = []
receipt = next(base64.b64decode(line.split()[-1]) for line in example["transaction"]["meta"]["logMessages"]
               if line.startswith("Program return: " + verifier + " "))
phase = "start"
for e in example["history"]:
    t = fetch(e["signature"])
    m = t["transaction"]["message"]
    meta = t["meta"]
    assert t["transaction"]["signatures"][0] == e["signature"] and meta["err"] is None
    assert t["slot"] == e["slot"] and t["blockTime"] == e["blockTime"]
    keys = m["accountKeys"] + meta["loadedAddresses"]["writable"] + meta["loadedAddresses"]["readonly"]
    assert stage in keys
    if e["signature"] == example["transaction"]["transaction"]["signatures"][0]:
        assert phase == "verify" and t == example["transaction"]
        phase = "settle"
    else:
        calls = [x for x in m["instructions"] if keys[x["programIdIndex"]] == verifier]
        if len(calls)>1:
            assert all(len(decode(x["data"])) == 5 and decode(x["data"])[0]==4
                       and keys[x["accounts"][1]]==stage for x in calls)
        ix = calls[0]
        accounts = [keys[j] for j in ix["accounts"]]
        assert stage in accounts
        data = decode(ix["data"])
        op = data[0]
        if op == 3:
            assert phase == "start" and accounts[1:3] == [vk, stage]
            assert data[33:65] == receipt[40:72] and data[65:68] == receipt[72:75] and data[68:] == receipt[76:]
            phase = "init"
        elif op == 4 and len(data)==5:
            assert phase == "init" and accounts[1]==stage
        elif op == 4:
            assert phase in ("init","upload") and accounts[1] == stage
            assert int.from_bytes(data[1:5],"little") == len(proof) and len(data)>5
            proof.extend(data[5:])
            phase = "upload"
        elif op == 5:
            assert phase == "upload" and len(proof) == int.from_bytes(receipt[76:],"little")
            phase = "freeze"
        elif op == 6:
            assert phase in ("freeze","verify") and accounts[:2] == [vk,stage]
            phase = "verify"
        else:
            raise ValueError(op)
    index = keys.index(stage)
    assert meta["preBalances"][index] == (rows[-1]["stage"] if rows else 0)
    rows.append(dict(stage=meta["postBalances"][index],phase=phase,cu=meta["computeUnitsConsumed"],fee=meta["fee"],end=len(proof)))
assert phase == "settle"
(public/"coreceipt-proof.bin").write_bytes(proof)
archive = dict(rows=rows, sha256=hashlib.sha256(proof).hexdigest())
(public/"coreceipt-cost.json").write_text(json.dumps(archive, separators=(",", ":")))
evidence = [[e["signature"] for e in example["history"]], archive]
print("COST_CAPTURE", hashlib.sha256(json.dumps(evidence, separators=(",", ":")).encode()).hexdigest())
for k in dict.fromkeys(row["phase"] for row in rows):
    group = [r for r in rows if r["phase"] == k]
    print(k,len(group),sum(r["cu"] for r in group),sum(r["fee"] for r in group))
print("Proof",len(proof),hashlib.sha256(proof).hexdigest())
