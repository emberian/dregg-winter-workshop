#!/usr/bin/env python3
"""One read-only snapshot of successful public Sepolia calls, shared by visitors."""
import json
import os
from pathlib import Path
import sys
import time
import urllib.request

URL = "https://ethereum-sepolia-rpc.publicnode.com"
NETWORK = 11155111
# Successful events only. Never infer a spend from timing, fee payer or amount.
SPEND = "0xe13c460a39759dda9a2723a112384805dbc4fce5e51204130886580fea072f36"
OPEN = "0x775e76df3bcbddb437ea19585c557f6fc8c0c6118e060606bb2ff34e7ad16c53"
COLLECT = "0xd3fafd730b42e4eadd09da60e4f0c14f64f1e14b32ff9d27939a127a9584ead8"
REFUND = "0x1535ab411323bb41ad642ccf14068bbd78818ed38dd9b4421c927cc6eeb07e2d"


def rpc(method, *params):
    data = json.dumps(dict(jsonrpc="2.0", method=method, params=params, id=1)).encode()
    req = urllib.request.Request(URL, data, {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=10) as response:
        return json.loads(response.read(8 * 1024 * 1024))["result"]


def require(condition):
    if not condition:
        raise ValueError("Inconsistent Sepolia snapshot")


def describe(row, contracts, logs):
    to = row["to"]
    if to == contracts["vault"]:
        return {"0x7051a7aa": "Deposit", "0xd34353c9": "Publish root"}.get(row["selector"])
    for event in logs:
        if event["removed"] or not event["topics"]:
            continue
        topic = event["topics"][0]
        body = bytes.fromhex(event["data"][2:])
        if to == contracts["verifier"] and event["address"].lower() == contracts["vault"] and topic == SPEND:
            require(len(body) == 64)
            amount = int.from_bytes(body[:32], "big")
            if amount:
                row.update(paid_wei=str(amount))
                return "Withdraw"
            return "Transfer"
        if to == contracts["escrow"] and event["address"].lower() == to and topic in (OPEN, COLLECT, REFUND):
            require(len(body) == (32 if topic == REFUND else 64))
            row.update(channel=event["topics"][1])
            if topic != REFUND:
                row.update(ticks=int.from_bytes(body[:32], "big"))
            if topic != OPEN:
                row.update(paid_wei=str(int.from_bytes(body[-32:], "big")))
            return {OPEN: "Open lease", COLLECT: "Collect", REFUND: "Refund"}[topic]


def snapshot(manifest, lease, previous, skipped=None):
    require(manifest["chainId"] == lease["chainId"] == NETWORK == int(rpc("eth_chainId"), 16))
    contracts = {key: manifest[key] for key in ("vault", "verifier")}
    contracts["escrow"] = lease["escrow"]
    for source in (manifest, lease):
        require(rpc("eth_getBlockByNumber", hex(source["deploymentBlock"]), False)["hash"]
                == source["deploymentHash"])
    head = rpc("eth_getBlockByNumber", "latest", False)
    require(-45 <= time.time() - int(head["timestamp"], 16) < 180)
    last = int(head["number"], 16)
    first = max(manifest["deploymentBlock"], last - 3999)
    safe = rpc("eth_getBlockByNumber", "safe", False)
    safe_number = min(int(safe["number"], 16), last) if safe else None
    logs = rpc("eth_getLogs", dict(address=list(contracts.values()), fromBlock=hex(first), toBlock=hex(last)))
    # Cache by block hash as well as transaction. A reorg invalidates both the
    # transaction's placement and its receipt even if the hash is unchanged.
    known = {(r["hash"], r["block_hash"]): r for r in previous.get("transactions", [])
             if previous.get("contracts") == contracts}
    records, seen, stamps = [], set(), {}
    # The timer shares one RPC allowance across all visitors. A forwarded
    # call remains a non-row on the same block even when it emits many logs.
    # Keep this small negative cache out of the public feed.
    if skipped is None:
        skipped = []
    rejected = set(skipped)
    skipped.clear()
    misses = 0
    for log in sorted(logs, key=lambda x: (int(x["blockNumber"], 16), int(x["transactionIndex"], 16)), reverse=True):
        txid, block = log["transactionHash"], log["blockHash"]
        if txid in seen or log["removed"]:
            continue
        seen.add(txid)
        if len(records) >= 100:
            break
        if (txid, block) in known:
            records.append(known[txid, block])
            continue
        cache_key = txid + "/" + block
        if cache_key in rejected:
            skipped.append(cache_key)
            continue
        if misses >= 24:
            break
        misses += 1
        receipt = rpc("eth_getTransactionReceipt", txid)
        require(receipt["transactionHash"] == txid and receipt["blockHash"] == block
                and receipt["blockNumber"] == log["blockNumber"] and receipt["status"] == "0x1")
        if (receipt["to"] or "").lower() not in contracts.values():
            skipped.append(cache_key)
            continue
        tx = rpc("eth_getTransactionByHash", txid)
        require(tx["hash"] == txid and tx["blockHash"] == block and tx["to"].lower() == receipt["to"].lower()
                and tx["from"].lower() == receipt["from"].lower())
        if block not in stamps:
            header = rpc("eth_getBlockByNumber", log["blockNumber"], False)
            require(header["hash"] == block)
            stamps[block] = int(header["timestamp"], 16)
        gas = int(receipt["gasUsed"], 16)
        row = dict(hash=txid, block_hash=block, block=int(log["blockNumber"], 16),
                   to=tx["to"].lower(), value=str(int(tx["value"], 16)), gas=gas, time=stamps[block],
                   fee=str(gas * int(receipt["effectiveGasPrice"], 16)),
                   data_bytes=len(tx["input"]) // 2 - 1, selector=tx["input"][:10])
        row["from"] = tx["from"].lower()
        row["name"] = describe(row, contracts, receipt["logs"])
        if row["name"]:
            records.append(row)
        else:
            skipped.append(cache_key)
    require(rpc("eth_getBlockByNumber", hex(last), False)["hash"] == head["hash"])
    return dict(chain_id=NETWORK, head=last, first=first, safe=safe_number,
                observed=int(time.time()), contracts=contracts, transactions=records)


if __name__ == "__main__":
    vault_path, lease_path, destination = map(Path, sys.argv[1:])
    cache = destination.with_suffix(".ignored")
    skipped = cache.read_text().splitlines() if cache.exists() else []
    feed = snapshot(json.loads(vault_path.read_text()), json.loads(lease_path.read_text()),
                    json.loads(destination.read_text()) if destination.exists() else {}, skipped)
    stage = destination.with_suffix(".next")
    stage.write_text(json.dumps(feed, separators=(",", ":")) + "\n")
    os.replace(stage, destination)
    stage.write_text("\n".join(skipped[:4096]))
    os.replace(stage, cache)
    print(f'Sepolia block {feed["head"]} · {len(feed["transactions"])} recent calls')
