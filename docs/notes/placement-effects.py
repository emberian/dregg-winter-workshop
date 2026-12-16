# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-hash==0.7.1", "pycryptodome==4.8.0", "rlp==4.1.0", "trie==3.1.0",
#                 "blake3==1.0.12", "solders==0.29.0"]
# ///
"""Optimize raw node delivery with the actual Osaka vault and replay a pinned Agave edge."""
from contextlib import nullcontext
from dataclasses import replace
import gzip
import json
from pathlib import Path
import sys
import tempfile

import rlp
from trie import HexaryTrie
from trie.exceptions import MissingTrieNode
from trie.utils.nibbles import add_nibbles_terminator, bytes_to_nibbles, encode_nibbles

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "consensus/research/bank"))
sys.path.insert(0, str(ROOT / "dreggference/research/evm-read"))
import capture as evm
from delta import Change, Edge, Image, Route, check, k, verify_order


def refuse(action):
    try:
        action()
    except (ValueError, MissingTrieNode):
        return
    raise AssertionError("accepted incomplete or incompatible evidence")


def price(data):
    return sum(map(len, data))


def minimize(accept, offered, cache=frozenset()):
    """Every lookup follows a deterministic root-to-key path. Removing nodes
    can only break it. Each surviving node is necessary even with all others."""
    needed = offered - cache
    accept(needed | cache)
    for node in sorted(needed):
        try:
            accept((needed - {node}) | cache)
        except MissingTrieNode:
            continue
        needed.remove(node)
    accept(needed | cache)
    for node in needed:
        refuse(lambda: accept((offered | cache) - {node}))
    return needed


def osaka(rpc, out, base):
    evm.generate(out, position=5, delayed=True, osaka=lambda: nullcontext(rpc))
    address = (out / "order.bin").read_bytes()[104:124]
    vault = "0x" + address.hex()
    runtime = k(evm.VAULT.with_name("DreggFiVault.bin").read_bytes())
    block = rpc("eth_getBlockByNumber", "latest", False)
    tip = evm.raw(block["hash"])
    root = evm.raw(rpc("eth_call", {"to": vault, "data": "0x" + evm.sig("currentRoot()").hex()},
                       block["number"]))
    unknown = k(b"unpublished")
    now, age = int(block["timestamp"], 16), 30
    paths = {}
    for key, expected in [(root, now), (unknown, 0)]:
        slot, stamp = evm.query(rpc, block, vault, runtime, key, base)
        check(stamp == expected, "differential")
        wire = rpc("eth_getProof", vault, ["0x" + slot.hex()], block["number"])
        paths[key] = set(map(evm.raw, wire["accountProof"] + wire["storageProof"][0]["proof"]))

    def open_under(header, nodes, keys):
        check(k(header) == tip, "different history")
        fields = rlp.decode(header)
        check(int.from_bytes(fields[11], "big") == now, "clock")
        db = {k(node): node for node in nodes}
        account = HexaryTrie(db, fields[3])[k(address)]
        _, _, storage, code = rlp.decode(account)
        check(code == runtime, "code")
        trie = HexaryTrie(db, storage)
        for key in keys:
            slot = k(key + evm.word(base))
            value = trie[k(slot)]
            stamp = rlp.decode(value, rlp.sedes.big_endian_int) if value else 0
            check(stamp < 2**64, "host width")
            if key == root:
                check(max(1, now - age) <= stamp <= now, "not fresh")
            else:
                check(key == unknown and not value, "not absent")
        return storage

    bundle = (out / "fill.bin").read_bytes()
    tag, prefix, header, account, scope, _, _, _, index, branch, _ = rlp.decode(bundle)
    check(tag == b"DRGFEV04" and prefix[104:124] == address, "fixture")
    cached = set(account + scope)
    storage = open_under(header, cached, [])
    receipts = HexaryTrie({k(n): n for n in branch}, rlp.decode(header)[5])
    receipt = receipts[rlp.encode(int.from_bytes(index, "big"))]
    status, _, _, [(sender, (event, _, published), time)] = rlp.decode(receipt[1:])
    check(receipt[0] == 2 and status == b"\1" and sender == address and
          event == k(b"RootCommitted(uint64,bytes32,uint64)") and
          published == root and time == evm.word(now), "publication")
    check(HexaryTrie({k(n): n for n in cached}, storage)[k(evm.word(2))] ==
          rlp.encode(prefix[252:284].lstrip(b"\0")), "scope")
    tag, other, rival, a, s, f = rlp.decode((out / "empty.bin").read_bytes())
    check(tag == b"DRGNAE01" and other == prefix and
          rlp.decode(rival)[8] == rlp.decode(header)[8] and k(rival) != tip, "fork control")
    refuse(lambda: open_under(rival, set(a+s+f), []))
    refuse(lambda: open_under(header, set(a+s+f), []))

    # No eth_getProof data here. The fill's scope branch might already
    # commit directly to the leaf we can synthesize. A miss needs fallback.
    def reconstruct(stamp):
        path = k(k(root + evm.word(base)))
        trie = HexaryTrie({k(n): n for n in cached}, storage)
        try:
            trie[path]
        except MissingTrieNode as miss:
            suffix = bytes_to_nibbles(path)[len(miss.prefix):]
            hp = encode_nibbles(add_nibbles_terminator(suffix))
            leaf = rlp.encode([hp, rlp.encode(stamp)])
            check(k(leaf) == miss.missing_node_hash, "leaf mismatch")
            open_under(header, cached | {leaf}, [root])
            return leaf
        raise AssertionError("fixture no longer needs a node")

    leaf = reconstruct(now)
    refuse(lambda: reconstruct(now - 1))

    def need(keys, have=frozenset()):
        return minimize(lambda nodes: open_under(header, nodes, keys),
                        set.union(*(paths[key] for key in keys)), have)

    present, absent, both = need([root]), need([unknown]), need([root, unknown])
    check(both == present | absent, "inconsistent traversal")
    extra = need([root], cached)
    check(extra == {leaf}, "reconstruction differs from minimum raw supplement")
    print("Osaka header", len(header), "bytes, fill", len(bundle), "bytes")
    for name, nodes in [("fresh", present), ("absent", absent), ("both", both),
                        ("fresh after fill", extra), ("absent after fill", need([unknown], cached)),
                        ("both after fill", need([root, unknown], cached))]:
        print(name, len(nodes), "nodes", price(nodes), "bytes")
    print("reconstructed fresh from fill only, extra bytes", price(need([root], cached | {leaf})),
          "both", price(need([root, unknown], cached | {leaf})))
    print("same-height competing fork rejected, all retained nodes individually necessary")


def bank():
    fixture = ROOT / "panzk/research/bank/fixtures"
    policy = json.loads((fixture / "fill.policy.json").read_bytes())
    data = json.loads(gzip.decompress((fixture / "fill.json.gz").read_bytes()))
    decode = bytes.fromhex

    def image(x):
        return None if x is None else Image(x["lamports"], decode(x["owner"]),
                                            decode(x["data"]), x["executable"])

    rows = tuple(Change(decode(x["key"]), image(x["old"]), image(x["new"]))
                 for x in data["changes"])
    edge = Edge(decode(data["parent_inner"]), decode(data["parent_raw"]), data["signatures"], rows)
    [p] = policy["routes"]
    route = Route(decode(p["genesis"]), decode(p["program"]), p["tier"],
                  decode(p["terms"]), decode(p["pin"]))

    def accept(changes):
        return verify_order(policy["slot"], policy["version"], decode(policy["block"]),
                            data["footer"], replace(edge, rows=changes), route)

    record = accept(rows)
    check(len(record) == 197 and record == decode(data["record"]) and record[136] == 1, "fill")
    for i in range(len(rows)):
        refuse(lambda: accept(rows[:i] + rows[i + 1:]))
    material = [x.preimage(r.key) for r in rows for x in (r.old, r.new) if x is not None]
    print("Agave slot", policy["slot"], len(rows), "changes", len(material), "images",
          price(material), "hash input bytes,", len(material)*32, "XOF output blocks")
    print("every single-row omission rejected, leaf", k(b"JSP2REV1/ACCOUNT/v1" + record).hex())


if __name__ == "__main__":
    base = int(Path(sys.argv[1]).read_text()) if len(sys.argv) > 1 else 100
    check(base == 100, "expected recovered layout")
    with tempfile.TemporaryDirectory() as tmp, evm.local_osaka() as rpc:
        osaka(rpc, Path(tmp), base)
    bank()
