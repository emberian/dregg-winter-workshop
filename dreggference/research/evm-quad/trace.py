# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-hash[pycryptodome]==0.7.1", "rlp==4.1.0", "trie==3.1.0"]
# ///
"""Differentially check the large fixture on a fresh, private Osaka Anvil."""
from contextlib import nullcontext
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from eth_hash.auto import keccak
import rlp
from trie import HexaryTrie

from fixtures import ROOT, pricing, check

sys.path.insert(0, str(ROOT / "dreggference/scripts"))
from solana_fill_evidence import generate, header, local_osaka, raw, word


def open_slots(rpc, block, pin, keys):
    address = pin[40:60]
    proof = rpc("eth_getProof", "0x" + address.hex(), ["0x" + word(k).hex() for k in keys], block["number"])

    def opened(root, key, path):
        return HexaryTrie.get_from_proof(root, keccak(key), [rlp.decode(raw(n)) for n in path])

    check(keccak(header(block)) == raw(block["hash"]), "header hash")
    account = opened(raw(block["stateRoot"]), address, proof["accountProof"])
    _, _, storage, code = rlp.decode(account)
    check(code == pin[60:], "runtime")
    values = {}
    for key, path in zip(keys, proof["storageProof"], strict=True):
        check(int(path["key"], 16) == key, "storage key")
        encoded = opened(storage, word(key), path["proof"])
        values[key] = rlp.decode(encoded).rjust(32, b"\0") if encoded else word(0)
    return values


def replay(rpc, parent, block, pin):
    check(block["parentHash"] == parent["hash"], "parent link")
    *others, tx = block["transactions"]
    check(raw(tx["to"]) == pin[40:60], "vault")
    # The only preceding calls are plain transfers to an unrelated EOA.
    for other in others:
        check(other["input"] == "0x" and other["to"] != tx["to"] and
              rpc("eth_getCode", other["to"], parent["number"]) == "0x", "other transaction")
    call = dict(to=tx["to"], data=tx["input"], value=tx["value"])
    call["from"] = tx["from"]
    trace = rpc("debug_traceCall", call, parent["number"],
                dict(disableStorage=True, enableMemory=True, blockOverrides={"time": block["timestamp"]}))
    check(not trace["failed"], "successful call")
    rows, reads, writes = [], [], []
    steps = trace["structLogs"]
    for step, following in zip(steps, steps[1:]):
        check(step["depth"] == 1, "nested call")
        if step["op"] not in ("SLOAD", "SSTORE", "KECCAK256"):
            continue
        key = int(step["stack"][-1], 16)
        if step["op"] == "SLOAD":
            reads.append((key, word(int(following["stack"][-1], 16))))
        elif step["op"] == "SSTORE":
            writes.append((key, word(int(step["stack"][-2], 16))))
        elif int(step["stack"][-2], 16) == 135:
            msg = b"".join(map(raw, step["memory"]))[key:key+135]
            result = word(int(following["stack"][-1], 16))
            check(len(msg) == 135 and keccak(msg) == result, "trace digest")
            rows.append(msg + result)
    return rows, [(k, v) for k, v in reads if 30 <= k <= 78], writes


def run(rpc, tmp, samples):
    generate(tmp, position=255, publish_each=True, delayed=True, osaka=lambda: nullcontext(rpc))
    pin = (tmp / "pin.bin").read_bytes()
    fixture_pin = (pricing["FIXTURES"] / "large-pin.bin").read_bytes()
    check(pin[32:] == fixture_pin[32:], "chain, vault and runtime")
    height = int(rpc("eth_blockNumber"), 16)
    pre, fill, publish = [rpc("eth_getBlockByNumber", hex(i), True) for i in range(height-2, height+1)]
    check(raw(publish["hash"]) == pin[:32], "local checkpoint")
    index, cm, siblings, root = pricing["fixture"]("large-")
    check(index == 255, "large index")
    before = open_slots(rpc, pre, pin, [8, 27, *range(30, 43)])
    after = open_slots(rpc, fill, pin, [8, 42])
    final = open_slots(rpc, publish, pin, [8, 9, 27, 42])
    check(before[8] == before[27] == word(index), "pre-count")
    check(after[8] == final[8] == final[27] == word(index + 1), "post-count")
    check(after[42] == final[42] and final[9] == root, "poststate")
    check(b"".join(before[s] for s in range(30,42)) == siblings, "prestate vs receipt frontier")
    inserted, left, writes = replay(rpc, pre, fill, pin)
    published, forwarded, updates = replay(rpc, fill, publish, pin)
    check(left == [(s, before[s]) for s in range(30,42)], "insertion reads")
    check(writes[-2:] == [(42, after[42]), (8, after[8])], "insertion writes")
    check(forwarded == [(42, after[42])], "forwarded read")
    check(updates[:2] == [(9, root), (27, final[27])], "publication writes")
    # Compare every preimage, including the discarded zero chains.
    check(len(inserted) == 4 and len(published) == 32, "quad counts")
    zero = word(0)
    for level, row in enumerate(published[1::2]):
        check(row[:135] == b"DRGQN5K" + zero*4, "zero chain")
        if level < 4:
            check(row == published[2*level], "empty carries")
        zero = row[135:]
    path = b"".join(inserted + published[8::2])
    public = (index.to_bytes(4,"big") + after[8][-8:] + bytes([42])
              + cm + after[42] + final[9] + siblings)
    check(path == (samples / "large-fill.path").read_bytes(), "slab rows")
    check(public == (samples / "large-fill.public").read_bytes(), "slab statement")
    print("Osaka verified 12 prestate reads, slot 42 write and read, counts, root and all 36 quad calls.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp, local_osaka() as rpc:
        run(rpc, Path(tmp), Path(sys.argv[1]))
