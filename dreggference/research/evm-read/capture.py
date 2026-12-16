# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-hash[pycryptodome]==0.7.1", "rlp==4.1.0", "trie==3.1.0"]
# ///
"""Local reader. Anvil fixes the header, independent trie checks fix the read."""
from contextlib import nullcontext
import json
from pathlib import Path
import sys

from eth_hash.auto import keccak
import rlp
from trie import HexaryTrie

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from solana_fill_evidence import generate, header, local_osaka, raw, sig, word, VAULT


def checked(condition, message):
    if not condition:
        raise ValueError(message)


def trie(root, key, proof):
    return HexaryTrie.get_from_proof(root, keccak(key), [rlp.decode(raw(v)) for v in proof])


def opened(pin, header_bytes, address, code_hash, root, base, proof):
    checked(keccak(header_bytes) == pin, "header")
    fields = rlp.decode(header_bytes)
    checked(len(fields) == 21, "Osaka header")
    slot = keccak(root + word(base))
    account = trie(fields[3], raw(address), proof["accountProof"])
    _, _, storage, code = rlp.decode(account)
    checked(code == code_hash, "runtime")
    path = proof["storageProof"][0]["proof"]
    value = trie(storage, slot, path)
    stamp = int.from_bytes(rlp.decode(value), "big") if value else 0
    checked(stamp < 2**64, "full timestamp exceeds the host profile")
    return slot, stamp


def query(rpc, block, address, code_hash, root, base):
    slot = keccak(root + word(base))
    proof = rpc("eth_getProof", address, ["0x" + slot.hex()], block["number"])
    _, stamp = opened(raw(block["hash"]), header(block), address, code_hash, root, base, proof)
    for fn, expect in [("knownRoots(bytes32)", int(stamp != 0)), ("rootTimestamp(bytes32)", stamp)]:
        data = sig(fn) + root
        answer = rpc("eth_call", {"to": address, "data": "0x" + data.hex()}, block["number"])
        checked(raw(answer) == word(expect), fn)
    return proof, stamp


def reconstruct(out):
    # Only reader.json, the runtime, and the slot extracted from that runtime
    # are trusted local inputs. Never take any of them from the prover.
    reader = json.loads((out / "reader.json").read_text())
    evidence = json.loads((out / "archive.json").read_text())
    block_hash = raw(reader["block"])
    root, vault = raw(reader["root"]), reader["vault"]
    now, age = reader["now"], reader["age"]
    code_hash = keccak(VAULT.with_name("DreggFiVault.bin").read_bytes())
    base = int((out / "base.txt").read_text())
    slot, stamp = opened(block_hash, raw(evidence["header"]), vault, code_hash,
                         root, base, evidence["proof"])
    scope = keccak(b"dregg/vault-read/v1" + word(31337) + raw(vault) + code_hash +
                   block_hash + root + word(base) + word(now) + word(age))
    leaf = keccak(slot + stamp.to_bytes(8, "little") + bytes(24))
    return (root + slot + scope + keccak(scope + leaf) +
            b"".join(t.to_bytes(8, "little") for t in (stamp, now, age)))


def run(out):
    base = int((out / "base.txt").read_text())
    runtime = VAULT.with_name("DreggFiVault.bin").read_bytes()
    with local_osaka() as rpc:
        generate(out / "local", position=5, delayed=True, osaka=lambda: nullcontext(rpc))
        vault = "0x" + (out / "local/order.bin").read_bytes()[104:124].hex()
        block = rpc("eth_getBlockByNumber", "latest", False)
        checked(raw(rpc("eth_getCode", vault, block["number"])) == runtime, "deployed runtime")
        get_root = {"to": vault, "data": "0x" + sig("currentRoot()").hex()}
        root = raw(rpc("eth_call", get_root, block["number"]))
        code_hash = keccak(runtime)
        proof, stamp = query(rpc, block, vault, code_hash, root, base)
        now, age = int(block["timestamp"], 16), 30
        checked(0 < stamp == now, "publication")
        unknown = keccak(b"unpublished")
        checked(query(rpc, block, vault, code_hash, unknown, base)[1] == 0, "absence")
        parent = rpc("eth_getBlockByHash", block["parentHash"], False)
        checked(query(rpc, parent, vault, code_hash, root, base)[1] == 0, "premature")
        (out / "reader.json").write_text(json.dumps(dict(block=block["hash"], vault=vault,
            root="0x"+root.hex(), now=now, age=age)))
        (out / "archive.json").write_text(json.dumps(dict(header="0x"+header(block).hex(), proof=proof)))
    (out / "request.bin").write_bytes(reconstruct(out))
    print(f"{len(runtime)} B runtime · base {base} · stamp {stamp} · parent and absent key refused")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    if sys.argv[2:] == ["--reader"]:
        (directory / "expected.bin").write_bytes(reconstruct(directory))
    elif len(sys.argv) == 2:
        run(directory)
    else:
        raise SystemExit("capture.py DIR [--reader]")
