"""Produce pinned Osaka execution witnesses on a private, ephemeral Anvil.

The expected checkpoint is emitted separately for offline test administration.
A real verifier must obtain it independently. No chain consensus is modeled.
"""
import argparse
from contextlib import nullcontext
from pathlib import Path

from row_effects import VAULT, local_osaka, loopback_rpc, sig, transaction_sender, word

ORDER = VAULT.parents[2] / "crates/dreggference-sdk/tests/fixtures/solana-fill.bin"


def number(n):
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def raw(text):
    return bytes.fromhex(text[2:])


def rlp(data):
    sequence = isinstance(data, list)
    body = b"".join(map(rlp, data)) if sequence else data
    if not sequence and len(body) == 1 and body[0] < 128:
        return body
    short = 192 if sequence else 128
    size = len(body)
    if size < 56:
        return bytes([short + size]) + body
    length = number(size)
    return bytes([short + 55 + len(length)]) + length + body


def header(block):
    fields = """
    parentHash sha3Uncles miner stateRoot transactionsRoot receiptsRoot logsBloom
    difficulty number gasLimit gasUsed timestamp extraData mixHash nonce baseFeePerGas
    withdrawalsRoot blobGasUsed excessBlobGas parentBeaconBlockRoot requestsHash
    """.split()
    integers = {7, 8, 9, 10, 11, 15, 17, 18}
    return rlp([number(int(block[k], 16)) if i in integers else raw(block[k])
                for i, k in enumerate(fields)])


def receipt(r):
    assert r["type"] == "0x2" and r["status"] == "0x1"
    logs = [[raw(e["address"]), list(map(raw, e["topics"])), raw(e["data"])] for e in r["logs"]]
    return b"\x02" + rlp([b"\x01", number(int(r["cumulativeGasUsed"], 16)), raw(r["logsBloom"]), logs])


def target_call(terms, payout):
    # uint128 fields and the timestamp are right-aligned; bytes16 is left-aligned.
    enc = (terms[:128] + bytes(16) + terms[128:176] + bytes(16) + terms[176:288]
           + bytes(24) + terms[288:344] + bytes(16) + terms[344:])
    # Declared minimum 99, actual ETH received 100. Verify the latter.
    return bytes.fromhex("c79b6b83") + enc + word(99) + payout


def prefill(rpc, send, vault, position):
    # These are ordinary, unrelated deposits. Capture the pre-fill frontier
    # before the insertion can overwrite any row during a base-four carry.
    deposit = sig("depositEth(bytes32,bytes32,bytes24)")
    for i in range(position):
        send(deposit + word(i + 1) + word(0) + word((i + 1) << 64), vault, value=i + 1)
    if position:
        send(sig("commitRoot()"), vault)
    frontier = bytearray()
    for level in range(16):
        for child in range((position >> (level * 2)) & 3):
            slot = 30 + 3 * level + child  # DreggFiVaultHelpers.vSlotFrontierBase
            frontier.extend(raw(rpc("eth_getStorageAt", vault, hex(slot), "latest")))
    return bytes(frontier)


def generate(out, position=0, anvil_port=None):
    if not __debug__:
        raise RuntimeError("Evidence generation requires assertions enabled")
    if not 0 <= position <= 4096:
        raise ValueError("Rehearsal limits the number of local deposits to 4096")
    legacy = ORDER.read_bytes()
    assert len(legacy) == 852
    terms = legacy[220:596]
    expiry = int.from_bytes(terms[288:296], "big")
    timestamp = int.from_bytes(legacy[-32:], "big")
    # --anvil-port is the private Anvil created by web/scripts/evm-check.mjs.
    # That path has already deployed and initialized the actual row verifier.
    chain = local_osaka() if anvil_port is None else nullcontext(loopback_rpc(anvil_port))
    with chain as rpc:
        assert int(rpc("eth_chainId"), 16) == 31337
        assert "anvil" in rpc("web3_clientVersion").lower()
        def digest(data):
            return raw(rpc("web3_sha3", "0x" + data.hex()))

        send = transaction_sender(rpc)
        vault = "0x" + legacy[104:124].hex()
        rpc("anvil_setTime", (timestamp - position - 100) * 1000)
        if anvil_port is None:
            deployed = send(VAULT.read_bytes())["contractAddress"]
            assert deployed.lower() == vault
            send(sig("initialize(bytes32,address,address,bytes32,bytes32,uint64)")
                 + b"".join(map(word, [123, 456, 789, 1, 2, 3600])), vault)
        code = VAULT.with_name("DreggFiVault.bin").read_bytes()
        assert raw(rpc("eth_getCode", vault, "latest")) == code
        assert int(rpc("eth_call", dict(to=vault, data="0x0be4f422"), "latest"), 16) == 0
        siblings = prefill(rpc, send, vault, position)
        out.mkdir(exist_ok=True, parents=True)
        clean = rpc("evm_snapshot")

        def checkpoint():
            b = rpc("eth_getBlockByNumber", "latest", False)
            h = header(b)
            assert digest(h) == raw(b["hash"])
            pin = raw(b["hash"]) + legacy[96:104] + raw(vault) + digest(code)
            return b, h, pin

        def witness(block, slot):
            proof = rpc("eth_getProof", vault, ["0x" + slot.hex()], block["number"])
            assert raw(proof["codeHash"]) == digest(code)
            storage = proof["storageProof"][0]
            return [list(map(raw, proof["accountProof"])), list(map(raw, storage["proof"]))], int(storage["value"], 16)

        rpc("evm_setAutomine", False)
        # Two authenticated refusals. A positive state at expiry+1 and
        # an empty state at expiry are both insufficient for a refund.
        def empty_case(name, when, expected):
            rpc("evm_setNextBlockTimestamp", when)
            rpc("evm_mine")
            b, h, pin = checkpoint()
            assert int(b["timestamp"], 16) == when
            state, scope = witness(b, word(2))
            assert word(scope) == terms[32:64]
            key = legacy[660:692]
            path, value = witness(b, digest(key + word(103)))
            assert value == expected
            bundle = rlp([b"DRGNAE01", legacy[:596], h, *state, path[1]])
            (out / (name + "-pin.bin")).write_bytes(pin)
            (out / (name + ".bin")).write_bytes(bundle)
            print(name, b["hash"], "bytes", len(bundle))

        empty_case("at-expiry", expiry, 0)
        empty_case("empty", expiry + 1, 0)
        if not rpc("evm_revert", clean):
            raise RuntimeError("could not restore pre-fill destination")
        rpc("evm_setAutomine", False)
        rpc("evm_setNextBlockTimestamp", timestamp)
        sender = rpc("eth_accounts")[0]
        nonce = int(rpc("eth_getTransactionCount", sender, "latest"), 16)
        ids = []
        for i, (data, value) in enumerate([(target_call(terms, legacy[724:756]), 100), (sig("commitRoot()"), 0)]):
            tx = dict(to=vault, data="0x" + data.hex(), value=hex(value), gas="0x200000", nonce=hex(nonce+i))
            tx["from"] = sender
            ids.append(rpc("eth_sendTransaction", tx))
        rpc("evm_mine")
        b, h, pin = checkpoint()
        assert b["transactions"] == ids
        rs = [rpc("eth_getTransactionReceipt", i) for i in ids]
        event = rs[0]["logs"][-1]
        assert b"".join(map(raw, event["topics"] + [event["data"]])) == legacy[596:]
        # RLP(0) and RLP(1) split at the first nibble, leaving 0 and 1.
        leaves = [rlp([bytes([0x30 | i]), receipt(r)]) for i, r in enumerate(rs)]
        branch = [b""] * 17
        branch[8], branch[0] = map(digest, leaves)
        root = rlp(branch)
        assert digest(root) == raw(b["receiptsRoot"])
        state, scope = witness(b, word(2))
        assert word(scope) == terms[32:64]
        assert int(rs[0]["logs"][0]["topics"][1], 16) == position
        assert int(rs[1]["logs"][0]["topics"][1], 16) == position + 1
        tag = b"DRGFEV02" if position else b"DRGFEV01"
        bundle = rlp([tag, legacy[:596], h, *state, root, *leaves, *([siblings] if position else [])])
        (out / "order.bin").write_bytes(legacy)
        (out / "pin.bin").write_bytes(pin)
        (out / "fill.bin").write_bytes(bundle)
        print("fill", b["hash"], "gas", [int(r["gasUsed"], 16) for r in rs], "bytes", len(bundle))

        empty_case("already-filled", expiry + 1, 1)
        rpc("evm_setAutomine", True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--position", type=int, default=0)
    parser.add_argument("--anvil-port", type=int, help="Use the initialized local evm-check harness")
    args = parser.parse_args()
    generate(args.out, args.position, args.anvil_port)
