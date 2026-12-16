"""Produce pinned Osaka execution witnesses on a private, ephemeral Anvil.

The expected checkpoint is emitted separately for offline test administration.
A real verifier must obtain it independently. No chain consensus is modeled.
Use --order and --payout for a fresh reservation. Omitting both replays
the historical browser export including its timestamp on a new local Anvil.
"""
import argparse
from contextlib import contextmanager, nullcontext
from pathlib import Path
import time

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


def receipt_proofs(block, receipts, digest):
    """Build the ordered receipts trie, keyed by RLP(txIndex), from the block.

    Receipt keys are prefix-free. All children are hashed because even a leaf
    with an empty path contains a receipt with a 256-byte bloom.
    """
    paths = [[] for _ in receipts]
    entries = []
    for i, (tx, r) in enumerate(zip(block["transactions"], receipts, strict=True)):
        assert r["transactionHash"] == tx and r["blockHash"] == block["hash"]
        assert int(r["transactionIndex"], 16) == i
        entries.append((rlp(number(i)).hex(), i))

    def compact(path, leaf):
        flag = (2 if leaf else 0) + len(path) % 2
        return bytes.fromhex(str(flag) + ("" if flag & 1 else "0") + path)

    def build(group, depth):
        first, i = min(group)
        if len(group) == 1:
            node = rlp([compact(first[depth:], True), receipt(receipts[i])])
        else:
            last, _ = max(group)
            end = depth
            while first[end] == last[end]:
                end += 1
            if end > depth:
                node = rlp([compact(first[depth:end], False), build(group, end)])
            else:
                children = {}
                for key, j in group:
                    children.setdefault(int(key[depth], 16), []).append((key, j))
                branch = [b""] * 17
                for digit, child in children.items():
                    branch[digit] = build(child, depth + 1)
                node = rlp(branch)
        for _, j in group:
            paths[j].append(node)
        return digest(node)

    assert build(entries, 0) == raw(block["receiptsRoot"]), "receipt trie root mismatch"
    return [path[::-1] for path in paths]


def target_call(terms, payout, declared):
    # uint128 fields and the timestamp are right-aligned; bytes16 is left-aligned.
    enc = (terms[:128] + bytes(16) + terms[128:176] + bytes(16) + terms[176:288]
           + bytes(24) + terms[288:344] + bytes(16) + terms[344:])
    return bytes.fromhex("c79b6b83") + enc + word(declared) + payout


def fill_and_commit(vault, fill_data, publish):
    """One-shot private Osaka transaction. Leave no helper runtime.

    The solver signs this initcode directly. Both calls target its chosen
    vault. Each must succeed and return the expected ABI width. SBF relies
    only on the vault's three ordered events under the authenticated header.
    """
    address = raw(vault)
    assert len(address) == 20 and len(fill_data) == 516 and len(publish) == 4
    payload = fill_data + publish

    def code(offset):
        # Copy both calldata slices into consecutive memory. CALL receives
        # zero output space. RETURNDATASIZE checks the returned tuple.
        init = bytearray(b"\x61" + len(payload).to_bytes(2, "big")
                         + bytes([0x60, offset, 0x5f, 0x39]))
        for start, size, value_op, returns in [
            (0, len(fill_data), 0x34, 96),  # CALLVALUE, three words
            (len(fill_data), 4, 0x5f, 32),  # PUSH0, one root
        ]:
            init.extend(bytes.fromhex("5f5f61") + size.to_bytes(2, "big")
                        + b"\x61" + start.to_bytes(2, "big") + bytes([value_op, 0x73])
                        + address + bytes.fromhex("5af1"))  # GAS, CALL
            init.extend(bytes([0x3d, 0x60, returns, 0x14, 0x16]))  # EQ, AND success
            init.extend(bytes([0x60, len(init) + 6, 0x57, 0x5f, 0x5f, 0xfd, 0x5b]))
        return bytes(init) + b"\x00"  # STOP

    return code(len(code(0))) + payload


def mine_ordered(rpc, sender, calls, gas="0x200000"):
    """Mine one sender's nonce-ordered calls under manual mining."""
    nonce = int(rpc("eth_getTransactionCount", sender, "latest"), 16)
    submitted = {}
    for i, call in enumerate(calls):
        to, data, value = call
        tx = dict(data="0x" + data.hex(), value=hex(value),
                  gas=gas if data else "0x5208", nonce=hex(nonce + i))
        if to is not None:
            tx["to"] = to
        tx["from"] = sender
        submitted[rpc("eth_sendTransaction", tx)] = call
    rpc("evm_mine")
    return submitted


def prefill(rpc, send, vault, position, publish_each):
    # These are ordinary, unrelated deposits. Capture the pre-fill frontier
    # before the insertion can overwrite any row during a base-four carry.
    deposit = sig("depositEth(bytes32,bytes32,bytes24)")
    commit = sig("commitRoot()")
    calls = []
    for n in range(1, position + 1):
        calls.append((vault, deposit + word(n) + word(0) + word(n << 64), n))
        if publish_each:
            calls.append((vault, commit, 0))
    if position and not publish_each:
        calls.append((vault, commit, 0))
    if position < 32:
        for to, data, value in calls:
            send(data, to, value=value)
    else:
        # Keep each deposit and optional publication a separate transaction.
        # Checking an entire block avoids one automining poll per deposit.
        sender = rpc("eth_accounts")[0]
        with manual_mining(rpc):
            for start in range(0, len(calls), 32):
                batch = calls[start:start + 32]
                submitted = mine_ordered(rpc, sender, batch, gas="0x80000")
                receipts = rpc("eth_getBlockReceipts", "latest")
                assert len(receipts) == len(batch)
                assert [r["transactionHash"] for r in receipts] == list(submitted)
                assert all(r["status"] == "0x1" for r in receipts)
        assert int(rpc("eth_getBalance", vault, "latest"), 16) == position * (position + 1) // 2
    frontier = bytearray()
    for level in range(16):
        for child in range((position >> (level * 2)) & 3):
            slot = 30 + 3 * level + child  # DreggFiVaultHelpers.vSlotFrontierBase
            frontier.extend(raw(rpc("eth_getStorageAt", vault, hex(slot), "latest")))
    return bytes(frontier)


@contextmanager
def fork(rpc):
    snapshot = rpc("evm_snapshot")
    try:
        yield
    finally:
        if not rpc("evm_revert", snapshot):
            raise RuntimeError("could not restore destination after control")


@contextmanager
def manual_mining(rpc):
    rpc("evm_setAutomine", False)
    try:
        yield
    finally:
        rpc("evm_setAutomine", True)


def generate(out, position=0, anvil_port=None, *, order=None, payout=None, delivery=None,
             delayed=False, legacy=False, before=2, between=1, publish_each=False,
             osaka=local_osaka, history_links=0, history_transfers=False, atomic=False):
    if not __debug__:
        raise RuntimeError("Evidence generation requires assertions enabled")
    if not 0 <= history_links <= 64:
        raise ValueError("History requires at most 64 descendants")
    if not 0 <= position <= 4096:
        raise ValueError("Rehearsal limits the number of local deposits to 4096")
    minimum_noise = 0 if atomic else 1
    if not minimum_noise <= before <= 256 or not minimum_noise <= between <= 256:
        raise ValueError(f"Choose {minimum_noise} to 256 unrelated transfers in each group")
    if atomic and (legacy or delayed):
        raise ValueError("Atomic publication requires a single receipt")
    if legacy and (delayed or order is not None):
        raise ValueError("Legacy replay only supports a same-block fixture fill")
    fixture = None
    if order is None:
        if payout is not None or delivery is not None or anvil_port is not None:
            raise ValueError("A fresh run needs --order and --payout")
        fixture = ORDER.read_bytes()
        assert len(fixture) == 852
        prefix, payout = fixture[:596], fixture[724:756]
        delivery = int.from_bytes(fixture[756:788], "big")
    else:
        if order.resolve() == (out / "order.bin").resolve():
            raise ValueError("Use a distinct input name. order.bin is the observed export")
        prefix = order.read_bytes()
        if len(prefix) != 596 or payout is None:
            raise ValueError("Expected a 596-byte order and --payout")
        payout = bytes.fromhex(payout.removeprefix("0x"))
    if len(payout) != 32 or not any(payout):
        raise ValueError("Payout must be a nonzero 32-byte Solana address")
    terms = prefix[220:]
    expiry = int.from_bytes(terms[288:296], "big")
    minimum = int.from_bytes(terms[176:192], "big")
    if delivery is None:
        delivery = minimum + 1
    if any(terms[144:176]) or not 0 < minimum <= delivery < 2**128:
        raise ValueError("Expected native ETH and a u128 delivery at or above the order minimum")
    # The fixture declared 99 and paid 100. For fresh runs declare the order
    # minimum and authenticate the actual amount paid, including any surplus.
    declared = delivery - 1 if fixture else minimum
    # --anvil-port is the private Anvil created by web/scripts/evm-check.mjs.
    # That path has already deployed and initialized the actual row verifier.
    chain = osaka() if anvil_port is None else nullcontext(loopback_rpc(anvil_port))
    with chain as rpc:
        assert int(rpc("eth_chainId"), 16) == int.from_bytes(prefix[96:104], "big") == 31337
        assert "anvil" in rpc("web3_clientVersion").lower()

        def digest(data):
            return raw(rpc("web3_sha3", "0x" + data.hex()))

        assert terms[:32] == digest(b"DRGPOOL5/SCOPE/v1" + prefix[:96])
        assert terms[32:64] == digest(b"DRGPOOL5/EVM/SCOPE/v1" + prefix[96:156])
        assert any(prefix[188:220])
        assert terms[344:] == digest(b"DRGXC/SOLANA-EVM/OPEN/v1" + terms[:64] + prefix[188:220])
        intent = digest(b"DRGXC/TERMS/v1" + terms)
        key = digest(b"DRGXC/FILLKEY/v1" + intent + terms[32:64])
        send = transaction_sender(rpc)
        vault = "0x" + prefix[104:124].hex()
        if fixture:
            timestamp = int.from_bytes(fixture[-32:], "big")
            rpc("anvil_setTime", (timestamp - position * (2 if publish_each else 1) - 100) * 1000)
        if anvil_port is None:
            deployed = send(VAULT.read_bytes())["contractAddress"]
            assert deployed.lower() == vault
            send(sig("initialize(bytes32,address,address,bytes32,bytes32,uint64)")
                 + prefix[124:156] + b"".join(map(word, [456, 789, 1, 2, 3600])), vault)
        code = VAULT.with_name("DreggFiVault.bin").read_bytes()
        assert raw(rpc("eth_getCode", vault, "latest")) == code
        assert raw(rpc("eth_getStorageAt", vault, "0x2", "latest")) == terms[32:64]
        assert int(rpc("eth_call", dict(to=vault, data="0x0be4f422"), "latest"), 16) == 0
        siblings = prefill(rpc, send, vault, position, publish_each)
        out.mkdir(exist_ok=True, parents=True)
        latest = int(rpc("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
        if latest >= expiry:
            raise ValueError("No time left to fill this order")

        def checkpoint():
            b = rpc("eth_getBlockByNumber", "latest", False)
            h = header(b)
            assert digest(h) == raw(b["hash"])
            pin = raw(b["hash"]) + prefix[96:104] + raw(vault) + digest(code)
            return b, h, pin

        def retain(name):
            if not history_links:
                return
            # This private process controls the fork. Keep the retained hash
            # and number separate from the untrusted header responses.
            if history_transfers:
                start = int(rpc("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
                for i in range(1, history_links + 1):
                    rpc("evm_setNextBlockTimestamp", start + i * 12)
                    sent = mine_ordered(rpc, sender, [(peer, word(i), i)], gas="0x10000")
                    receipts = rpc("eth_getBlockReceipts", "latest")
                    assert [r["transactionHash"] for r in receipts] == list(sent)
                    assert receipts[0]["status"] == "0x1"
            else:
                rpc("anvil_mine", hex(history_links), "0xc")
            tip = rpc("eth_getBlockByNumber", "latest", False)
            height = int(tip["number"], 16)
            reader = out / "reader"
            reader.mkdir(exist_ok=True)
            (reader / name).write_bytes(raw(tip["hash"]) + height.to_bytes(8, "big"))
            archive = out / "archive" / name
            archive.mkdir(parents=True, exist_ok=True)
            for i in range(history_links):
                b = rpc("eth_getBlockByNumber", hex(height - i), False)
                (archive / str(i)).write_bytes(header(b))

        def witness(block, slot):
            proof = rpc("eth_getProof", vault, ["0x" + slot.hex()], block["number"])
            assert raw(proof["codeHash"]) == digest(code)
            storage = proof["storageProof"][0]
            return [list(map(raw, proof["accountProof"])), list(map(raw, storage["proof"]))], int(storage["value"], 16)

        # Two authenticated refusals. A positive state at expiry+1 and
        # an empty state at expiry are both insufficient for a refund.
        def empty_case(name, when, expected):
            rpc("evm_setNextBlockTimestamp", when)
            rpc("evm_mine")
            b, h, pin = checkpoint()
            assert int(b["timestamp"], 16) == when
            state, scope = witness(b, word(2))
            assert word(scope) == terms[32:64]
            path, value = witness(b, digest(key + word(103)))
            assert value == expected
            bundle = rlp([b"DRGNAE01", prefix, h, *state, path[1]])
            (out / (name + "-pin.bin")).write_bytes(pin)
            (out / (name + ".bin")).write_bytes(bundle)
            print(name, b["hash"], "bytes", len(bundle))

        # The solver uses its own funded Anvil account. Its nonces order the
        # intervening plain ETH transfers without requiring a mempool policy.
        sender, peer = rpc("eth_accounts")[1:3]
        transfer = (peer, b"", 1)
        fill = (vault, target_call(terms, payout, declared), delivery)
        commit = (vault, sig("commitRoot()"), 0)

        if atomic:
            fill = (None, fill_and_commit(vault, fill[1], commit[1]), delivery)

        def reject_late_failure():
            # Fail the *second* call on a discarded fork. Verify that the
            # vault's balance and storage root, including its marker, survive.
            def before_after():
                proof = rpc("eth_getProof", vault, [], "latest")
                return proof["balance"], proof["storageHash"]

            with fork(rpc):
                prior = before_after()
                rpc("evm_setNextBlockTimestamp", timestamp)
                bad = (None, fill[1][:-4] + bytes(4), delivery)
                tx, = mine_ordered(rpc, sender, [bad])
                r = rpc("eth_getTransactionReceipt", tx)
                assert r["status"] == "0x0" and not r["logs"]
                trace = rpc("debug_traceTransaction", tx, {"tracer": "callTracer"})
                a, b = trace["calls"]
                assert a["to"].lower() == b["to"].lower() == vault
                assert not a.get("error") and len(raw(a["output"])) == 96
                assert b.get("error") and before_after() == prior
                print("reverted publication after successful fill; ETH and vault storage unchanged")

        def mine(calls):
            submitted = mine_ordered(rpc, sender, calls)
            b, h, pin = checkpoint()
            assert submitted.keys() <= set(b["transactions"])
            rs = [rpc("eth_getTransactionReceipt", txid) for txid in b["transactions"]]
            proofs = receipt_proofs(b, rs, digest)
            # Select by the submitted transaction hash. Only the mined
            # receipts determine the indices used for the inclusion proofs.
            mined = {}
            for r, path in zip(rs, proofs):
                call = submitted.get(r["transactionHash"])
                if call in (fill, commit):
                    mined[call] = (r, path)
            return b, h, pin, mined

        with manual_mining(rpc):
            with fork(rpc):
                empty_case("at-expiry", expiry, 0)
                empty_case("empty", expiry + 1, 0)
                retain("empty")
            # Explicitly leave the fork's future clock. Anvil can otherwise
            # mine several consecutive blocks with the same wall-clock second.
            if not fixture:
                timestamp = max(latest + 1, int(time.time()))
                if timestamp > expiry:
                    raise ValueError("Order expired before the solver could pay")
            if atomic:
                reject_late_failure()
            rpc("evm_setNextBlockTimestamp", timestamp)
            batch = [transfer] * (0 if legacy else before) + [fill]
            publication = [transfer] * (0 if legacy else between) + ([] if atomic else [commit])
            b, h, pin, mined = mine(batch if delayed else batch + publication)
            fill_header = h
            fill_block = b
            fr, fp = mined[fill]
            if delayed:
                rpc("evm_setNextBlockTimestamp", timestamp + 12)
                b, h, pin, mined = mine(publication)
                assert b["parentHash"] == fill_block["hash"]
            cr, cp = (fr, fp) if atomic else mined[commit]
            fi, ci = (int(r["transactionIndex"], 16) for r in (fr, cr))
            assert delayed or fi < ci or atomic
            filled = int(fill_block["timestamp"], 16)
            published = int(b["timestamp"], 16)
            assert filled <= expiry and (filled < published if delayed else filled == published)
            if atomic:
                assert len(fr["logs"]) == 3
                assert rpc("eth_getCode", fr["contractAddress"], "latest") == "0x"
            event = fr["logs"][1]
            assert event["address"].lower() == vault
            assert list(map(raw, event["topics"][1:])) == [intent, key, terms[:32]]
            data = raw(event["data"])
            assert data[:64] == payout + word(delivery)
            assert data[96:] == word(filled)
            export = prefix + b"".join(map(raw, event["topics"])) + data
            assert len(export) == 852 and (fixture is None or export == fixture)
            state, scope = witness(b, word(2))
            assert word(scope) == terms[32:64]
            assert int(fr["logs"][0]["topics"][1], 16) == position
            assert int(cr["logs"][-1]["topics"][1], 16) == position + 1
            assert int(cr["logs"][-1]["data"], 16) == published
            if atomic:
                tag = b"DRGFEV05"
                tail = [number(fi), fp, siblings]
            elif legacy:
                assert len(fp) == len(cp) == 2 and fp[0] == cp[0]
                tag = b"DRGFEV02" if position else b"DRGFEV01"
                tail = [*fp, cp[1], *([siblings] if position else [])]
            else:
                tag = b"DRGFEV04" if delayed else b"DRGFEV03"
                tail = [*([fill_header] if delayed else []), number(fi), fp, number(ci), cp, siblings]
            bundle = rlp([tag, prefix, h, *state, *tail])
            (out / "order.bin").write_bytes(export)
            (out / "pin.bin").write_bytes(pin)
            (out / "fill.bin").write_bytes(bundle)
            print(tag.decode(), "fill", fill_block["hash"], fi, "publication", b["hash"], ci,
                  "gas", [int(r["gasUsed"], 16) for r in ((fr,) if atomic else (fr, cr))], "bytes", len(bundle))

            # Capture the control before advancing beyond publication.
            with fork(rpc):
                empty_case("already-filled", max(expiry, published) + 1, 1)
            retain("fill")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--position", type=int, default=0)
    parser.add_argument("--anvil-port", type=int, help="Use the initialized local evm-check harness")
    parser.add_argument("--order", type=Path, help="596-byte funded order from the browser")
    parser.add_argument("--payout", help="Solver's 32-byte Solana payout account, hex")
    parser.add_argument("--delivery", type=int, help="Wei to pay (default minimum + 1)")
    parser.add_argument("--publish-each", action="store_true", help="Publish every prior deposit to exercise a populated storage trie")
    parser.add_argument("--before", type=int, default=2, help="Transfers before the fill")
    parser.add_argument("--between", type=int, default=1, help="Transfers before publication (after both calls if atomic)")
    parser.add_argument("--atomic", action="store_true", help="Fill and publish in one solver transaction")
    parser.add_argument("--delayed", action="store_true", help="Publish in the next block")
    parser.add_argument("--history-transfers", action="store_true", help="Mine an unrelated transfer in every descendant")
    parser.add_argument("--history-links", type=int, default=0, help="Retain a later checkpoint on each local branch")
    parser.add_argument("--legacy", action="store_true", help="Replay DRGFEV01/02 fixture layout")
    generate(**vars(parser.parse_args()))
