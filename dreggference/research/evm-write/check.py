"""Check an emitted native fill against fresh Osaka executions and Lean."""

import subprocess
import sys
from difflib import unified_diff
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

from lift import lift, run
from render import render, vector

HERE = Path(__file__).resolve().parent
DREGG = HERE.parents[1]
sys.path.insert(0, str(DREGG / "scripts"))
from row_effects import VAULT, local_osaka, sig, transaction_sender, word
from solana_fill_evidence import ORDER, fork, prefill, raw, target_call


def uint(data):
    return int.from_bytes(data, "big")


def check(rpc):
    @cache
    def keccak(data):
        return int(rpc("web3_sha3", "0x" + data.hex()), 16)

    f = ORDER.read_bytes()
    terms, payout = f[220:596], f[724:756]
    assert len(f) == 852 and terms[144:176] == terms[256:288] == bytes(32)
    scope = terms[32:64]
    expiry, minimum = uint(terms[288:296]), uint(terms[176:192])
    intent = word(keccak(b"DRGXC/TERMS/v1" + terms))
    key = word(keccak(b"DRGXC/FILLKEY/v1" + intent + scope))
    assert intent + key == f[628:692]
    replay = keccak(key + word(103))
    debt = keccak(word(0) + word(102))
    salt = word(keccak(b"DRGCOREC/EVM/PSALT/v1" + key + terms[64:96] + scope))[:24]

    def note(paid):
        return word(keccak(b"DRGPN5K" + word(0) + paid.to_bytes(16, "big") + terms[192:224] + word(0) + salt))

    rpc("anvil_setTime", (expiry - 10000) * 1000)
    send = transaction_sender(rpc)
    vault = send(VAULT.read_bytes())["contractAddress"]
    assert vault == "0x" + f[104:124].hex()
    send(
        sig("initialize(bytes32,address,address,bytes32,bytes32,uint64)")
        + f[124:156]
        + b"".join(map(word, [456, 789, 1, 2, 3600])),
        vault,
    )
    code = VAULT.with_name("DreggFiVault.bin").read_bytes()
    assert raw(rpc("eth_getCode", vault, "latest")) == code
    print(f"vault {len(code)} bytes, keccak256 {keccak(code):#066x}")
    solver = transaction_sender(rpc, 1)
    sender = rpc("eth_accounts")[1]

    def get(k):
        return int(rpc("eth_getStorageAt", vault, hex(k), "latest"), 16)

    views = [
        (sig("targetChainFilled(bytes32)") + key, replay),
        (sig("vaultLiability(bytes32)") + word(0), debt),
        (sig("nextLeafIndex()"), 8),
    ]

    def balance():
        return int(rpc("eth_getBalance", vault, "latest"), 16)

    def set_slot(k, v):
        rpc("anvil_setStorageAt", vault, "0x" + word(k).hex(), "0x" + word(v).hex())
        assert get(k) == v

    assert get(0) == 1 and get(2) == uint(scope)
    state = {0: 1, 2: uint(scope), 8: "pos", replay: "replay", debt: "debt"}
    state.update((slot, f"s{slot}") for slot in range(30, 78))
    tree = lift(code, target_call(terms, bytes(32), 0), {452: "declared", 484: "payout"}, state, keccak)
    names = {
        "replaySlot": replay,
        "debtSlot": debt,
        "intent": uint(intent),
        "key": uint(key),
        "origin": uint(terms[:32]),
        "inserted": keccak(b"NoteInserted(uint32,bytes32)"),
        "filled": uint(f[596:628]),
    }
    generated = render(tree, names, b"DRGPN5K" + word(0), terms[192:224] + word(0) + salt)
    src = (HERE / "Fill.lean").read_text()
    expected = src.split("-- BEGIN GENERATED\n")[1].split("\n-- END GENERATED")[0]
    if generated != expected:
        diff = unified_diff(
            expected.splitlines(), generated.splitlines(), "Fill.lean", "recovered", lineterm=""
        )
        raise ValueError("residual changed\n" + "\n".join(diff))
    print("Lean extraction matched 10 guards, 17 carry depths, journals, logs and outputs")
    vectors = []
    default_payout = uint(payout)

    def exercise(
        label, error=None, *, now=expiry - 100, declared=99, paid=100, recipient=default_payout, attempted=0
    ):
        calldata = target_call(terms, word(recipient), declared)
        inputs = {
            "now": now,
            "declared": declared,
            "paid": paid,
            "payout": recipient,
            "replay": get(replay),
            "debt": get(debt),
            "pos": get(8),
        }
        for level in range(16):
            if (inputs["pos"] >> (2 * level)) & 3 != 3:
                break
            for k in range(30 + 3 * level, 33 + 3 * level):
                inputs[f"s{k}"] = get(k)
        leaf, writes, logs, output = run(tree, inputs, keccak)
        assert leaf.returned == (error is None)
        quad = []
        if error:
            cm = word(0)
            assert output[:4] == sig(error) and not logs
            assert len(writes) == attempted
        else:
            cm = note(paid)
            node = uint(cm)
            for level in range(16):
                base = 30 + 3 * level
                if f"s{base}" not in inputs:
                    break
                siblings = b"".join(word(inputs[f"s{k}"]) for k in range(base, base + 3))
                parent = keccak(b"DRGQN5K" + siblings + word(node))
                quad.append(((base, node), parent))
                node = parent
            assert writes[2] == (30 + 3 * len(quad) + ((inputs["pos"] >> (2 * len(quad))) & 3), node)
            assert output == intent + key + cm
            assert writes[:2] == [(replay, 1), (debt, inputs["debt"] + paid)]
            assert len(writes) == 4 and writes[-1] == (8, get(8) + 1)
            assert logs[0][0][1:] == [get(8), uint(cm)]
            assert logs[1][0][1:] == [uint(intent), uint(key), uint(terms[:32])]
            assert logs[1][1] == word(recipient) + word(paid) + cm + word(now)

        # Trace the same prestate and timestamp used by the mined transaction.
        tx = {"from": sender, "to": vault, "value": hex(paid), "data": "0x" + calldata.hex()}
        trace = rpc(
            "debug_traceCall", tx, "latest", {"disableStorage": True, "blockOverrides": {"time": hex(now)}}
        )
        steps = trace["structLogs"]
        assert all(s["depth"] == 1 for s in steps)
        assert [s["pc"] for s in steps] == leaf.pcs
        stores = [(int(s["stack"][-1], 16), int(s["stack"][-2], 16)) for s in steps if s["op"] == "SSTORE"]
        assert stores == writes
        assert raw(trace["returnValue"]) == output and trace["failed"] != leaf.returned
        if paid >= 1 << 128:
            # Anvil's transaction pool refuses this synthetic value. The frame
            # itself is reachable through debug_traceCall with a balance override.
            print(f"{label:24} {len(steps):4} steps  REVERT (call only)")
            return
        before = {k: get(k) for k in {8, 9, 27, 30, replay, debt} | dict(writes).keys()}
        bal = balance()
        rpc("evm_setNextBlockTimestamp", now)
        receipt = solver(calldata, vault, leaf.returned, value=paid)
        block = rpc("eth_getBlockByNumber", receipt["blockNumber"], False)
        assert int(block["timestamp"], 16) == now
        mined = rpc("debug_traceTransaction", receipt["transactionHash"])
        assert raw(mined["returnValue"]) == output and mined["failed"] != leaf.returned
        assert all(e["address"] == vault for e in receipt["logs"])
        events = [([int(t, 16) for t in e["topics"]], raw(e["data"])) for e in receipt["logs"]]
        assert events == logs
        vectors.append(
            vector(
                inputs, quad, uint(cm), stores, events, raw(mined["returnValue"]), receipt["status"] == "0x1"
            )
        )
        assert balance() == bal + (paid if leaf.returned else 0)
        after = before | dict(writes) if leaf.returned else before
        assert {k: get(k) for k in before} == after
        for query, slot in views:
            value = rpc("eth_call", {"to": vault, "data": "0x" + query.hex()}, "latest")
            assert int(value, 16) == after[slot]
        print(f"{label:24} {len(steps):4} steps  {len(writes)} SSTORE  {steps[-1]['op']}")

    short = "ShortfallBuyDelivered(uint128,uint128)"
    invalid = "InvalidTerms()"
    amount = "InvalidFillAmount()"
    cap = 1 << 128
    cases = [
        ("declared dirty padding", invalid, {"declared": cap}),
        ("zero payout", invalid, {"recipient": 0}),
        ("expiry+1", "OrderExpired()", {"now": expiry + 1}),
        ("below order minimum", short, {"declared": minimum - 1}),
        ("below declaration", short, {"paid": 98}),
        ("expiry inclusive", None, {"now": expiry, "declared": minimum, "paid": minimum}),
        ("surplus, full payout", None, {"paid": 101, "recipient": 2**256 - 1}),
    ]
    for label, error, args in cases:
        with fork(rpc):
            exercise(label, error, **args)
    with fork(rpc):
        rpc("anvil_setBalance", sender, hex(2 * cap))
        exercise("oversize payment", amount, paid=cap)
    with fork(rpc):
        set_slot(debt, cap - 100)
        exercise("liability overflow", amount, attempted=1)
    with fork(rpc):
        set_slot(debt, cap - 101)
        exercise("max liability")
    with fork(rpc):
        set_slot(8, 1 << 32)
        exercise("pool full", "PoolFull()", attempted=2)
    for levels in range(1, 17):
        if levels != 2:
            with fork(rpc):
                # Vary the destination digit, including the last leaf.
                digit = levels % 3 if levels != 16 else 0
                set_slot(8, (digit + 1) * 4**levels - 1)
                exercise(f"carry {levels:2} levels")
    with fork(rpc):
        prefill(rpc, send, vault, 15, False)
        exercise("carry two levels")
    exercise("fixture", now=uint(f[-32:]))
    exercise("replay, new payout", "IntentAlreadyFilled()", recipient=1, now=uint(f[-32:]) + 1)

    return src, vectors


def lean_test(src, vectors):
    test = (
        """
open Dreggference.Evm.Fill

def agrees (x : Inputs) (cm : Nat) (quads : List ((Nat × Nat) × Nat)) (expected : Frame) : Bool :=
  let h : Hashes := ⟨fun paid => if paid == x.paid then cm else 0,
    fun base node => (quads.lookup (base, node)).getD 0⟩
  let optimized := if admissible x then some (success x h) else none
  extracted x h == expected && optimized == expected.commit

#guard [
"""
        + ",\n".join(vectors)
        + "\n].all id\n"
    )
    with TemporaryDirectory() as root:
        path = Path(root) / "FillChecks.lean"
        path.write_text(src + test)
        subprocess.run(["lean", "-j1", path], cwd=DREGG / "lean", check=True, timeout=60)
    print(f"Lean optimization checked, both formulations agreed on {len(vectors)} Osaka transactions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    with local_osaka() as rpc:
        source, cases = check(rpc)
    lean_test(source, cases)
