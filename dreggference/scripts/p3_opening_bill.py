"""Meter the current folded Lean PCS on public DirectP3Lab browser exports.

One warm Lean invocation, one disposable loopback Osaka chain. Each fixture
is export{5,8}/{transfer,withdraw}/{program,public,proof}.bin. The host
reconstructs the opening statement. AIR and vault logic are outside the bill.
"""

import argparse
import json
from itertools import pairwise
from pathlib import Path

import p3_fold
import p3_native_ring
import p3_ring
from p3_native_air import HEAD
from p3_native_decision import KERNELS, ORDER
from p3_native_hiding import data
from p3_native_jaune import compile_programs
from p3_native_trace import Plan
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender, word


def programs(rpc):
    """Predict the fresh chain's CREATE links and emit both profiles together."""
    sender = rpc("eth_accounts")[0]
    assert int(rpc("eth_getTransactionCount", sender, "latest"), 16) == 0
    specs, addresses = {}, {}

    def add(name, expr):
        nonce = len(specs)
        # RLP([sender, nonce]) has a fixed 22-byte payload for this range.
        assert nonce < 128 and name not in specs
        encoded = "0xd694" + sender[2:] + f"{nonce or 128:02x}"
        addresses[name] = int(rpc("web3_sha3", encoded)[-40:], 16)
        specs[name] = expr

    add("ring", "P3NativeRing.prog true")
    for rate, profile in PROFILES.items():
        params = (profile.depths[0], *profile.counts)
        add(f"transcript{rate}", f"P3NativeTranscript.prog {rate} {addresses['ring']}")
        add(f"merkle{rate}", "P3Merkle.scheduled " + " ".join(map(str, params)))
        add(f"fold{rate}", f"P3NativeFold.prog {rate}")
        add(f"constraints{rate}", f"P3NativeConstraints.prog {rate}")
        links = [addresses[k if k == "ring" else f"{k}{rate}"] for k in KERNELS]
        expr = "P3NativePCS.prog ⟨true, " + ", ".join(map(str, (*params, *links))) + "⟩"
        add(f"meter{rate}", expr + " true")
        add(f"decision{rate}", expr + " false")
    sources = [
        "P3Wide",
        "P3NativeRing",
        "P3NativeTranscript",
        "P3Merkle",
        "P3NativeFold",
        "P3NativeConstraints",
        "P3NativePCS",
    ]
    return addresses, compile_programs(sources, specs)


def packet(path, plan, profile):
    proof = (path / "proof.bin").read_bytes()
    tape = data(path, plan, profile.rate, folded=True)
    # Host tape is u, gamma, eta, v (adjacent-bit first), rate, WHIR draws.
    point = b"".join(tape[i : i + 24] for i in reversed(range(576, 1128, 24)))
    draws = tape[1132:]
    assert len(point) == 552 and len(draws) == profile.draws
    return proof[:32] + point + proof[HEAD - 24 :], draws


def fields(buf):
    assert len(buf) % 24 == 0
    return [int.from_bytes(buf[i : i + 24], "little") for i in range(0, len(buf), 24)]


def closure(wire, draws):
    """Evaluate the 192 embeddings directly, without using the folded advice."""
    low, tensor = wire[440:584], wire[608:2144]
    assert p3_native_ring.read_tensor(tensor, low) == wire[584:608]

    r = fields(draws[:768])
    terms = p3_ring.orbit(fields(wire[32:440]))
    args = r[:8] + [r[i] for i in reversed(p3_ring.FOLD)]
    weight = p3_ring.evaluate(terms, 0, 192, args)
    weights = p3_ring.low_table(r[2:8])
    total = 0
    for j, z in enumerate(p3_ring.low_table(r[:2])[:3]):
        part = 0
        for i, w in enumerate(weights):
            start = j * 512 + i * 8
            part ^= p3_fold.mul(w, int.from_bytes(tensor[start : start + 8], "little"))
        total ^= p3_fold.mul(z, part)
    return total.to_bytes(24, "little") + weight.to_bytes(24, "little")


def terminal(wire, draws, ring, rows, profile):
    """Re-evaluate the terminal using unpaired Poly192 folds in Python."""
    mul = p3_fold.mul

    r = fields(draws[:768])
    coins = [r[i] for i in p3_ring.FOLD]
    answers = [wire[p : p + 24] for p in (2144, 2392, 2640)]
    rounds = [wire[p : p + 192] for p in (2168, 2416, 2664)] + [wire[3624:3864]]
    poly = wire[2856:3624]
    readings = p3_fold.readings(rows, profile)
    total, weight = fields(ring)
    # The first claim uses exponent one. Later rounds carry the old
    # claim at exponent zero, then OOD, then new evaluations in draw order.
    for stage in range(4):
        if stage < 3:
            z, alpha = r[9 + stage * 6 : 11 + stage * 6]
            eq = 1
            for t in coins:
                eq = mul(eq, 1 ^ z ^ t)
                z = mul(z, z)
            (value,) = fields(answers[stage])
            if stage == 0:
                total, weight = value ^ mul(alpha, total), eq ^ mul(alpha, weight)
            else:
                power = alpha
                total ^= mul(power, value)
                weight ^= mul(power, eq)
                for _ in range(profile.counts[stage - 1]):
                    y, point = next(readings)
                    selector = 1
                    for t, x in zip(coins, reversed(point), strict=True):
                        selector = mul(selector, 1 ^ mul(t, 1 ^ x))
                    power = mul(power, alpha)
                    total ^= mul(power, y)
                    weight ^= mul(power, selector)
        pairs = iter(fields(rounds[stage]))
        for zero, top in zip(pairs, pairs, strict=True):
            t = coins.pop(0)
            total = zero ^ mul(t, total ^ top ^ mul(t, top))
    assert not coins
    # STIR evaluates monomials on the Cantor coordinates. The terminal
    # polynomial is also evaluated as a multilinear table on the last coins.
    for y, point in readings:
        values = fields(poly)
        for x in reversed(point):
            values = [
                a ^ mul(x, b) for a, b in zip(values[::2], values[1::2], strict=True)
            ]
        assert values == [y]
    assert total == mul(weight, p3_fold.fold(fields(poly), r[27:32]))
    return (
        draws[:768]
        + ring
        + b"".join(answers + rounds)
        + poly
        + p3_fold.reference(rows, profile)
    )


ROWS = 3864 + p3_ring.ADVICE


def authenticate(wire, draws, profile, digest):
    """Rebuild all three roots in sorted frontier order."""
    row, index, sibling = ROWS, 768, ROWS + sum(profile.rows)
    frames = bytearray()
    for root, width, (count, depth) in zip(
        (0, 2360, 2608), (128, 384, 384), profile.queries, strict=True
    ):
        cap = wire[root : root + 32]
        frames.extend(
            cap + wire[row : row + count * width] + draws[index : index + 4 * count]
        )
        frontier = {}
        for _ in range(count):
            i = int.from_bytes(draws[index : index + 4], "big")
            assert i < 1 << depth
            leaf = digest(wire[row : row + width])
            if i in frontier:
                assert frontier[i] == leaf
            frontier[i] = leaf
            index += 4
            row += width
        for _ in range(depth):
            parents = {}
            for j in sorted({i // 2 for i in frontier}):
                children = bytearray()
                for i in (2 * j, 2 * j + 1):
                    if i in frontier:
                        children.extend(frontier[i])
                    else:
                        children.extend(wire[sibling : sibling + 32])
                        sibling += 32
                parents[j] = digest(children)
            frontier = parents
        assert frontier == {0: cap}
    assert sibling == len(wire) and row == ROWS + sum(profile.rows)
    return bytes(frames) + wire[row:]


def check_trace(trace, targets, wire, draws, profile, digest):
    calls = trace["calls"]
    ring = closure(wire, draws)
    rows = draws + wire[ROWS : ROWS + sum(profile.rows)]
    final = terminal(wire, draws, ring, rows, profile)
    frames = [
        (wire[:584] + wire[608:3864], draws),
        (
            wire[584:608]
            + wire[32:584]
            + wire[608:2144]
            + draws[:768]
            + wire[3864:ROWS],
            ring,
        ),
        (authenticate(wire, draws, profile, digest), word(1)),
        (rows, final[2472:]),
        (final, word(1)),
    ]

    def check(call, name, inp, out):
        assert call["to"].lower() == targets[name].lower()
        assert call["type"] == "STATICCALL" and "error" not in call
        assert bytes.fromhex(call["input"][2:]) == inp, name
        assert bytes.fromhex(call["output"][2:]) == out, name

    for call, name, (inp, out) in zip(calls, ORDER, frames, strict=True):
        check(call, name, inp, out)
    (low,) = calls[0]["calls"]
    check(low, "ring", wire[440:584], p3_native_ring.low_weights(wire[440:584]))
    return int(low["gasUsed"], 16)


def run(root):
    plan = Plan().encode()
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        addresses, code = programs(rpc)
        deployed = {}
        for name, (init, runtime) in code.items():
            target = send(init)["contractAddress"]
            assert int(target, 16) == addresses[name]
            assert rpc("eth_getCode", target, "latest") == "0x" + runtime.hex()
            deployed[name] = target

        def digest(buf):
            return bytes.fromhex(rpc("web3_sha3", "0x" + buf.hex())[2:])

        for rate, profile in PROFILES.items():
            names = (*KERNELS, "decision", "meter")
            targets = {k: deployed[k if k == "ring" else f"{k}{rate}"] for k in names}
            for leg in ("transfer", "withdraw"):
                path = root / f"export{rate}" / leg
                wire, draws = packet(path, plan, profile)
                msg = {
                    "to": targets["meter"],
                    "data": "0x" + wire.hex(),
                    "gas": hex(2**24),
                }
                marks = bytes.fromhex(rpc("eth_call", msg, "latest")[2:])
                assert len(marks) == 192
                vals = [
                    int.from_bytes(marks[i : i + 32], "big") for i in range(0, 192, 32)
                ]
                stages = dict(
                    zip(ORDER, (a - b for a, b in pairwise(vals)), strict=True)
                )
                receipt = send(wire, targets["decision"])
                gas = int(receipt["gasUsed"], 16)
                tokens = 4 * len(wire) - 3 * wire.count(0)
                floor, intrinsic = 21000 + 10 * tokens, 21000 + 4 * tokens
                assert floor < gas <= 2**24
                trace = rpc(
                    "debug_traceTransaction",
                    receipt["transactionHash"],
                    {"tracer": "callTracer"},
                )
                assert bytes.fromhex(trace["output"][2:]) == word(1)
                low = check_trace(trace, targets, wire, draws, profile, digest)
                child = {
                    name: int(call["gasUsed"], 16)
                    for name, call in zip(ORDER, trace["calls"], strict=True)
                }
                assert all(stages[k] >= child[k] for k in ORDER)
                delta = gas - intrinsic - sum(stages.values())
                assert abs(delta) < 500
                for offset in (584, 3864, ROWS, len(wire) - 1):
                    bad = bytearray(wire)
                    bad[offset] ^= 1
                    failed = send(bad, targets["decision"], False)
                    assert int(failed["gasUsed"], 16) < 2**24
                print(
                    json.dumps(
                        {
                            "rate": rate,
                            "leg": leg,
                            "openingBytes": len(wire),
                            "wireHash": digest(wire).hex(),
                            "floor": floor,
                            "intrinsic": intrinsic,
                            "gas": gas,
                            "execution": gas - intrinsic,
                            "stages": stages,
                            "delta": delta,
                            "child": child,
                            "nestedWeights": low,
                        }
                    ),
                    flush=True,
                )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    if not __debug__:
        cli.error("replay requires assertions")
    run(cli.parse_args().root)
