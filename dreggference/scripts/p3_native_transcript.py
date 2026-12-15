"""Emit the address-specialized Lean P3NativeTranscript from warm imports.

Run the rate-5 and rate-8 transcript on public recorded claims and compare
all challenge and query bytes with the host. Optional historical Yul
creation bytes are differential controls only. All RPCs use a fresh
loopback Osaka Anvil. The fixture directories come from p3_native_pcs.py.
"""

import argparse
from pathlib import Path

from p3_native_jaune import compile_programs
from p3_native_pcs import WIRE, payload, replay
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender, word


def emit_all(ring, rates=(5, 8)):
    addr = int(ring, 16) if isinstance(ring, str) else ring
    rates = list(rates)
    if not 0 < addr < 2**160 or not rates or not all(k in PROFILES for k in rates):
        raise ValueError("invalid transcript configuration")
    specs = {f"rate{r}": f"P3NativeTranscript.prog {r} {addr}" for r in rates}
    programs = compile_programs(["P3NativeTranscript"], specs)
    return {r: programs[f"rate{r}"][0] for r in rates}


def emit(rate, ring):
    return emit_all(ring, (rate,))[rate]


def boundaries():
    # Exercise both sides of every wire boundary, including the split
    # between the 17 high coordinates and the six sent to the ring.
    yield from (439, 440)
    start = 0
    for _, size in WIRE:
        yield start
        start += size
        yield start - 1


def check(fixtures, ring_init, controls=None):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        ring = send(ring_init.read_bytes())["contractAddress"]
        calls = []

        def digest(data):
            return bytes.fromhex(rpc("web3_sha3", "0x" + data.hex())[2:])

        def view(address, data):
            call = {"to": address, "data": "0x" + data.hex()}
            return bytes.fromhex(rpc("eth_call", call, "latest")[2:])

        for rate, init in emit_all(ring, fixtures).items():
            profile = PROFILES[rate]
            fixture = fixtures[rate]
            data = payload(fixture)
            expected = (fixture / "draws.bin").read_bytes()
            trace = bytearray()
            assert replay(data, digest, trace, profile) == expected
            assert trace == (fixture / "trace.bin").read_bytes()
            target = send(init)["contractAddress"]
            calls.append((target, data))
            targets = [target]
            if controls:
                suffix = "" if rate == 5 else "-r8"
                old = (controls / f"native-transcript{suffix}.bin").read_bytes()
                targets.append(send(old + word(int(ring, 16)))["contractAddress"])
            for address in targets:
                assert view(address, data) == expected, (rate, address)
            for i in boundaries():
                changed = bytearray(data)
                changed[i] ^= 1
                draws = replay(changed, digest, profile=profile)
                assert draws != expected, (rate, i)
                for address in targets:
                    assert view(address, changed) == draws, (rate, address, i)
            send(data[:-1], target, False)
            send(data + b"\0", target, False)
            send(data, target, False, value=1)
            gas = int(send(data, target)["gasUsed"], 16)
            print(f"rate {rate}, {len(expected)} draw bytes, {gas} gas", flush=True)

        # Replace the ring on this disposable chain. Short/long successful
        # returns and a revert carrying exactly 1536 bytes must all fail.
        for code in ("0x", "0x6105ff5ff3", "0x6106015ff3", "0x6106005ffd"):
            rpc("anvil_setCode", ring, code)
            for target, data in calls:
                send(data, target, False)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixture5", type=Path)
    cli.add_argument("fixture8", type=Path)
    cli.add_argument("--ring-init", required=True, type=Path)
    cli.add_argument("--controls", type=Path, help="historical creation code directory")
    args = cli.parse_args()
    if not __debug__:
        cli.error("tests require assertions")
    check({5: args.fixture5, 8: args.fixture8}, args.ring_init, args.controls)
