"""Emit the address-specialized Lean P3NativeTranscript from warm imports.

Run the rate-5 and rate-8 transcript on public recorded claims and compare
all challenge and query bytes with the host. Optional historical Yul
creation bytes are differential controls only. All RPCs use a fresh
loopback Osaka Anvil. The fixture directories come from p3_native_pcs.py.
"""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from p3_profile import PROFILES
from p3_native_pcs import WIRE, payload, replay
from row_effects import local_osaka, transaction_sender, word

LEAN = Path(__file__).resolve().parents[1] / "lean"
MODULE = LEAN / "Dreggference/Evm/P3NativeTranscript.lean"


@contextmanager
def lean_slot(timeout=180):
    slot = Path("/tmp/dww-jaune-slot")
    deadline = time.monotonic() + timeout
    while True:
        try:
            slot.mkdir()
            break
        except FileExistsError:
            if time.monotonic() >= deadline:
                raise TimeoutError("Lean emission slot busy")
            time.sleep(1)
    try:
        yield
    finally:
        slot.rmdir()


def emit_all(ring, rates=(5, 8)):
    addr = int(ring, 16) if isinstance(ring, str) else ring
    rates = list(rates)
    if not 0 < addr < 2**160 or not rates or not all(k in PROFILES for k in rates):
        raise ValueError("invalid transcript configuration")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        script = root / "Transcript.lean"
        script.write_text(
            MODULE.read_text()
            + f"""
open Dreggference.Evm EvmDsl
def main (args : List String) : IO Unit := do
  let out := args.head!
  for rate in ({rates} : List Nat) do
    let p := P3NativeTranscript.prog rate {addr}
    let code ← match p.compile with
      | .ok data => pure data
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode code | throw (IO.userError "bad creation code")
    IO.println s!"rate {{rate}}, runtime {{code.size}}, stack {{progMaxStackDepth p}}"
    IO.FS.writeBinFile s!"{{out}}/transcript-{{rate}}.bin" init
"""
        )
        with lean_slot():
            subprocess.run(
                ["lake", "env", "lean", "-j1", "-s65536", "--run", script, root],
                cwd=LEAN,
                env=dict(os.environ, DSIG_THREADS="2", LEAN_NUM_THREADS="1"),
                check=True,
                timeout=150,
            )
        return {r: (root / f"transcript-{r}.bin").read_bytes() for r in rates}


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
            call = dict(to=address, data="0x" + data.hex())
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
