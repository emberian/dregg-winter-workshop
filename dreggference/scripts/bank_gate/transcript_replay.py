"""Replay a public Rust verifier call record on a private Osaka Anvil."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from row_effects import compile_control, local_osaka, sig, transaction_sender, word


def keccak(data):
    out = subprocess.check_output(["cast", "keccak", "0x" + data.hex()], text=True)
    return bytes.fromhex(out.strip()[2:])


def fixture():
    """Exercise refill, partial squeeze, absorption, alignment and pending data."""
    calls = bytearray()
    chain = bytes(64)
    pending = bytearray()
    consumed = 0
    drawing = False

    def frame(op):
        return bytes([4, op, consumed]) + b"DRGF1" + chain + pending

    def close(op):
        nonlocal chain, consumed
        preimage = frame(op)
        chain = keccak(preimage) + keccak(b"\x05" + preimage[1:])
        pending.clear()
        consumed = 0

    def absorb(data):
        nonlocal drawing
        for at in range(0, len(data), 8):
            item = data[at : at + 8]
            assert len(item) == 8
            calls.extend(b"\x00" + item)
            pending.extend(item)
            drawing = False

    def draw(n):
        nonlocal consumed, drawing
        for _ in range(n):
            if not drawing or consumed == 8:
                close(0)
            calls.extend(b"\x01" + chain[consumed * 8 : consumed * 8 + 8])
            consumed += 1
            drawing = True

    def align():
        nonlocal drawing
        calls.extend(b"\x02" + bytes(8))
        if drawing or pending:
            close(1)
        drawing = False

    absorb(b"dsig/w1\x00" + (3).to_bytes(8, "little") + b"row" + bytes(5))
    draw(9)
    absorb(bytes(range(144)))
    draw(5)
    align()
    align()
    draw(8)
    align()
    absorb(bytes(range(64)))
    return bytes(calls), keccak(frame(0))


def exercise(tape, expected=None, check_mutations=False):
    code = compile_control(
        (HERE / "TranscriptReplay.sol").read_text(), "TranscriptReplay"
    )
    selector = sig("replay(bytes)")

    def calldata(data):
        return selector + word(32) + word(len(data)) + data + bytes(-len(data) % 32)

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        address = send(code)["contractAddress"]
        raw = calldata(tape)
        result = rpc("eth_call", {"to": address, "data": "0x" + raw.hex()}, "latest")
        if expected is not None:
            assert bytes.fromhex(result[2:]) == expected
        gas = int(send(raw, address)["gasUsed"], 16)
        if check_mutations:
            for first in (0, 3 * 9 + 1, 3 * 9):
                modified = bytearray(tape)
                modified[first] ^= 128
                send(calldata(modified), address, success=False)
            send(calldata(tape[:-1]), address, success=False)
        print(
            f"Osaka transcript replay {len(tape) // 9} calls {gas} gas final frame {result}"
        )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        tape, expected = fixture()
        exercise(tape, expected, check_mutations=True)
    elif len(sys.argv) in (2, 3):
        expected = (
            bytes.fromhex(sys.argv[2].removeprefix("0x"))
            if len(sys.argv) == 3
            else None
        )
        exercise(Path(sys.argv[1]).read_bytes(), expected)
    else:
        raise SystemExit(
            "usage: transcript_replay.py [TAPE [EXPECTED_FINAL_FRAME_HASH]]"
        )
