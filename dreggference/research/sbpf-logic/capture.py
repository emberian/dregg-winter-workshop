"""Check or recover the exact VM-addressed slices from the pinned row-verifier ELF."""
import hashlib
from pathlib import Path
import struct
import sys

PIN = "a656e8a27d8fd93494379e970c3b651f0453a2f2e73c0dfe491caebc378b8cd2"
TEXT = 0x100000000
SLICES = {
    "clock_id": (0xb88, 32),
    "marker_seed": (0x1270, 8),
    "marker_guard": (TEXT + 0xcd100, 0xcd2c0 - 0xcd100),
    "prepare": (TEXT + 0xd24c8, 0xd29a8 - 0xd24c8),
    "body": (TEXT + 0xd29a8, 0xd2c30 - 0xd29a8),
    "publish": (TEXT + 0xd2c30, 0xd2cc8 - 0xd2c30),
    "accepts": (TEXT + 0x105d20, 0x178),
    "encode": (TEXT + 0x105e98, 0xf8),
    "memcpy": (TEXT + 0x167210, 32),
}
HERE = Path(__file__).resolve().parent


def capture(elf):
    if hashlib.sha256(elf).hexdigest() != PIN:
        raise ValueError("expected " + PIN)
    if struct.unpack_from("<I", elf, 48)[0] != 3:
        raise ValueError("expected sBPF v3")
    phoff = struct.unpack_from("<Q", elf, 32)[0]
    size, n = struct.unpack_from("<HH", elf, 54)
    regions = {}
    for i in range(n):
        kind, flags, offset, va, _, count = struct.unpack_from("<IIQQQQ", elf, phoff + i * size)
        if kind == 1:
            regions[va, flags] = elf[offset:offset + count]
    for name, (va, count) in SLICES.items():
        base, flags = (TEXT, 1) if va >= TEXT else (0, 4)
        code = regions[base, flags][va - base:va - base + count]
        if len(code) != count:
            raise ValueError(name)
        yield f"{name} {va:#x} {count}\n"
        for pos in range(0, count, 32):
            yield code[pos:pos + 32].hex() + "\n"


def fixtures():
    lines = iter((HERE / "slices.hex").read_text().splitlines())
    result = {}
    for name, (va, count) in SLICES.items():
        if next(lines) != f"{name} {va:#x} {count}":
            raise ValueError(name)
        data = bytes.fromhex("".join(next(lines) for _ in range(0, count, 32)))
        if len(data) != count:
            raise ValueError(name)
        result[name] = data
    if next(lines, None) is not None:
        raise ValueError("trailing data")
    return result


if __name__ == "__main__":
    data = sys.stdin.buffer.read() if sys.argv[1] == "-" else Path(sys.argv[1]).read_bytes()
    sys.stdout.writelines(capture(data))
