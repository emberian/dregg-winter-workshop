"""Public ring advice for the Exit1 point, tensor and WHIR transcript draws."""

from p3_native_ring import fold_advice

HIGH = 15
POINT = 24 * (HIGH + 6)
DRAW_COUNT = 30
FOLD = (*range(11, 15), *range(17, 20), *range(22, 30))
DIRECT = 24 + POINT + 1536 + 24 * DRAW_COUNT
DOMAIN = b"P3Ring/exit1/v01"


def advice(raw: bytes) -> bytes:
    """Return the initial weight and six 25-element Newton messages."""
    if len(raw) != DIRECT:
        raise ValueError(f"expected {DIRECT} canonical ring input bytes")
    return fold_advice(raw, HIGH, FOLD, DOMAIN)


def recording_draws(trace: bytes) -> bytes:
    """Recover the Exit1 draw frame from the pinned native replay recording.

    This is prover-side preparation. The EVM derives its own transcript.
    """
    from struct import pack
    from p3_transcript import strata

    lengths = (
        4157, 32, 32, 32, 32, 32, 32, 200, 672,
        200, 80, 80, 80, 64, 56, 32, 32, 32, 32, 32, 32, 32,
        200, 80, 80, 64, 56, 32, 32, 32, 32, 32, 32,
        200, 80, 80, 800, 32, 32, 32, 32,
        200, 80, 80, 80, 80,
    )
    digests = []
    offset = 0
    for size in lengths:
        end = offset + 4 + size
        if len(trace) < end + 32 or trace[offset : offset + 4] != size.to_bytes(4, "little"):
            raise ValueError("wrong Exit1 transcript recording")
        digests.append(trace[end : end + 32][::-1])
        offset = end + 32
    if offset != len(trace):
        raise ValueError("trailing transcript recording")
    draws = bytearray(b"".join(digests[:7])[:9 * 24])
    for i in range(7, 14):
        draws.extend(digests[i][:24])
    draws.extend(b"".join(digests[14:22])[27 * 8 : 27 * 8 + 24])
    for i in range(22, 26):
        draws.extend(digests[i][:24])
    draws.extend(b"".join(digests[26:33])[22 * 8 : 22 * 8 + 24])
    for i in (33, 34, 35, 41, 42, 43, 44, 45):
        draws.extend(digests[i][:24])
    if len(draws) != DRAW_COUNT * 24:
        raise ValueError("wrong Exit1 challenge count")

    for count, depth, start, end in ((27, 19, 14, 22), (22, 18, 26, 33), (18, 17, 36, 41)):
        stream = b"".join(digests[start:end])
        offset = 0
        for group, bits in strata(count, depth):
            for j in range(group):
                sample = int.from_bytes(stream[offset : offset + 8], "little")
                draws.extend(pack(">I", (j << bits) | (sample & ((1 << bits) - 1))))
                offset += 8
    return bytes(draws)


def from_packet(path):
    """Return 988 transcript bytes and 3,624 ring advice bytes."""
    from pathlib import Path

    path = Path(path)
    value = (path / "value.bin").read_bytes()
    wire = (path / "wire.bin").read_bytes()
    if len(value) != 24 or len(wire) != 3696:
        raise ValueError("wrong Exit1 opening framing")
    draws = recording_draws((path / "trace.bin").read_bytes())
    point_tensor = wire[32 : 32 + POINT + 1536]
    return draws, advice(value + point_tensor + draws[: DRAW_COUNT * 24])


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packet", type=Path, help="Exit1 native replay export directory")
    args = cli.parse_args()
    draws, extra = from_packet(args.packet)
    for name, data in (("draws.bin", draws), ("advice.bin", extra)):
        target = args.packet / name
        if target.exists():
            if target.read_bytes() != data:
                raise ValueError(f"{name} differs from transcript replay")
        else:
            with target.open("xb") as out:
                out.write(data)
