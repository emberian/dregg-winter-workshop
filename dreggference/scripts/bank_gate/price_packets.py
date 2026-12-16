"""Measure raw Run10 Slab archive carriage on private Osaka. No proof acceptance."""

from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from row_effects import local_osaka, transaction_sender


def inspect(packet, shared):
    # Run10 fragment and cached files contain one SIMD group, with no cuts.
    cursor = 0

    def take(n):
        nonlocal cursor
        if n > len(packet) - cursor:
            raise ValueError("truncated packet")
        cursor += n
        return packet[cursor - n : cursor]

    def count():
        return int.from_bytes(take(8), "little")

    def array(width):
        return len(take(width * count()))

    if not shared:
        take(2048)  # child vector
    steps, wiring = [len(take(int.from_bytes(take(4), "little"))) for _ in range(2)]
    opening = int.from_bytes(take(4), "little")
    assert opening == len(packet) - cursor and take(8) == b"SPO2" + bytes(4)
    take(48)
    rounds = count()
    if rounds:
        take((2 * rounds + 1) * 40)
    for width in (64 * 40, 80, 80, 48, 40):
        array(width)
    fibers = paths = 0
    for _ in range(count()):
        fibers += array(8) + array(40)
        paths += array(48)
    take(8)  # grinding nonce
    for _ in range(count()):
        paths += array(48)
    assert cursor == len(packet)
    return dict(
        simd=steps, wiring=wiring, opening=opening, fibers=fibers, path_and_canopy=paths
    )


def price(directory):
    if not __debug__:
        raise RuntimeError("enable assertions")
    result = {}
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        dest = rpc("eth_accounts")[6]
        assert rpc("eth_getCode", dest, "latest") == "0x"
        for case in (
            "ordinary/packets/credit",
            "ordinary/packets/expire",
            "certificate",
            "credit",
            "expire",
        ):
            path = directory / case
            proof = (path / "proof.bin").read_bytes()
            metadata = (
                path / ("ports.json" if case == "certificate" else "manifest.json")
            ).read_bytes()
            frame = inspect(proof, case == "certificate")
            data = proof + metadata
            gas = int(send(data, dest)["gasUsed"], 16)
            tokens = 4 * len(data) - 3 * data.count(0)
            assert gas == 21000 + 10 * tokens
            # Execution below this threshold would not increase the measured bill.
            result[case] = dict(
                sha256=sha256(data).hexdigest(),
                proof=len(proof),
                manifest=len(metadata),
                **frame,
                floor=gas,
                headroom_at_floor=6 * tokens,
                headroom_at_osaka_cap=2**24 - 21000 - 4 * tokens,
            )
    return result


if __name__ == "__main__":
    print(json.dumps(price(Path(sys.argv[1])), indent=2))
