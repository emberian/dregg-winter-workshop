"""Prepare isolated and staged LiteSVM fixtures from public P3 exports."""
import argparse
import json
from pathlib import Path
import subprocess

import p3_fold
import p3_transcript


def readings(draws, rows, counts, rate):
    """Independent polynomial-basis oracle. Derive each subsequent point
    by squaring, instead of the SBF kernel's shifted-index lookup."""
    basis = p3_fold.CANTOR[:18] + [0xED78145BCE5F13B5, 0x535ABDF47E23045B, 0x1F495B2FC7C16F0C]
    for x, prev in zip(basis, [0] + basis[:-1]):
        assert p3_fold.mul64(x, x) ^ x == prev
    pos = 768
    for tree, count in enumerate(counts):
        width = (8, 24, 24)[tree]
        assert len(rows[tree]) == count * width * 16
        start = 24 * (11 + 6 * tree)
        coins = [int.from_bytes(draws[i:i+24], "little") for i in range(start, start+96, 24)]
        for q in range(count):
            idx = int.from_bytes(draws[pos:pos+4], "big")
            pos += 4
            assert idx < 1 << (rate + (13, 11, 10)[tree])
            start = q * 16 * width
            values = [int.from_bytes(rows[tree][i:i+width], "little")
                      for i in range(start, start+16*width, width)]
            x = 0
            for i, v in enumerate(basis):
                if idx >> i & 1:
                    x ^= v
            coords = []
            for _ in range((13, 9, 5)[tree]):
                coords.append(x)
                x = p3_fold.mul64(x, x) ^ x
            yield p3_fold.fold(values, coins), coords[::-1]
    assert pos == len(draws)


def export(path, out):
    out.mkdir(parents=True, exist_ok=True)
    print(path.name)
    def read(name):
        return (path / (name + '.bin')).read_bytes()

    # Match the 23-variable bit and direct word decisions.
    # cast runs offline. The subject digest covers the complete public packet.
    subject = subprocess.check_output(
        ["cast", "keccak"], input="0x" + read("packet").hex(), text=True)
    selector = subprocess.check_output(
        ["cast", "sig", "verifyProductTable()"], text=True)
    wire = bytearray(bytes.fromhex(selector.strip()[2:] + subject.strip()[2:]))
    wire += read("tree0-root") + read("sumcheck")
    assert len(wire) == 1364
    rate = json.loads((path / "shape.json").read_text())["log_inverse_rate"]
    counts = {5: (43, 31, 22), 8: (27, 22, 17)}[rate]
    words = not (path / "tensor.bin").exists()
    for name, size in p3_transcript.WIRE[2:]:
        if words and name == "tensor":
            continue
        data = read(name)
        assert len(data) == size
        wire += data
    assert len(wire) == (3084 if words else 4620)
    for part in ("rows", "siblings"):
        for i in range(3):
            wire += read(f"tree{i}-{part}")
    (out/'decision.bin').write_bytes(wire)
    transcript = (path/'draws.bin').read_bytes()
    assert len(transcript) == 768 + 4 * sum(counts)
    rows = [read(f"tree{i}-rows") for i in range(3)]
    data = transcript + b"".join(rows)
    folded, selectors = zip(*readings(transcript, rows, counts, rate))
    trailer = read("final-poly")
    trailer += b"".join(x.to_bytes(24, "little") for x in folded)
    trailer += b"".join(x.to_bytes(8, "little") for row in selectors for x in row)
    assert len(trailer) == 768 + 24 * sum(counts) + 8 * sum(map(len, selectors))
    (out/"fold.bin").write_bytes(data+trailer)
    (out/"profile.bin").write_bytes(bytes([rate, words]))
    pos = 768
    for i, n in enumerate(counts):
        draws = transcript[pos:pos+4*n]
        pos += 4*n
        frame = read(f"tree{i}-root") + rows[i] + draws + read(f"tree{i}-siblings")
        (out/f"merkle{i}.bin").write_bytes(frame)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    export(args.source, args.out)
