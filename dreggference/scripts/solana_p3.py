"""Prepare isolated and staged LiteSVM fixtures from public P3 exports."""
import argparse
import json
from pathlib import Path
import subprocess

import p3_fold
import p3_transcript
from p3_profile import PROFILES


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def readings(draws, rows, counts, rate):
    """Independent polynomial-basis oracle. Derive each subsequent point
    by squaring, instead of the SBF kernel's shifted-index lookup."""
    require(rate in PROFILES and tuple(counts) == PROFILES[rate].counts, "wrong sample schedule")
    require(len(rows) == 3 and len(draws) == PROFILES[rate].draws, "wrong tree or draw length")
    basis = p3_fold.CANTOR[:18] + [0xED78145BCE5F13B5, 0x535ABDF47E23045B, 0x1F495B2FC7C16F0C]
    for x, prev in zip(basis, [0] + basis[:-1]):
        require(p3_fold.mul64(x, x) ^ x == prev, "Cantor basis mismatch")
    pos = 768
    for tree, count in enumerate(counts):
        width = (8, 24, 24)[tree]
        require(len(rows[tree]) == count * width * 16, f"wrong tree {tree} row length")
        start = 24 * (11 + 6 * tree)
        coins = [int.from_bytes(draws[i:i+24], "little") for i in range(start, start+96, 24)]
        for q in range(count):
            idx = int.from_bytes(draws[pos:pos+4], "big")
            pos += 4
            require(idx < 1 << PROFILES[rate].depths[tree], f"tree {tree} draw outside domain")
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
    require(pos == len(draws), "trailing draws")


def export(path, out):
    shape = json.loads((path / "shape.json").read_text())
    rate = shape["log_inverse_rate"]
    words = shape.get("direct_words", False)
    require(type(rate) is int and rate in PROFILES, "unknown P3 rate")
    require(type(words) is bool and words == (not (path / "tensor.bin").exists()),
            "direct_words disagrees with tensor presence")
    profile = PROFILES[rate]
    counts = profile.counts
    parts = {}

    def read(name, size=None):
        if name not in parts:
            parts[name] = (path / (name + ".bin")).read_bytes()
        if size is not None:
            require(len(parts[name]) == size, f"wrong length for {name}")
        return parts[name]

    transcript = read("draws", profile.draws)
    rows = [read(f"tree{i}-rows", n) for i, n in enumerate(profile.rows)]
    folded, selectors = zip(*readings(transcript, rows, counts, rate))
    require(len(shape["trees"]) == 3, "wrong number of trees")
    for i, tree in enumerate(shape["trees"]):
        require(tree["index"] == i and tree["depth"] == profile.depths[i]
                and tree["opened_leaves"] == counts[i]
                and tree["row_bytes"] * counts[i] == profile.rows[i]
                and tree["sibling_bytes"] == 32 * tree["sibling_count"],
                f"wrong tree {i} layout")
        read(f"tree{i}-siblings", tree["sibling_bytes"])
    read("tree0-root", 32)
    read("sumcheck", 1296)
    for name, size in p3_transcript.WIRE[2:]:
        if not (words and name == "tensor"):
            read(name, size)

    # Match the 23-variable bit and direct word decisions.
    # cast runs offline. The subject digest covers the complete public packet.
    subject = subprocess.check_output(
        ["cast", "keccak"], input="0x" + read("packet").hex(), text=True)
    selector = subprocess.check_output(
        ["cast", "sig", "verifyProductTable()"], text=True)
    wire = bytearray(bytes.fromhex(selector.strip()[2:] + subject.strip()[2:]))
    wire += read("tree0-root") + read("sumcheck")
    require(len(wire) == 1364, "wrong selector, digest or sumcheck prefix")
    for name, size in p3_transcript.WIRE[2:]:
        if not (words and name == "tensor"):
            wire += read(name, size)
    require(len(wire) == (3084 if words else 4620), "wrong WHIR wire length")
    for part in ("rows", "siblings"):
        for i in range(3):
            wire += read(f"tree{i}-{part}")
    data = transcript + b"".join(rows)
    trailer = read("final-poly")
    trailer += b"".join(x.to_bytes(24, "little") for x in folded)
    trailer += b"".join(x.to_bytes(8, "little") for row in selectors for x in row)
    require(len(trailer) == 768 + 24 * sum(counts) + 8 * sum(map(len, selectors)),
            "wrong trailer length")
    out.mkdir(parents=True, exist_ok=True)
    (out/'decision.bin').write_bytes(wire)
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
