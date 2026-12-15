"""Conditional extraction from a *valid*, already authenticated Alpenglow block ID.

Narrow v4.5.0 profile. One FEC set each for the footer and final tick, with
the complete contents in their first shreds. No consensus or block validator.
Run with no arguments to check the archived vector. Pass an upstream
mainnet-block-473100911.json path to reproduce the compact witness on stdout.
"""
import hashlib
import json
from pathlib import Path
import struct
import sys

SLOT = 473_100_911
VERSION = 50093
BLOCK = bytes.fromhex("3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1")
WITNESS = Path(__file__).with_name("footer-473100911.json")
HEADER = struct.Struct("<BQIH IHBH")  # from variant to data size inclusive


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def h(data):
    return hashlib.sha256(data).digest()


def pair(left, right):
    return h(b"\x01SOLANA_MERKLE_SHREDS_NODE" + left[:20] + right[:20])


def packet_root(slot, version, index, wire, completion=None):
    # Input omits the leader and optional retransmitter signatures, both
    # outside the leaf. Reinsert only the zero padding removed by compact().
    header, body, tail = map(bytes.fromhex, wire)
    variant, s, i, v, first, offset, flags, size = HEADER.unpack(header)
    check((s, i, v, first) == (slot, index, version, index // 32 * 32), "shred identity")
    check(0 < offset <= slot and variant in (0x96, 0xB6), "data variant or parent distance")
    if completion is not None:
        check(flags & 0xC0 == completion, "component boundary")
    capacity = 963 if variant == 0x96 else 899
    check(len(body) == size - 88 <= capacity and len(tail) == 32 + 6 * 20, "shred size")
    leaf = header + body.ljust(capacity, b"\0") + tail[:32]
    node = h(b"\x00SOLANA_MERKLE_SHREDS_LEAF" + leaf)
    for depth in range(6):
        sibling = tail[32 + 20 * depth:52 + 20 * depth]
        node = pair(sibling, node) if (index % 32) >> depth & 1 else pair(node, sibling)
    return node, body


def extract(slot, version, block_id, witness):
    """Return the bank hash, last blockhash and parent link for this profile."""
    roots = [bytes.fromhex(root) for root in witness["prefix"]]
    check(all(len(root) == 20 for root in roots), "FEC root")
    count = len(roots) + 3
    start = (count - 2) * 32
    before, first, end, tick, last = witness["shreds"]
    prev, _ = packet_root(slot, version, start - 1, before, 0x40)
    marker_root, marker = packet_root(slot, version, start, first, 0)
    end_root, _ = packet_root(slot, version, start + 31, end, 0x40)
    tick_root, entry = packet_root(slot, version, start + 32, tick, 0)
    last_root, _ = packet_root(slot, version, start + 63, last, 0xC0)
    check(marker_root == end_root and tick_root == last_root, "FEC disagreement")
    parent_slot, parent_hex = witness["parent"]
    parent = bytes.fromhex(parent_hex)
    check(0 <= parent_slot < slot and len(parent) == 32, "parent")
    # Agave passes the raw roots and this SHA256 directly into the upper tree.
    link = h(struct.pack("<Q32sI", parent_slot, parent, count))
    roots.extend((prev, marker_root, tick_root, link))
    while len(roots) > 1:
        if len(roots) % 2:
            roots.append(roots[-1])
        roots = [pair(a, b) for a, b in zip(roots[::2], roots[1::2])]
    check(roots[0] == block_id, "block ID")

    # The final two components have no room for UpdateParent or an abandoned
    # prefix. Rely on block validity for interpretation of the footer suffix.
    check(len(marker) >= 58 and marker[:11] == struct.pack("<QHB", 0, 1, 0)
          and int.from_bytes(marker[11:13], "little") == len(marker) - 13
          and marker[13] == 1, "V1 footer")
    check(len(entry) == 56 and entry[:16] == struct.pack("<QQ", 1, 1)
          and entry[48:] == bytes(8), "final tick")
    return marker[14:46], entry[16:48], (parent_slot, parent)


def compact(source):
    """Offline conversion from solana-thin 0.2.0's archived block data."""
    def shred(index):
        raw = bytes.fromhex(source["shreds"][index])
        size = int.from_bytes(raw[86:88], "little")
        stop = 1203 if raw[64] == 0x96 else 1139
        check(not any(raw[size:stop-152]), "nonzero padding")
        return [raw[64:88].hex(), raw[88:size].hex(), raw[stop-152:stop].hex()]

    header = bytes.fromhex(shred(0)[1])
    check(len(source["shreds"]) == 512 and len(header) == 54, "unexpected fixture")
    return {
        "parent": [int.from_bytes(header[14:22], "little"), header[22:].hex()],
        "prefix": [packet_root(SLOT, VERSION, i, shred(i))[0][:20].hex() for i in range(0, 416, 32)],
        "shreds": [shred(i) for i in (447, 448, 479, 480, 511)],
    }


if __name__ == "__main__":
    if len(sys.argv) == 2:
        proof = compact(json.loads(Path(sys.argv[1]).read_text()))
        extract(SLOT, VERSION, BLOCK, proof)
        print(json.dumps(proof, indent=2))
    else:
        bank, last, (slot, parent) = extract(SLOT, VERSION, BLOCK, json.loads(WITNESS.read_text()))
        print("pinned block", SLOT, BLOCK.hex())
        print("footer bank ", bank.hex())
        print("last tick   ", last.hex())
        print("parent      ", slot, parent.hex())
