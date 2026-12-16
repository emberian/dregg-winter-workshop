"""Differential replay of the signed image abstraction on the Agave capture."""

import gzip
import hashlib
import json
from pathlib import Path
import struct
import sys

from blake3 import blake3

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research/bank"))
from delta import Change, Image, VECTOR, check, update


def read(raw):
    if raw is None:
        return None
    return Image(raw["lamports"], bytes.fromhex(raw["owner"]),
                 bytes.fromhex(raw["data"]), raw["executable"])


def audit(w):
    rows = [Change(bytes.fromhex(r["key"]), read(r["old"]), read(r["new"]))
            for r in w["changes"]]
    pre = [r.old.preimage(r.key) for r in rows if r.old]
    post = [r.new.preimage(r.key) for r in rows if r.new]
    support = set(pre) | set(post)
    check(len(support) == len(pre) + len(post), "canonical live terms")
    parent = bytes.fromhex(w["parent_raw"])
    words = list(VECTOR.unpack(parent))
    # Compare Lean's integer sum and one final reduction with the existing
    # per-term wrapping fold in delta.update.
    for terms, sign in [(post, 1), (pre, -1)]:
        for image in terms:
            vector = VECTOR.unpack(blake3(image).digest(VECTOR.size))
            words = [x + sign * y for x, y in zip(words, vector, strict=True)]
    child = VECTOR.pack(*(v % 65536 for v in words))
    check(child == update(parent, rows), "fold")
    before = hashlib.sha256(bytes.fromhex(w["parent_inner"]) + parent).digest()
    inner = hashlib.sha256(before + struct.pack("<Q", w["signatures"])
                           + bytes.fromhex(w["last"])).digest()
    check(hashlib.sha256(inner + child).hexdigest() == w["bank"], "bank")
    return len(rows), len(pre), len(post)


if __name__ == "__main__":
    capture = ROOT / "agave/changes.json.gz"
    for name, witness in json.loads(gzip.decompress(capture.read_bytes())).items():
        print(name, *audit(witness))
