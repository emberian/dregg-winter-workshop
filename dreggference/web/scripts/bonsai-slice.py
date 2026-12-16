#!/usr/bin/env python3
"""Extract the first 8 inputs × 64 outputs of Bonsai's first projection.

From dreggference/web, run python3 scripts/bonsai-slice.py MODEL.gguf
to regenerate src/plates/bonsai-slice.json. Add --check to compare only.
"""

import argparse
import hashlib
import json
from pathlib import Path
import struct


SRC = Path(__file__).resolve().parents[1] / "src"
FIXTURE = SRC / "plates/bonsai-slice.json"
TENSOR = "blk.0.attn_qkv.weight"
K = 2048
BLOCK = 28  # 26 base-three bytes followed by a little-endian binary16 scale
STRIDE = (K // 128) * BLOCK


def tensor_offset(model):
    # Only the SHA-pinned GGUF v3 is accepted. Walk its metadata and tensor
    # table rather than relying on a file offset copied from a previous build.
    def read(fmt):
        return struct.unpack(fmt, model.read(struct.calcsize(fmt)))

    def string():
        return model.read(read("<Q")[0])

    def skip(kind, count=1):
        if kind == 8:
            for _ in range(count):
                model.seek(read("<Q")[0], 1)
        elif kind == 9:
            for _ in range(count):
                skip(*read("<IQ"))
        else:
            model.seek(count * (1, 1, 2, 2, 4, 4, 4, 1, 0, 0, 8, 8, 8)[kind], 1)

    magic, version, tensors, fields = read("<4sIQQ")
    if magic != b"GGUF" or version != 3:
        raise ValueError("Expected GGUF v3")
    alignment = 32
    for _ in range(fields):
        key, kind = string(), read("<I")[0]
        if key == b"general.alignment":
            alignment = read("<I")[0]
        else:
            skip(kind)
    relative = None
    for _ in range(tensors):
        name, dims = string(), read("<I")[0]
        shape = read(f"<{dims}Q")
        kind, offset = read("<IQ")
        if name == TENSOR.encode():
            if kind != 143 or shape != (K, 6144):
                raise ValueError("Expected a 2048 × 6144 PTQ1_0 tensor")
            relative = offset
    if relative is None:
        raise ValueError(f"Missing {TENSOR}")
    return (model.tell() + alignment - 1) // alignment * alignment + relative


def column(raw, offset):
    # fast_lm_head.rs::decode_ptq1_trit_block writes the first 16 trits
    # from the first strip with power 1. Only inputs 0..7 are displayed.
    trits = [(byte * 3 >> 8) - 1 for byte in raw[:8]]
    scales = [struct.unpack_from("<e", raw, i + 26)[0] for i in range(0, STRIDE, BLOCK)]
    # stream-reinspire.cpp::ptq1_quantize_columns, ColMaxNorm7. Positive
    # ties round up as in std::round. The maximum spans the whole column.
    peak = max(scales)
    scale = int(127 * scales[0] / peak + 0.5) if peak else 0
    return dict(offset=offset, block=raw[:BLOCK].hex(), scale=scale,
                trits=trits, weights=[scale * t for t in trits])


def extract(model):
    pin = json.loads((SRC / "flows/service-pins.json").read_text())["model_sha256"]
    digest = hashlib.sha256()
    for chunk in iter(lambda: model.read(1 << 20), b""):
        digest.update(chunk)
    if digest.hexdigest() != pin:
        raise ValueError(f"Expected public Bonsai GGUF with SHA-256 {pin}")
    model.seek(0)
    offset = tensor_offset(model)
    model.seek(offset)
    columns = [column(model.read(STRIDE), offset + j * STRIDE) for j in range(64)]
    return dict(modelSha256=pin, tensor=TENSOR, offset=offset, columns=columns)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with args.model.open("rb") as model:
        fixture = extract(model)
    if args.check:
        if json.loads(FIXTURE.read_text()) != fixture:
            raise SystemExit(f"{FIXTURE.name} differs from the pinned model")
    else:
        FIXTURE.write_text(json.dumps(fixture, separators=(",", ":")) + "\n")
