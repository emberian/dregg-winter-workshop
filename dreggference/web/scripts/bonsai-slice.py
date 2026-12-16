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


def decode_block(raw):
    # dark-pouw.cpp::ptq1_0_decode_trits stores each digit plane across
    # the strip before advancing to the next power of three. Thus byte 0
    # contributes inputs 0, 16, 32, 48 and 64, while byte 1 starts at 1.
    return [(((byte * 3**plane) & 255) * 3 >> 8) - 1
            for strip, planes in ((raw[:16], 5), (raw[16:24], 5), (raw[24:26], 4))
            for plane in range(planes)
            for byte in strip]


def column(raw, offset):
    trits = decode_block(raw)[:8]
    scales = [struct.unpack_from("<e", raw, i + 26)[0] for i in range(0, STRIDE, BLOCK)]
    # stream-reinspire.cpp::ptq1_quantize_columns, ColMaxNorm7. Positive
    # ties round up as in std::round. The maximum spans the whole column.
    peak = max(scales)
    scale = int(127 * scales[0] / peak + 0.5) if peak else 0
    return dict(offset=offset, block=raw[:BLOCK].hex(), scale=scale,
                trits=trits, weights=[scale * t for t in trits])


def check_kernel(columns):
    # Golden output of the compiled dark-pouw C++ kernels on this tile.
    # Per column, concatenate ptq1_0_decode_trits(block), the first group
    # scale and W[0..8, j] from ptq1_quantize_columns(ColMaxNorm7), then
    # stream_scan_cpu on [1, 2, ..., 8, 0, ..., 0] as a little-endian u64.
    digest = hashlib.sha256()
    for j, col in enumerate(columns):
        decoded = decode_block(bytes.fromhex(col["block"]))
        if decoded[:8] != col["trits"]:
            raise ValueError(f"Wrong input order in column {j}")
        weights = col["weights"]
        y = sum(i * w for i, w in enumerate(weights, 1)) % 288230373735792641
        digest.update(struct.pack("<128bB8bQ", *decoded, col["scale"], *weights, y))
    if digest.hexdigest() != "7d1825575e7293a28b777f3e7e1d7082a19a0e3718cec8a01dd41f00e8a95633":
        raise ValueError("Decoded tile differs from the C++ CPU scan fixture")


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
    check_kernel(columns)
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
