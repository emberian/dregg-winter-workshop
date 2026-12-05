"""Extract SBF test openings from Bonsai layer 0 and the published ciphertext vector."""
import argparse
import base64
import hashlib
import json
import struct
from pathlib import Path

import numpy as np
from Crypto.Hash import TurboSHAKE256

DEST = Path(__file__).parent / "fixtures"
N, K, M = 34816, 5120, 4


def ts(tag, payload):
    return TurboSHAKE256.new(domain=tag, data=payload).read(32)


def sha(payload):
    return hashlib.sha256(payload).digest()


def tree(leaves, node):
    width = 1 << (len(leaves) - 1).bit_length()
    levels = [leaves + [bytes(32)] * (width - len(leaves))]
    while len(levels[-1]) > 1:
        level = levels[-1]
        levels.append([node(a + b) for a, b in zip(level[::2], level[1::2])])
    return levels


def path(levels, index):
    return b"".join(level[(index >> depth) ^ 1] for depth, level in enumerate(levels[:-1]))


def project(layer, header, start, vector, ciphertext):
    """Quantize each 128-column tile and multiply the full reference matrices independently."""
    def tensor(name, field, dtype):
        info = header[f"language_model.model.layers.0.mlp.{name}.{field}"]
        return np.memmap(layer, dtype, mode="r", offset=start + info["data_offsets"][0],
                         shape=tuple(info["shape"]))

    j = vector["settlement"]["col_offset"]
    opened = {}
    leaves = [None] * 10880
    output = np.empty((M, N), dtype="i8")
    for half, name in enumerate(("gate_proj", "up_proj")):
        weights = tensor(name, "weight", "<u4")
        scales = tensor(name, "scales", "<f2")
        assert np.array_equal(scales, -tensor(name, "biases", "<f2"))
        for tile in range(136):
            bj = 136 * half + tile
            sel = slice(128 * tile, 128 * (tile + 1))
            scales64 = scales[sel].astype("f8")
            q = np.floor(scales64 / scales64.mean(axis=1, keepdims=True) * 12 + .5).clip(1, 127).astype("u1")
            digits = ((weights[sel, :, None] >> (np.arange(16) * 2)) & 3).astype("u2").reshape(128, 40, 128)
            assert digits.max() < 3
            q[np.all(digits == 1, axis=2)] = 1
            integer = ((digits.astype("i8") - 1) * q[:, :, None]).reshape(128, K)
            output[:, bj * 128:(bj + 1) * 128] = (ciphertext @ integer.T) % vector["q5"]

            strips = []
            for lo, hi, width in ((0, 80, 16), (80, 120, 8), (120, 128, 2)):
                planes = digits[:, :, lo:hi].reshape(128, 40, -1, width)
                v = np.zeros((128, 40, width), dtype="u2")
                for plane in range(planes.shape[2]):
                    v = 3 * v + planes[:, :, plane, :]
                if lo == 120:
                    v *= 3  # fifth packed digit is the encoding of trit -1
                strips.append(((v * 256 + 242) // 243).astype("u1"))
            strips.append(q.astype("<f2").view("u1").reshape(128, 40, 2))
            blocks = np.concatenate(strips, axis=2)
            for bl in range(40):
                payload = blocks[:, bl].tobytes() + q[:, bl].tobytes()
                if bj == j // 128:
                    opened[bl] = payload
                leaves[bl * 272 + bj] = ts(0x10, b"P" + struct.pack("<II", bl, bj) + payload)
    levels = tree(leaves, lambda pair: ts(0x11, pair))
    assert levels[-1][0].hex() == vector["registered_ptq1"]["root"]
    (DEST / "bonsai_tiles.bin").write_bytes(b"".join(opened[bl] + path(levels, bl * 272 + j // 128)
                                                       for bl in range(40)))
    return opened, output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layer", type=Path, help="layer0_real.safetensors")
    parser.add_argument("vector", type=Path, help="real_bonsai27b_proof.json")
    args = parser.parse_args()
    v = json.loads(args.vector.read_bytes())
    s = v["settlement"]
    j, q = s["col_offset"], v["q5"]
    raw = base64.b64decode(s["b_c_i40_b64"])
    ciphertext = np.array([int.from_bytes(raw[i:i+5], "little", signed=True) for i in range(0, len(raw), 5)],
                          dtype="i8").reshape(M, K)
    with args.layer.open("rb") as f:
        size = int.from_bytes(f.read(8), "little")
        header = json.loads(f.read(size))
        opened, output = project(f, header, size + 8, v, ciphertext)
    assert np.array_equal(output[:, j:j+16], np.array(s["y5"]).reshape(M, 16) % q)

    matrix_node = lambda pair: sha(b"dreggference/matrix-node/v1" + pair)
    rows = [raw[t*K*5:(t+1)*K*5] for t in range(M)]
    inputs = tree([sha(b"dreggference/Bc-i40/v1" + struct.pack("<I", t) + r)
                   for t, r in enumerate(rows)], matrix_node)
    fixture = {"input_root": inputs[-1][0].hex(), "rows": [path(inputs, t).hex() for t in (0, 1)]}
    for kind in ("honest", "forged"):
        if kind == "forged":
            col = j % 128
            trit = opened[0][28*col] * 3 // 256 - 1
            assert trit != 0
            output[0, j] = (output[0, j] - trit * opened[0][3584+col] * ciphertext[0, 0]) % q
        leaves = [sha(b"dreggference/Yq5/v1" + struct.pack("<IIQ", t, c, output[t, c]))
                  for t in range(M) for c in range(N)]
        levels = tree(leaves, matrix_node)
        fixture[kind] = {"root": levels[-1][0].hex(),
                         "cells": [{"value": int(output[t, j]), "path": path(levels, t*N+j).hex()} for t in (0, 1)]}
    (DEST / "bonsai_matrix.json").write_text(json.dumps(fixture, indent=2) + "\n")
    (DEST / "bonsai_rows.i40").write_bytes(rows[0] + rows[1])


if __name__ == "__main__":
    main()
