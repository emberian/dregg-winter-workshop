"""Compile the four whole-model TPU programs on a Linux CPU with libtpu.

Use the same dependency versions as tpu_model.py. With the GGUF present,
run tpu_compile.py describe MODEL.gguf > shapes.json. On the compiler host
run JAX_PLATFORMS=cpu python3 tpu_compile.py compile shapes.json.
Only metadata is needed. Shapes do not certify numerical or runtime behavior.
"""

import hashlib
import json
import sys
from pathlib import Path
from unittest.mock import patch

import jax
import jax.numpy as jnp
import numpy as np
import tpu_model as bench
from jax.experimental import topologies


def describe(path):
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != bench.MODEL:
            raise ValueError("unexpected checkpoint")
    gguf = bench.GGUF(path)
    meta = {
        k: v
        for k, v in gguf.metadata.items()
        if k.startswith(("general.architecture", "qwen35.", "prism.hadamard."))
    }
    meta["tokenizer.ggml.tokens"] = len(gguf.metadata["tokenizer.ggml.tokens"])
    print(json.dumps([meta, gguf.tensors]))


class Shapes:
    def __init__(self, path):
        md, self.tensors = json.loads(path.read_text())
        assert (md["qwen35.block_count"], md["qwen35.nextn_predict_layers"]) == (65, 1)
        md["qwen35.block_count"] -= md["qwen35.nextn_predict_layers"]
        md["tokenizer.ggml.tokens"] = range(md["tokenizer.ggml.tokens"])
        self.metadata = md

    def ternary_blocks(self, name):
        k, n = self.tensors[name]["shape"]
        assert self.tensors[name]["type"] == 143 and k % 128 == 0
        return jnp.empty((n, k // 128, 26), jnp.uint8), jnp.empty(
            (n, k // 128), jnp.float16
        )

    def dense(self, name):
        assert self.tensors[name]["type"] == 0
        return jnp.empty(tuple(reversed(self.tensors[name]["shape"])), jnp.float32)


def packed(payload, scales):
    n, g = scales.shape
    assert payload.shape == (n, g, 26)
    # Resident layout for this checkpoint's finite small half scales.
    return {"w": jnp.empty((32 * g, n), jnp.uint8), "s": jnp.empty((g, n), jnp.int16)}


def compile_all(path, observe=None):
    dev = topologies.get_topology_desc(platform="tpu", topology_name="v5e:1x1").devices[
        0
    ]
    sharding = jax.sharding.SingleDeviceSharding(dev)

    def shape(x):
        return jax.ShapeDtypeStruct(x.shape, x.dtype, sharding=sharding)

    header = Shapes(path)
    cfg = bench.M.Config(header.metadata)
    assert (cfg.n_layer, cfg.n_embd, cfg.vocab) == (64, 5120, 248320)
    with patch.object(bench.M, "b4_from_ptq1", packed):
        params = jax.eval_shape(lambda: bench.M.load_params(header, log=None)[1])
    state = jax.eval_shape(lambda: bench.M.init_state(cfg, 4096, jnp.bfloat16))
    params, state = jax.tree.map(shape, (params, state))
    assert len(params["layers"]) == 64
    scalar = shape(np.int32(0))
    batch = shape(np.zeros(32, np.int32))
    result = {}
    for name, fn, args in (
        ("clear", bench.tracing(cfg, False), [scalar]),
        ("record", bench.tracing(cfg, True), [scalar]),
        ("prefill", bench.chunk(cfg, False), [batch, scalar]),
        ("replay", bench.chunk(cfg, True), [batch, scalar]),
    ):
        code = fn.lower(params, state, *args).compile()
        if observe is not None:
            observe(name, code)
        stats = code.memory_analysis()
        result[name] = {
            key: getattr(stats, key + "_size_in_bytes")
            for key in ("argument", "output", "alias", "temp")
        }
    print(
        json.dumps(
            {
                "target": "v5e:1x1",
                "jax": jax.__version__,
                "upstream": bench.ENGINE,
                "scope": "Compiler estimates in bytes. 64 layers, 4096-token state, scalar decode and 32-row batches. No execution.",
                "programs": result,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    if (
        not __debug__
        or len(sys.argv) != 3
        or sys.argv[1] not in ("describe", "compile")
    ):
        raise SystemExit(__doc__)
    (describe if sys.argv[1] == "describe" else compile_all)(Path(sys.argv[2]))
