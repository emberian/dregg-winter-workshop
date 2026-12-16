"""Clear control for pipeline_ffn.rs. Python, pycryptodome 3.23, JAX 0.12."""

import hashlib
import json
import statistics
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from Crypto.Hash import TurboSHAKE256


def fixture():
    layers = []
    digest = hashlib.sha256()
    for i in range(3):
        seed = b"hfhss/single-server-fhe/ffn-weights" + f"bench-3ffn-l{i}".encode()
        rng = TurboSHAKE256.new(domain=0x17, data=seed)

        def draw(q, count, rng=rng):
            # Match dsig_field::keccak::FieldStream::next_below.
            mask = (1 << (q - 1).bit_length()) - 1
            values = []
            while len(values) < count:
                x = int.from_bytes(rng.read(8), "little") & mask
                if x < q:
                    values.append(x - q // 2)
            a = np.array(values, np.int8)
            digest.update(a.tobytes())
            return a.astype(np.float64)

        a, b, c = (draw(3, 64 * 128) / 96 for _ in range(3))
        w = np.concatenate((a.reshape(64, 128), b.reshape(64, 128)), axis=1)
        layers.append(
            (w, draw(201, 256) * 0.001, c.reshape(128, 64), draw(201, 64) * 0.001)
        )

    state = 0x10240004

    def rand():
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (((state >> 33) % 1001) - 500) / 1000 * 0.5

    x = np.fromiter((rand() for _ in range(64 * 9216)), np.float64).reshape(64, 9216).T
    return x, layers, digest.hexdigest()


def run(platform):
    dev = jax.devices(platform)[0]
    x, layers, pin = fixture()
    # Digest of signed trits and integer bias millisteps exported from Rust.
    assert pin == "ff5abc2aa407ec4728d6af3f84c4242aaded003e026e82b8bce9244fbee5d4b9"
    ref = x
    for w, b, d, c in layers:
        u, v = np.split(ref @ w + b, 2, axis=1)
        ref = ref + ((u * v) @ d + c)
    xs, ws = jax.device_put(
        jax.tree.map(lambda a: a.astype(np.float32), (x, layers)), dev
    )
    for precision in ("highest", "default"):

        def apply(a, params, precision=precision):
            for w, b, d, c in params:
                u, v = jnp.split(jnp.matmul(a, w, precision=precision) + b, 2, axis=1)
                a = a + (jnp.matmul(u * v, d, precision=precision) + c)
            return a

        fn = jax.jit(apply).lower(xs, ws).compile()
        device = []
        host = []
        for i in range(23):
            start = time.perf_counter()
            result = fn(xs, ws).block_until_ready()
            fence = time.perf_counter()
            out = np.asarray(result)
            end = time.perf_counter()
            if i >= 3:
                device.append((fence - start) * 1000)
                host.append((end - start) * 1000)
        err = float(np.max(np.abs(out - ref)))
        assert np.isfinite(out).all() and err < 0.01
        print(
            json.dumps(
                {
                    "stage": "clear_ffn",
                    "platform": dev.device_kind,
                    "precision": precision,
                    "coefficient_sha256": pin,
                    "compute_ms": statistics.median(device),
                    "readback_ms_inclusive": statistics.median(host),
                    "max_abs_err": err,
                }
            ),
            flush=True,
        )


if __name__ == "__main__":
    run(sys.argv[1])
