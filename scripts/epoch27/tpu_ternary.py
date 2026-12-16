"""Exact 10-bit Bonsai projection comparison on deterministic synthetic weights.

python3 tpu_ternary.py --platform tpu --reps 8
python3 tpu_ternary.py --platform cpu --smoke
python3 tpu_ternary.py --topology v5e:1x1

Each format uses ColMaxNorm7's per-output, per-128-input integer scale.
Resident s8 folds scales into weights once. Compressed versions decode
and multiply by that scale during the timed projection. PTQ retains all
26 original trit bytes per block in accelerator order (output axis last),
but the GGUF f16-to-int scale conversion is offline. Inputs and weights
are device resident. Output is the integer accumulator before per-column
and per-token floating rescaling. This is a kernel benchmark, no FHE.
"""

import argparse
import json
import statistics
import time

import jax
import jax.numpy as jnp
import numpy as np

SHAPES = [(5120, 34816), (17408, 5120)]
MODES = ("s8", "u2", "ptq")
STRIPS = [(16, 5), (8, 5), (2, 4)]


def emit(**fields):
    print(json.dumps(fields), flush=True)


def fixture(k, n, seed):
    """Pack trits from the independent integer oracle in modest chunks."""
    rng = np.random.default_rng(seed)
    count = k // 128
    scale = rng.integers(1, 128, (count, n), dtype=np.int8)
    scale[np.arange(n) % count, np.arange(n)] = 127
    weights = np.empty((k, n), np.int8)
    u2 = np.empty((count, 32, n), np.uint8)
    ptq = np.empty((count, 26, n), np.uint8)
    for i in range(count):
        codes = rng.integers(0, 3, size=(128, n), dtype=np.uint8)
        codes[:, 0] = 0
        codes[:, -1] = 2
        weights[128 * i : 128 * (i + 1)] = (codes.astype(np.int8) - 1) * scale[i]
        # Four 32-wide strips share each byte.
        u2[i] = (
            codes[:32] | (codes[32:64] << 2) | (codes[64:96] << 4) | (codes[96:] << 6)
        )
        # Match pack_ptq1_0_block in bonsai-model/src/algebraic.rs.
        src = dst = 0
        for width, planes in STRIPS:
            z = np.zeros((width, n), np.uint16)
            for _ in range(planes):
                z = z * 3 + codes[src : src + width]
                src += width
            ptq[i, dst : dst + width] = (z * 256 + (3**planes - 1)) // (3**planes)
            dst += width
    # Verify the encoding preconditions outside the timed device kernel.
    # Code 3 or signed -128 would invalidate the int8 product bound.
    assert scale.min() >= 0 and scale.max() <= 127
    assert not np.any((u2 & (u2 >> 1)) & 0x55)
    return weights, u2, ptq, scale


def trits(w, mode):
    if mode == "u2":
        return jnp.concatenate(
            [((w >> i) & 3).astype(jnp.int8) - 1 for i in (0, 2, 4, 6)], axis=1
        )
    start = 0
    strips = []
    # Match decode_ptq1_trit_block in bonsai-model/src/fast_lm_head.rs.
    for width, planes in STRIPS:
        a = w[:, start : start + width].astype(jnp.int32)
        for _ in range(planes):
            z = a * 3
            strips.append((z >> 8).astype(jnp.int8) - 1)
            a = z & 255
        start += width
    return jnp.concatenate(strips, axis=1)


def project(x, w, scales, *, mode):
    if mode != "s8":
        w = (trits(w, mode) * scales[:, None, :]).reshape(x.shape[1], -1)
    # x = int8(low) + 256*high, high lies in [-2,2].
    # k*511*127 <= 1,129,726,976 for the largest contracted dimension.
    low = x.astype(jnp.int8)
    high = ((x.astype(jnp.int32) + 128) >> 8).astype(jnp.int8)
    z = jax.lax.dot_general(
        jnp.concatenate([low, high], axis=0),
        w,
        (((1,), (0,)), ((), ())),
        preferred_element_type=jnp.int32,
    )
    return z[: len(x)] + (z[len(x) :] << 8)


def run(opt):
    if opt.topology:
        from jax.experimental import topologies

        device = topologies.get_topology_desc(
            platform="tpu", topology_name=opt.topology
        ).devices[0]
    else:
        device = jax.devices(opt.platform)[0]
        assert device.platform == opt.platform
    emit(
        device=device.device_kind,
        jax=jax.__version__,
        compile_only=bool(opt.topology),
        smoke=opt.smoke,
    )
    sh = jax.sharding.SingleDeviceSharding(device)

    def spec(shape, dtype):
        return jax.ShapeDtypeStruct(shape, dtype, sharding=sh)

    cases = 0
    for k, n in [(256, 512), (512, 256)] if opt.smoke else SHAPES:
        weights, u2, ptq, scales = (
            (None,) * 4 if opt.topology else fixture(k, n, 123 + k)
        )
        if not opt.topology:
            scale_device = jax.device_put(scales, device)
            formats = [jax.device_put(w, device) for w in (weights, u2, ptq)]
        for m in opt.rows:
            ref = None
            if not opt.topology:
                x = np.random.default_rng(517 + m).integers(
                    -511, 512, (m, k), dtype=np.int16
                )
                x[0, :8] = [-511, -384, -129, -128, 0, 127, 128, 511]
                xd = jax.device_put(x, device)
                cols = (
                    np.arange(n) if opt.smoke else np.linspace(0, n - 1, 32, dtype=int)
                )
                want = x.astype(np.int64) @ np.ascontiguousarray(
                    weights[:, cols], dtype=np.int64
                )
            for ix, mode in enumerate(MODES):
                ws = [(k, n), (k // 128, 32, n), (k // 128, 26, n)][ix]
                args = (
                    spec((m, k), jnp.int16),
                    spec(ws, jnp.int8 if ix == 0 else jnp.uint8),
                    None if ix == 0 else spec((k // 128, n), jnp.int8),
                )
                t = time.perf_counter()
                lowered = jax.jit(project, static_argnames=["mode"]).lower(
                    *args, mode=mode
                )
                dots = [
                    ln
                    for ln in lowered.as_text().splitlines()
                    if "stablehlo.dot_general" in ln
                ]
                assert (
                    len(dots) == 1 and dots[0].count("xi8>") == 2 and "xi32>" in dots[0]
                )
                code = lowered.compile()
                elapsed = time.perf_counter() - t
                stats = code.memory_analysis()
                record = {
                    "format": mode,
                    "m": m,
                    "k": k,
                    "n": n,
                    "compile_s": round(elapsed, 4),
                    "resident_weight_bytes": k * n
                    if ix == 0
                    else (ws[1] + 1) * (k // 128) * n,
                    "argument_bytes": stats.argument_size_in_bytes,
                    "temp_bytes": stats.temp_size_in_bytes,
                }
                if not opt.topology:
                    inputs = jax.block_until_ready(
                        (xd, formats[ix], scale_device if ix else None)
                    )
                    got = np.asarray(code(*inputs))
                    np.testing.assert_array_equal(got[:, cols], want)
                    if ref is None:
                        ref = got
                    else:
                        np.testing.assert_array_equal(got, ref)
                    jax.block_until_ready(code(*inputs))
                    times = []
                    for _ in range(opt.reps):
                        t = time.perf_counter_ns()
                        jax.block_until_ready(code(*inputs))
                        times.append((time.perf_counter_ns() - t) / 1e6)
                    record.update(
                        median_ms=statistics.median(times),
                        minimum_ms=min(times),
                        reps=opt.reps,
                        oracle_columns=len(cols),
                        checked_values=got.size,
                    )
                emit(**record)
                cases += 1
    assert cases == len(opt.rows) * 6
    emit(cases=cases, result="compiled" if opt.topology else "passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    where = p.add_mutually_exclusive_group()
    where.add_argument("--platform", choices=["cpu", "tpu"], default="cpu")
    where.add_argument("--topology")
    p.add_argument("--rows", type=int, nargs="+", default=[1, 128, 256])
    p.add_argument("--smoke", action="store_true")
    p.add_argument("--reps", type=int, default=8)
    opts = p.parse_args()
    if not __debug__ or opts.reps < 1 or not all(1 <= m <= 256 for m in opts.rows):
        p.error("require assertions, reps>0 and 1..256 rows")
    run(opts)
