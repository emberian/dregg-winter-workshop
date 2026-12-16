"""Exact C127 projection tap for JAX/XLA. Requires JAX and NumPy.

  python3 -B scripts/epoch27/tpu_ring_check.py --platform cpu
  python3 -B scripts/epoch27/tpu_ring_check.py --platform tpu --reps 20
  python3 -B scripts/epoch27/tpu_ring_check.py --topology v5e:1x1

The device computes all ten 14-bit projections on one canonical raw
Montgomery input/output group with a single s8*s8->s32 dot, returning
pairs of 32-bit words. See ring_check.py for the bounded Fp61 relation.
Reduction witnesses and all checks are host-side. Each run exercises
fresh synthetic operands, not a linked encrypted trace or a proof.

Inspired by zkml-research/notes/tpu-perf/tpuperf/kernels/freivalds.py.
No s64 arithmetic on the TPU. Topology-only compilation is not execution.
"""

import argparse
import json
import statistics
import time

import jax
import jax.numpy as jnp
import numpy as np
from ring_check import REPS, B, check, limits, make_witness, primes


def balanced(v, count):
    # Each 30-bit word fits in four signed bytes; the challenge's
    # upper digit is at most 64 for coefficients in [0, 16384).
    digits = []
    for _ in range(count):
        digits.append(v.astype(jnp.int8))
        v = (v + jnp.int32(128)) >> 8
    return jnp.concatenate(digits, axis=0)


def tap(words, challenge):
    # Each row is one channel, with (a || b) concatenated pointwise
    # along the outer FHE component axis. Pack both X and Y channels.
    n, m = words.shape
    assert words.dtype == challenge.dtype == jnp.int32
    assert challenge.shape == (2 * REPS, m)
    assert m <= 2 * 18 * 2048
    parts = jax.lax.dot_general(
        balanced(challenge, 2),
        balanced(words, 4),
        (((1,), (1,)), ((), ())),
        preferred_element_type=jnp.int32,
    ).reshape((2, 2 * REPS, 4, n))
    # Base-256 diagonals: at most m*(128+64)*128 <= 1,811,939,328
    # before carries. Even adding a signed 24-bit carry fits int32.
    assert m * 192 * 128 + (1 << 23) < (1 << 31)
    carry = 0
    low = 0
    for i in range(4):
        s = parts[0, :, i, :] + carry
        if i:
            s = s + parts[1, :, i - 1, :]
        low = low | ((s & 255).astype(jnp.uint32) << (8 * i))
        carry = s >> 8
    high = carry + parts[1, :, 3, :]
    return low, high.astype(jnp.uint32)


def compile_tap(device, m, width):
    sh = jax.sharding.SingleDeviceSharding(device)

    def spec(n):
        return jax.ShapeDtypeStruct((n, m), jnp.int32, sharding=sh)

    lowered = jax.jit(tap).lower(spec(width), spec(2 * REPS))
    text = lowered.as_text()
    dots = [ln.strip() for ln in text.splitlines() if "stablehlo.dot_general" in ln]
    assert len(dots) == 1 and dots[0].count("xi8>") == 2 and "xi32>" in dots[0], dots
    assert "xi64>" not in text and "xf32>" not in text
    code = lowered.compile()
    optimized = code.as_text()
    print(
        json.dumps(
            {
                "width": width,
                "points": m,
                "dot": dots[0],
                "memory": str(code.memory_analysis()),
                "optimized_dots": [
                    x.strip()[:280]
                    for x in optimized.splitlines()
                    if " dot(" in x or " convolution(" in x
                ][:8],
            }
        ),
        flush=True,
    )
    return code


def invoke(code, device, x, y, hi, lo):
    words = np.ascontiguousarray(np.concatenate([x.T, y.T]).astype(np.int32))
    challenge = np.concatenate([hi, lo]).astype(np.int32)
    args = jax.block_until_ready(jax.device_put((words, challenge), device))
    low, high = jax.device_get(code(*args))
    full = low.astype(np.int64) + (high.astype(np.int64) << 32)
    want = challenge.astype(np.int64) @ words.T.astype(np.int64)
    np.testing.assert_array_equal(full, want)
    return args, full


def validate(code, device, x, w, y, hi, lo, p):
    args, result = invoke(code, device, x, y, hi, lo)
    k = len(w)
    (h, l) = np.split(result, 2)
    qx, rx = np.divmod(h[:, :k], p)
    qy, ry = np.divmod(h[:, k:], p)
    ql, u = np.divmod(l[:, :k] + B * rx, p)
    qo = (l[:, k:] + B * ry - u @ w) // p + 128 * k
    aux = (qx, rx, ql, u, qy, ry, qo)
    for a, b in zip(aux, make_witness(x, w, y, p, hi, lo), strict=True):
        np.testing.assert_array_equal(a, b)
    return args, check(x, w, y, p, hi, lo, aux)


def suite(opt):
    if opt.topology:
        from jax.experimental import topologies

        device = topologies.get_topology_desc(
            platform="tpu", topology_name=opt.topology
        ).devices[0]
    else:
        device = jax.devices(opt.platform)[0]
    print(
        json.dumps(
            {
                "jax": jax.__version__,
                "device": str(device),
                "kind": device.device_kind,
                "mode": "compile-only" if opt.topology else "execute",
            }
        ),
        flush=True,
    )
    rng = np.random.default_rng(20261216)
    ps = primes(1024, 10)
    m = opt.points
    compiled = {size: compile_tap(device, m, size) for size in (320, 192)}
    if opt.topology:
        return
    cases = 0
    totals = []
    for level in (10, 8, 6):
        for k, width, lvl in [(64, 256, level), (128, 64, level - 1)]:
            kernel = compiled[k + width]
            w = rng.integers(-128, 128, size=(k, width), dtype=np.int64)
            for p in ps[:lvl]:
                limits(m, k, p)
                x = rng.integers(p, size=(m, k), dtype=np.int64)
                # Exact integer oracle. Absolute sum <= 2^44, exactly
                # representable by float64, even with reordered products.
                y = (x.astype(np.float64) @ w.astype(np.float64)).astype(np.int64) % p
                hi, lo = rng.integers(B, size=(2, REPS, m), dtype=np.int64)
                args, ok = validate(kernel, device, x, w, y, hi, lo, p)
                assert ok
                if cases == 0:
                    other = y.copy()
                    other[-1, -1] = (other[-1, -1] + 1) % p
                    assert not validate(kernel, device, x, w, other, hi, lo, p)[1]
                    extreme = np.full_like(hi, B - 1)
                    invoke(
                        kernel,
                        device,
                        np.full_like(x, p - 1),
                        np.full_like(y, 0x20808080),
                        extreme,
                        np.full_like(lo, 128),
                    )
                cases += 1
                if opt.reps:
                    times = []
                    for _ in range(opt.reps):
                        start = time.perf_counter()
                        jax.block_until_ready(kernel(*args))
                        times.append((time.perf_counter() - start) * 1e3)
                    totals.append(statistics.median(times))
            print(
                json.dumps({"level": level, "k": k, "n_out": width, "checked": cases}),
                flush=True,
            )
    assert cases == 45
    print(
        json.dumps(
            {
                "checked": cases,
                "m": m,
                "projection_values": 2 * REPS * (24 * 320 + 21 * 192),
                "controls": "pass",
                "reps": opt.reps,
                "device_ms_sum_medians": sum(totals) if totals else None,
            }
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    where = parser.add_mutually_exclusive_group()
    where.add_argument("--platform", choices=["cpu", "tpu", "gpu"])
    where.add_argument("--topology", help="e.g. v5e:1x1; AOT only, requires libtpu")
    parser.add_argument(
        "--points",
        type=int,
        default=36864,
        help="both components together; default full FFN",
    )
    parser.add_argument(
        "--reps", type=int, default=0, help="synchronized timed calls per prime group"
    )
    opt = parser.parse_args()
    if not __debug__ or not 0 < opt.points <= 36864 or opt.reps < 0:
        parser.error("requires assertions, 1..36864 points, nonnegative reps")
    suite(opt)
