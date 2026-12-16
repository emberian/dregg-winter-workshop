"""Compare a VMEM-only packed two-bit decoder with resident s8 projection.
Synthetic exact 10-bit activations and ColMaxNorm7 integer group scales.
Requires tpu_ternary.py. No prompt, model, FHE or verification overhead.

python tpu_u2.py --platform tpu --reps 8
python tpu_u2.py --platform tpu --route --bn 1024 --rows 1
python tpu_u2.py --topology v5e:1x1 --route --rows 1

The optional route uses eight rows for one token. Four 128-input groups
each get a low and high row supported only on their own coordinates.
The MXU sums before group scaling. That saves per-weight multiplies while
retaining exact integer arithmetic. CPU uses Pallas interpreter mode.
"""

import argparse
import json
import statistics
import time

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import pallas as pl
from jax.experimental.pallas import tpu as pltpu
from tpu_ternary import SHAPES, fixture, project


def kernel(x, w, scales, y, acc):
    i = pl.program_id(1)

    @pl.when(i == 0)
    def reset():
        acc[...] = jnp.zeros(acc.shape, jnp.int32)

    codes = w[0, :, :].astype(jnp.int32)
    parts = []
    for t in range(4):
        tri = ((codes >> (2 * t)) & 3) - 1
        sc = scales[0, t, :].astype(jnp.int32)
        parts.append((tri * sc[None, :]).astype(jnp.int8))
    dense = jnp.concatenate(parts, axis=0)
    acc[...] = acc[...] + jnp.dot(x[...], dense, preferred_element_type=jnp.int32)

    @pl.when(i == pl.num_programs(1) - 1)
    def finish():
        y[...] = acc[...]


def fused(x, w, scales, *, interpret=False, bn=256):
    m, k = x.shape
    n = w.shape[-1]
    assert k % 512 == n % bn == 0
    mp = max(16, m)
    xx = jnp.pad(x.astype(jnp.int32), ((0, mp - m), (0, 0)))
    x2 = jnp.concatenate([xx.astype(jnp.int8), ((xx + 128) >> 8).astype(jnp.int8)])
    z = pl.pallas_call(
        kernel,
        out_shape=jax.ShapeDtypeStruct((2 * mp, n), jnp.int32),
        grid=(n // bn, k // 512),
        in_specs=[
            pl.BlockSpec((2 * mp, 512), lambda j, i: (0, i)),
            pl.BlockSpec((1, 128, bn), lambda j, i: (i, 0, j)),
            pl.BlockSpec((1, 4, bn), lambda j, i: (i, 0, j)),
        ],
        out_specs=pl.BlockSpec((2 * mp, bn), lambda j, i: (0, j)),
        scratch_shapes=[pltpu.VMEM((2 * mp, bn), jnp.int32)],
        compiler_params=pltpu.CompilerParams(
            dimension_semantics=("parallel", "arbitrary"), vmem_limit_bytes=32 << 20
        ),
        interpret=interpret,
    )(x2, w, scales)
    return z[:m] + (z[mp : mp + m] << 8)


def route_kernel(x, w, scales, y, acc):
    i = pl.program_id(1)

    @pl.when(i == 0)
    def reset():
        acc[...] = jnp.zeros(acc.shape, jnp.int32)

    codes = w[0, :, :].astype(jnp.int32)
    dense = jnp.concatenate(
        [(((codes >> (2 * t)) & 3) - 1).astype(jnp.int8) for t in range(4)], axis=0
    )
    out = jnp.dot(x[0, :, :], dense, preferred_element_type=jnp.int32)
    # Each VPU multiply here rescales the sum of 128 trit products.
    partial = out[:4, :] + (out[4:8, :] << 8)
    acc[...] = acc[...] + partial * scales[0, :, :].astype(jnp.int32)

    @pl.when(i == pl.num_programs(1) - 1)
    def finish():
        y[...] = acc[...]


def routed(x, w, scales, *, interpret=False, bn=1024):
    m, k = x.shape
    n = w.shape[-1]
    assert m == 1 and k % 512 == n % bn == 0
    xx = x.astype(jnp.int32).reshape(k // 512, 4, 128)
    halves = jnp.stack(
        (xx.astype(jnp.int8), ((xx + 128) >> 8).astype(jnp.int8)), axis=1
    )
    # [tile, byte, source-group, destination-group, lane]
    panel = (
        halves[:, :, :, None, :] * jnp.eye(4, dtype=jnp.int8)[None, None, :, :, None]
    ).reshape(k // 512, 8, 512)
    z = pl.pallas_call(
        route_kernel,
        out_shape=jax.ShapeDtypeStruct((4, n), jnp.int32),
        grid=(n // bn, k // 512),
        in_specs=[
            pl.BlockSpec((1, 8, 512), lambda j, i: (i, 0, 0)),
            pl.BlockSpec((1, 128, bn), lambda j, i: (i, 0, j)),
            pl.BlockSpec((1, 4, bn), lambda j, i: (i, 0, j)),
        ],
        out_specs=pl.BlockSpec((4, bn), lambda j, i: (0, j)),
        scratch_shapes=[pltpu.VMEM((4, bn), jnp.int32)],
        compiler_params=pltpu.CompilerParams(
            dimension_semantics=("parallel", "arbitrary"), vmem_limit_bytes=32 << 20
        ),
        interpret=interpret,
    )(panel, w, scales)
    return jnp.sum(z, axis=0, keepdims=True, dtype=jnp.int32)


def run(opt):
    if opt.topology:
        from jax.experimental import topologies

        dev = topologies.get_topology_desc(
            platform="tpu", topology_name=opt.topology
        ).devices[0]
    else:
        dev = jax.devices(opt.platform)[0]
        assert dev.platform == opt.platform
    sh = jax.sharding.SingleDeviceSharding(dev)
    print(
        json.dumps(
            {
                "device": dev.device_kind,
                "jax": jax.__version__,
                "topology": opt.topology,
            }
        ),
        flush=True,
    )
    count = 0
    for k, n in [(1024, 512)] if opt.smoke else SHAPES:
        if not opt.topology:
            weights, packed, _, scales = fixture(k, n, 123 + k)
            # Repack four adjacent 128-input groups into the four lanes of
            # one byte. The trit byte planes and s8 scales stay on device.
            u = np.empty((k // 512, 128, n), np.uint8)
            for g in range(k // 512):
                u[g].fill(0)
                for t in range(4):
                    for plane in range(4):
                        u[g, plane * 32 : plane * 32 + 32] |= (
                            (packed[4 * g + t] >> (2 * plane)) & 3
                        ) << (2 * t)
            assert not np.any((u & (u >> 1)) & 0x55)
            wd, ud, sd = jax.device_put(
                (weights, u, scales.reshape(k // 512, 4, n)), dev
            )
        for m in opt.rows:
            if not opt.topology:
                x = np.random.default_rng(517 + m).integers(
                    -511, 512, (m, k), dtype=np.int16
                )
                x[0, :8] = [-511, -384, -129, -128, 0, 127, 128, 511]
                xd = jax.device_put(x, dev)
                cols = (
                    np.arange(n) if opt.smoke else np.linspace(0, n - 1, 32, dtype=int)
                )
                want = x.astype(np.int64) @ np.ascontiguousarray(
                    weights[:, cols], dtype=np.int64
                )

            def spec(s, t):
                return jax.ShapeDtypeStruct(s, t, sharding=sh)

            for arm in ("s8", "routed" if opt.route else "fused"):
                xt = spec((m, k), jnp.int16)
                if arm == "s8":
                    lowered = jax.jit(project, static_argnames=["mode"]).lower(
                        xt, spec((k, n), jnp.int8), None, mode="s8"
                    )
                else:
                    lowered = jax.jit(
                        routed if opt.route else fused,
                        static_argnames=["interpret", "bn"],
                    ).lower(
                        xt,
                        spec((k // 512, 128, n), jnp.uint8),
                        spec((k // 512, 4, n), jnp.int8),
                        interpret=opt.platform == "cpu" and not opt.topology,
                        bn=opt.bn,
                    )
                code = lowered.compile()
                stats = code.memory_analysis()
                note = {
                    "mode": arm,
                    "m": m,
                    "k": k,
                    "n": n,
                    "bn": opt.bn,
                    "temp_bytes": stats.temp_size_in_bytes,
                    "argument_bytes": stats.argument_size_in_bytes,
                }
                if not opt.topology:
                    args = jax.block_until_ready(
                        (xd, wd, None) if arm == "s8" else (xd, ud, sd)
                    )
                    got = np.asarray(code(*args))
                    np.testing.assert_array_equal(got[:, cols], want)
                    if arm == "s8":
                        reference = got
                    else:
                        np.testing.assert_array_equal(got, reference)
                    jax.block_until_ready(code(*args))
                    times = []
                    for _ in range(opt.reps):
                        t = time.perf_counter_ns()
                        jax.block_until_ready(code(*args))
                        times.append((time.perf_counter_ns() - t) / 1e6)
                    note.update(
                        median_ms=statistics.median(times),
                        min_ms=min(times),
                        checked_values=got.size,
                    )
                print(json.dumps(note), flush=True)
                count += 1
    print(
        json.dumps(
            {"result": "compiled" if opt.topology else "passed", "cases": count}
        ),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    where = p.add_mutually_exclusive_group()
    where.add_argument("--platform", choices=["cpu", "tpu"], default="cpu")
    where.add_argument("--topology")
    p.add_argument("--smoke", action="store_true")
    p.add_argument("--reps", type=int, default=8)
    p.add_argument("--rows", type=int, nargs="+")
    p.add_argument("--route", action="store_true")
    p.add_argument("--bn", type=int, default=256)
    args = p.parse_args()
    if args.rows is None:
        args.rows = [1] if args.route else [1, 128, 256]
    if (
        not __debug__
        or args.reps < 1
        or args.bn < 128
        or (args.route and args.rows != [1])
        or (args.bn % 128 != 0 or (512 if args.smoke else 1024) % args.bn != 0)
        or not all(m in (1, 128, 256) for m in args.rows)
    ):
        p.error("invalid options")
    run(args)
