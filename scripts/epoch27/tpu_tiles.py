"""Grid accounting and a narrow tile-width ablation for the B4 27B engine.

Use the external GwenTsang/bonsai-tpu checkout at the commit tpu_model.py
pins. No upstream code is bundled. Apply wide_5120() while tracing fresh
JAX functions in a single-threaded compiler harness, never during serving.
"""

import argparse
import json
from collections import Counter
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch


@contextmanager
def wide_5120(*, decode=True, prefill=True):
    """Double the output tile for 5120-wide native GEMV and GEMM only.

    The ordinary 5120-wide matrices are mixer output and FFN down. None
    of these shapes needs padding. Leave the weight format, all reduction
    axes, the application of scales and all other widths untouched.
    Floating point rounding can still change. Set decode=False for a
    GEMM-only trial. The ordinary prefill readout still uses GEMV.
    """
    from bonsai_tpu import kernels

    original = kernels.pick_bn
    if (kernels.BK, original(5120), original(5120, 2176)) != (1024, 2560, 1280):
        raise ValueError("unexpected upstream B4 tile selection")

    def select(n, target=4352):
        if n == 5120:
            if decode and target == 4352:
                return 5120
            if prefill and target == 2176:
                return 2560
        return original(n, target)

    with patch.object(kernels, "pick_bn", select):
        yield


def stripes(n, decode, wide):
    """Count exact output tiles from the documented alignment constraint."""
    cap = 4352 if decode else 2176
    if wide and n == 5120:
        cap = 5120 if decode else 2560
    for parts in range(1, n // 128 + 1):
        width, tail = divmod(n, parts)
        if not tail and width % 128 == 0 and width <= cap:
            return parts, width
    raise ValueError("no aligned tiling")


def account(shapes, rows, wide):
    """One executable, excluding rotations, readout, GDN and other nonlinear work.

    Activation bytes count each grid block's logical activation operand once.
    VMEM reuse and compiler scheduling can change actual HBM transfers.
    """
    decode = rows == 1
    row_tile = 1 if decode else min(256, (rows + 15) // 16 * 16)
    row_groups = (rows + row_tile - 1) // row_tile
    padded = row_groups * row_tile
    # Native one-row decode uses two signed-byte planes and eight 128-wide
    # diagonal groups. Each K tile also indexes a broadcasted i32 sum block.
    x_bytes = 16 * 1024 + 8 * 128 * 4 if decode else 2 * row_tile * 1024
    totals = Counter()
    for (k, n), cnt in shapes.items():
        strip, bn = stripes(n, decode, wide)
        assert strip * bn == n and k % 1024 == 0
        blocks = cnt * strip * (k // 1024) * row_groups
        cells = k * n * cnt
        totals.update(
            {
                "projection_grid_blocks": blocks,
                "logical_activation_block_bytes": x_bytes * blocks,
                "logical_weight_and_scale_bytes": row_groups * cells * 34 // 128,
                "logical_dot_macs": cells * (16 if decode else padded),
                "output_stripes": cnt * strip * row_groups,
            }
        )
    return dict(totals)


def report():
    from plan import BONSAI

    shapes = Counter(BONSAI)
    assert sum(shapes.values()) == 256
    out = []
    for (k, n), count in shapes.items():
        out.append(
            {
                "k": k,
                "n": n,
                "count": count,
                "decode": stripes(n, True, False),
                "wide_decode": stripes(n, True, True),
                "prefill": stripes(n, False, False),
                "wide_prefill": stripes(n, False, True),
            }
        )
    totals = {
        rows: {
            "native": account(shapes, rows, False),
            "wide": account(shapes, rows, True),
        }
        for rows in (1, 32, 64, 128, 256, 512)
    }
    for rows, group in totals.items():
        a, b = group["native"], group["wide"]
        for field in ["logical_weight_and_scale_bytes", "logical_dot_macs"]:
            assert a[field] == b[field]
        assert a["projection_grid_blocks"] - b["projection_grid_blocks"] == 1472 * (
            1 if rows == 1 else 4 if rows == 512 else 2
        )
    # The file measures a separate ColMaxNorm7 activation contract and a
    # different packed kernel. Use its paired controls to motivate testing
    # wider tiles. Do not convert these timings into native model latency.
    file = Path(__file__).resolve().parents[2] / "docs/notes/tpu-vfhe-v5e.json"
    data = json.loads(file.read_text())["runs"]
    pair = {}
    for group in ("fused", "wide"):
        records = [e for e in data[group] if e.get("m") == 1]
        assert len(records) == 4
        pair[group] = {
            key: sum(e["median_ms"] for e in records if e["mode"] == key)
            for key in ("s8", "fused")
        }
    return {
        "scope": "B4 native 64-layer 27B grid counts, not latency. The separate ColMaxNorm7 FFN pair is a measured control only.",
        "tile_key": "[output stripes per matrix per row group, outputs per stripe]",
        "shapes": out,
        "trunk": totals,
        "readout_gemv": account({(5120, 248320): 1}, 1, False),
        "readout_replay_32": account({(5120, 248320): 1}, 32, False),
        "measured_other_kernel_pair_ms": pair,
        "32_row_replay": {
            "valid_tokens_and_logits": {"5_draws": [9, 5], "16_draws": [20, 16]}
        },
    }


def aot(topology):
    import jax
    import jax.numpy as jnp
    from bonsai_tpu import kernels
    from jax.experimental import topologies

    device = topologies.get_topology_desc(
        platform="tpu", topology_name=topology
    ).devices[0]
    sharding = jax.sharding.SingleDeviceSharding(device)

    def arg(shape, dtype):
        return jax.ShapeDtypeStruct(shape, dtype, sharding=sharding)

    for k in (6144, 17408):
        w = arg((k // 4, 5120), jnp.uint8)
        s = arg((k // 128, 5120), jnp.int16)
        for m in (1, 32, 64, 128, 256, 512):

            def project(x, w, s, rows=m):
                mat = {"w": w, "s": s}
                return (
                    kernels.gemv(x, mat)
                    if rows == 1
                    else kernels.gemm_rotated(x, mat, rows)
                )

            x = arg((k,), jnp.float32) if m == 1 else arg((m, k), jnp.bfloat16)
            with wide_5120():
                code = jax.jit(project).lower(x, w, s).compile()
            yield {
                "topology": topology,
                "k": k,
                "m": m,
                "n": 5120,
                "temp_bytes": code.memory_analysis().temp_size_in_bytes,
            }


def parity():
    """Paired CPU Pallas interpreter check of rounding, with finite synthetic scales."""
    import jax
    import jax.numpy as jnp
    import numpy as np
    from bonsai_tpu import kernels

    if jax.default_backend() != "cpu":
        raise ValueError("select JAX_PLATFORMS=cpu for interpreter comparison")
    rng = np.random.default_rng(8489)
    n = 5120
    with patch.object(kernels, "INTERPRET", True):
        for k in (6144, 17408):
            codes = rng.integers(0, 3, (k // 4, n), dtype=np.uint8)
            for shift in (2, 4, 6):
                codes |= rng.integers(0, 3, (k // 4, n), dtype=np.uint8) << shift
            scales = rng.uniform(0.0005, 0.08, size=(k // 128, n)).astype(np.float16)
            mat = {"w": jnp.asarray(codes), "s": jnp.asarray(scales.view(np.int16))}
            for rows in (1, 32, 64):
                x = jnp.asarray(rng.standard_normal((rows, k), dtype=np.float32))

                def fresh(x, w, m=rows):
                    return kernels.gemv(x[0], w) if m == 1 else kernels.gemm(x, w)

                # Make distinct Python callables to force independent tracing.
                ref = np.asarray(jax.jit(lambda x, w, f=fresh: f(x, w))(x, mat))
                with wide_5120():
                    got = np.asarray(jax.jit(lambda x, w, f=fresh: f(x, w))(x, mat))
                assert np.isfinite(ref).all() and np.isfinite(got).all()
                diff = got.astype(np.float64) - ref
                yield {
                    "k": k,
                    "n": n,
                    "m": rows,
                    "outputs": got.size,
                    "bits_changed": int(
                        np.count_nonzero(got.view(np.uint32) != ref.view(np.uint32))
                    ),
                    "max_abs": float(np.abs(diff).max()),
                    "relative_l2": float(np.linalg.norm(diff) / np.linalg.norm(ref)),
                    "different_max_indices": int(
                        np.count_nonzero(got.argmax(-1) != ref.argmax(-1))
                    ),
                }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--topology", help="compile widened kernels only, e.g. v5e:1x1")
    mode.add_argument(
        "--parity",
        action="store_true",
        help="full-shape CPU Pallas interpreter comparison",
    )
    options = parser.parse_args()
    if not __debug__:
        parser.error("assertions required")
    result = (
        list(aot(options.topology))
        if options.topology
        else list(parity())
        if options.parity
        else report()
    )
    print(json.dumps(result, indent=2))
