"""C127 plaintext-weight, encrypted-residue GEMM on one TPU core.

Put zkml-research/notes/tpu-perf on PYTHONPATH or copy tpu_matrix_fhe
beside this script. Run with --platform tpu --reps 10. Each case is one
prime and one ciphertext component. The duration excludes input packing,
compilation, transfer, host verification and the rest of the FHE circuit.
"""

import argparse
import json
import sys
from pathlib import Path
from statistics import median
from time import perf_counter

import jax
import numpy as np

sys.path.append(str(Path.cwd()))
from tpu_matrix_fhe.arith30 import primes_30bit
from tpu_matrix_fhe.kernels import (
    make_gemm_pt30_pallas,
    make_gemm_pt30_xla,
)


def emit(**fields):
    print(json.dumps(fields), flush=True)


def inputs(k, n, points, rng, p):
    padded = max(128, k)
    w = np.zeros((n, padded), np.int8)
    w[:, :k] = rng.integers(-128, 128, (n, k), np.int8)
    w[0, :k], w[-1, :k] = -128, 127
    x = rng.integers(0, p, (padded, points), np.int32)
    x[:, :3] = np.array([0, p - 1, p // 2], np.int32)
    x[k:] = 0
    # Avoid a full-size int64 copy of the largest matrix.
    limbs = np.empty((5, padded, points), np.int8)
    for i in range(5):
        for j in range(0, padded, 256):
            limbs[i, j : j + 256] = (x[j : j + 256] >> (7 * i)) & 127
    return w, x, limbs


def validate(w, x, got, k, rng, p):
    n, points = len(w), x.shape[1]
    assert got.dtype == np.int32 and got.shape == (n, points)
    assert got.min() >= 0 and got.max() < p
    if k <= 512:
        # Integers and all partial sums here are below 2^53 in magnitude.
        assert k * 128 * (p - 1) < 2**53
        ref = (w.astype(np.float64) @ x.astype(np.float64)).astype(np.int64) % p
        np.testing.assert_array_equal(ref, got)
        return "all"
    # Twelve full columns and eight independent signs over all coordinates.
    # Include the extreme inputs and the very last column.
    assert n * k * 128 * (p - 1) < 2**63
    cols = np.r_[
        0, 1, 2, points - 1, rng.choice(np.arange(3, points - 1), 8, replace=False)
    ]
    expected = (w.astype(np.int64) @ x[:, cols]) % p
    np.testing.assert_array_equal(expected, got[:, cols])
    signs = rng.integers(0, 2, (8, n), np.int64) * 2 - 1
    projected = signs @ w
    for i in range(0, points, 2048):
        sl = slice(i, i + 2048)
        np.testing.assert_array_equal(
            (projected @ x[:, sl]) % p, (signs @ got[:, sl]) % p
        )
    return "12_columns_8_signs"


def run_case(device, label, k, n, points, args):
    rng = np.random.default_rng(20261216 + k)
    p = primes_30bit(1024, 1)[0]
    w, x, limbs = inputs(k, n, points, rng, p)
    # The Pallas implementation uses a float quotient estimator with
    # an exact correction. These bounds cover its input domain.
    assert k * 128 < 2**22 and k * 128 * 127 <= 2**30 - 2**24
    pair = jax.block_until_ready(jax.device_put((w, limbs), device))
    first = None
    errors = 0
    for name in ("xla", "pallas"):
        fields = {
            "case": label,
            "k": k,
            "n": n,
            "padded_k": w.shape[1],
            "points": points,
            "p": p,
            "backend": name,
            "device": device.device_kind,
        }
        try:
            if name == "xla":
                op = make_gemm_pt30_xla(p)
            else:
                op = make_gemm_pt30_pallas(
                    p,
                    bn=min(256, n),
                    bp=256,
                    bk=min(512, w.shape[1]),
                    interpret=device.platform == "cpu",
                )
            compiled = jax.jit(op).lower(*pair).compile()
            result = jax.block_until_ready(compiled(*pair))
            times = []
            for _ in range(args.reps):
                start = perf_counter()
                result = jax.block_until_ready(compiled(*pair))
                times.append((perf_counter() - start) * 1000)
            got = np.asarray(result)
            if first is None:
                checks = validate(w, x, got, k, rng, p)
                first = got
            else:
                assert np.array_equal(first, got)
                checks = "every_output_matches_independently_checked_xla"
            emit(
                **fields,
                ok=True,
                checks=checks,
                words=got.size,
                kernel_ms=times,
                median_ms=median(times),
                min_ms=min(times),
            )
        except Exception as exc:  # noqa: BLE001 - preserve other timings, exit nonzero
            emit(**fields, ok=False, error=repr(exc)[:1200])
            errors += 1
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--platform", choices=["cpu", "tpu"], default="tpu")
    parser.add_argument("--reps", type=int, default=10)
    parser.add_argument(
        "--small", action="store_true", help="reduced dimensions for CPU smoke tests"
    )
    args = parser.parse_args()
    if args.reps < 1 or not __debug__:
        parser.error("require assertions and --reps >= 1")
    device = jax.devices(args.platform)[0]
    assert device.platform == args.platform
    emit(
        platform=device.platform,
        device=device.device_kind,
        jax=jax.__version__,
        reps=args.reps,
        reduced=args.small,
    )
    points = 256 if args.small else 18432
    width = 512 if args.small else 5120
    cases = (("gate_up", 64, 256), ("down", 128, 64), ("square", width, width))
    errors = sum(run_case(device, name, k, n, points, args) for name, k, n in cases)
    emit(success=errors == 0, errors=errors, cases=len(cases))
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
