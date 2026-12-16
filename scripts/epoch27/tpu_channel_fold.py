"""C127 verifier: project centered digits into every surviving prime at once.

The host precomputes byte weights from a verifier probe after the output
is fixed. One int8 matrix product computes all probe/target-prime pairs for
one source digit. Device output is in Montgomery representation, ready for
fwd_r. This only measures the channel projection *before* that transform.
See folded.rs, switch_at(), and the independent scalar oracle below.
"""

import argparse
import json
import re
import time
from pathlib import Path

import jax
import jax.numpy as jnp
import numpy as np
from ring_check import primes

CAP = 18432
K = 128
PROBES = 7
LEVELS = (10, 8, 6)


def table(pull, targets, padded):
    # Incorporate 256^t, Montgomery R = 2^64 and 256^4 for reduction in the coefficients. Splitting
    # AFTER reducing modulo q makes all four limbs signed bytes.
    tables = []
    for q in targets:
        assert q % 256 == 1 and 2**29 < q < 2**30
        factor = np.array([pow(2, 96 + 8 * t, q) for t in range(4)], dtype=np.int64)
        coeff = (pull[:, None, :] % q) * factor[None, :, None] % q
        digits = []
        for _ in range(4):
            digits.append(coeff.astype(np.int8))
            coeff = (coeff + 128) >> 8
        assert not np.any(coeff)
        tables.append(np.stack(digits))
    if padded:
        # Put eight channels in a 128-lane row group. The last is a
        # dummy, not an extra security challenge.
        return np.pad(
            np.stack(tables), ((0, 0), (0, 0), (0, 1), (0, 0), (0, 0))
        ).reshape(-1, 4 * K)
    return np.stack(tables, axis=1).reshape(-1, 4 * K)


def tap(coef, words, prime, *, padded):
    # abs(words) < 2^29. Signed radix-256 digits with centered carries.
    digits = []
    for _ in range(4):
        digits.append(words.astype(jnp.int8))
        words = (words + 128) >> 8
    # The inner dimension is 512. Partial sums are bounded by 2^23.
    partial = jax.lax.dot_general(
        coef,
        jnp.concatenate(digits, axis=0),
        (((1,), (0,)), ((), ())),
        preferred_element_type=jnp.int32,
    )
    if padded:
        partial = partial.reshape((prime.shape[0], 4, PROBES + 1, -1))
    else:
        partial = partial.reshape((4, prime.shape[0], -1))
    # Every Fast30 prime here is 1 mod 256. For x = 256 h + l,
    # x/256 = h - l*(q-1)/256 (mod q). The added q keeps this
    # positive even at l=255 and h=-32768. Since |partial| <= 2^23,
    # each updated accumulator stays below q+2^23 by induction.
    q = (prime[:, None, None] if padded else prime[:, None]).astype(jnp.int32)
    acc = 0
    for i in range(4):
        x = (partial[:, i] if padded else partial[i]) + acc
        acc = (x >> 8) + q - (x & 255) * (q >> 8)
    return jnp.minimum(acc.astype(jnp.uint32), (acc - q).astype(jnp.uint32))


def compile_tap(device, level, padded):
    sh = jax.sharding.SingleDeviceSharding(device)
    n = level - 2

    def arg(shape, dtype):
        return jax.ShapeDtypeStruct(shape, dtype, sharding=sh)

    lowered = jax.jit(lambda c, x, p: tap(c, x, p, padded=padded)).lower(
        arg((n * 4 * (PROBES + int(padded)), 4 * K), jnp.int8),
        arg((K, CAP), jnp.int32),
        arg((n if padded else n * PROBES,), jnp.uint32),
    )
    text = lowered.as_text()
    dot = [x.strip() for x in text.splitlines() if "stablehlo.dot_general" in x]
    assert len(dot) == 1 and dot[0].count("xi8>") == 2 and "xi32>" in dot[0]
    assert "xi64>" not in text and "xf32>" not in text
    code = lowered.compile()
    stats = code.memory_analysis()
    # As in zkml-research tpuperf/inspect_hlo.py, count only entry
    # instructions, never nested fusion bodies. These are compiler hints.
    hlo = code.as_text()
    entry = hlo.partition("\nENTRY ")[2].split("\n}")[0]
    estimates = [int(c) for c in re.findall(r'"estimated_cycles":"([0-9]+)"', entry)]
    print(
        json.dumps(
            {
                "level": level,
                "dot": dot[0],
                "temp_bytes": stats.temp_size_in_bytes,
                "outputs": stats.output_size_in_bytes,
                "entry_cycle_hints": sum(estimates) or None,
                "entry_copy_ops": entry.count(" copy("),
                "device_ops": [
                    x.strip()[:160]
                    for x in hlo.splitlines()
                    if " convolution(" in x or " dot(" in x
                ][:3],
            }
        ),
        flush=True,
    )
    return code


def main(opt):
    if opt.topology:
        from jax.experimental import topologies

        device = topologies.get_topology_desc(
            platform="tpu", topology_name=opt.topology
        ).devices[0]
    else:
        device = jax.devices(opt.platform)[0]
    padded = opt.layout == "padded" or (
        opt.layout == "auto" and "v5 lite" in device.device_kind.lower()
    )
    print(
        json.dumps(
            {
                "device": device.device_kind,
                "layout": "padded" if padded else "flat",
                "version": jax.__version__,
                "mode": "compile-only"
                if opt.topology
                else ("fixture" if opt.fixture else "synthetic"),
            }
        )
    )
    rng = np.random.default_rng(1601226)  # known test coins, never a real verifier
    ps = primes(1024, 10)
    count = 0
    trials = []
    for i, level in enumerate(LEVELS):
        code = compile_tap(device, level, padded)
        if opt.topology:
            continue
        if opt.fixture:
            w = np.fromfile(opt.fixture / f"{i}.weights", np.int8).reshape(K, 64)
        else:
            w = rng.integers(-1, 2, size=(K, 64), dtype=np.int8)
        assert np.abs(w.astype(np.int32)).max() <= 1
        r = rng.integers(-(1 << 19), 1 << 19, size=(PROBES, 64), dtype=np.int64)
        pull = r @ w.astype(np.int64).T
        assert np.abs(pull).sum(axis=1).max() <= 1 << 33
        targets = ps[: level - 2]
        coef = table(pull, targets, padded)
        c, p = jax.device_put(
            (
                coef,
                np.repeat(np.array(targets, dtype=np.uint32), 1 if padded else PROBES),
            ),
            device,
        )
        for j, q in enumerate(ps[:level]):
            if opt.fixture:
                x = np.fromfile(opt.fixture / f"{i}-{j}.digits", "<i4").reshape(K, CAP)
            else:
                x = rng.integers(-(q // 2), q // 2 + 1, size=(K, CAP), dtype=np.int32)
            assert x.min() >= -(q // 2) and x.max() <= q // 2
            arg = jax.device_put(x, device)
            got = np.asarray(code(c, arg, p)).reshape(len(targets), -1, CAP)
            if padded:
                assert not np.any(got[:, PROBES:])
                got = got[:, :PROBES]
            # Signed 64-bit oracle is exact at this L1. Reduce before
            # multiplying by the Montgomery radix to avoid wrap.
            folded = pull @ x.astype(np.int64)
            for z, t in enumerate(targets):
                expected = (folded % t) * pow(2, 64, t) % t
                np.testing.assert_array_equal(got[z], expected)
            count += got.size
            if opt.reps:
                times = []
                for _ in range(opt.reps):
                    start = time.perf_counter()
                    jax.block_until_ready(code(c, arg, p))
                    times.append(1e3 * (time.perf_counter() - start))
                trials.append(float(np.median(times)))
    if not opt.topology:
        assert count == sum(l * (l - 2) for l in LEVELS) * PROBES * CAP
        print(
            json.dumps(
                {
                    "checked": count,
                    "reps": opt.reps,
                    "sum_median_ms": sum(trials) if trials else None,
                }
            )
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--platform", choices=["cpu", "tpu"])
    mode.add_argument("--topology")
    parser.add_argument("--layout", choices=["flat", "padded", "auto"], default="auto")
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--reps", type=int, default=0)
    args = parser.parse_args()
    if (
        not __debug__
        or args.reps < 0
        or (args.topology and (args.reps or args.fixture))
    ):
        parser.error("require assertions; --topology only compiles")
    main(args)
