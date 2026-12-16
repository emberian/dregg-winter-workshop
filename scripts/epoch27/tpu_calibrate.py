"""Check CPU-side compiler predictions against the isolated v5e measurements."""

import json
import re
import sys
from pathlib import Path

import jax
import jax.numpy as jnp
import tpu_ternary
import tpu_u2
from jax.experimental import topologies


def inspect(spec, mode, m, k, n, bn):
    x = spec((m, k), jnp.int16)
    if mode in tpu_ternary.MODES:
        shape = {"s8": (k, n), "u2": (k // 128, 32, n), "ptq": (k // 128, 26, n)}[mode]
        w = spec(shape, jnp.int8 if mode == "s8" else jnp.uint8)
        s = None if mode == "s8" else spec((k // 128, n), jnp.int8)
        code = (
            jax.jit(tpu_ternary.project, static_argnames=["mode"])
            .lower(x, w, s, mode=mode)
            .compile()
        )
    else:
        assert mode == "fused"
        code = (
            jax.jit(tpu_u2.fused, static_argnames=["interpret", "bn"])
            .lower(
                x,
                spec((k // 512, 128, n), jnp.uint8),
                spec((k // 512, 4, n), jnp.int8),
                interpret=False,
                bn=bn,
            )
            .compile()
        )
    stats = code.memory_analysis()
    entry = code.as_text().partition("\nENTRY ")[2].split("\n}")[0]
    hints = [int(t) for t in re.findall(r'"estimated_cycles":"([0-9]+)"', entry)]
    assert entry
    return {
        "argument_bytes": stats.argument_size_in_bytes,
        "temp_bytes": stats.temp_size_in_bytes,
        "output_bytes": stats.output_size_in_bytes,
        "entry_cycle_sum": sum(hints) or None,
        "hint_count": len(hints),
        "custom_calls": entry.count(" custom-call("),
    }


def report(path):
    runs = json.loads(path.read_text())["runs"]
    d = topologies.get_topology_desc(platform="tpu", topology_name="v5e:1x1").devices[0]

    def spec(shape, dtype):
        return jax.ShapeDtypeStruct(
            shape, dtype, sharding=jax.sharding.SingleDeviceSharding(d)
        )

    seen = {}
    records = []
    for series in ("ternary", "fused", "wide"):
        assert runs[series][0]["jax"] == jax.__version__
        for row in runs[series]:
            if "median_ms" not in row:
                continue
            mode = row.get("mode", row.get("format"))
            m, k, n = (row[v] for v in ["m", "k", "n"])
            bn = row.get("bn") if mode == "fused" else None
            key = (mode, m, k, n, bn)
            if key not in seen:
                seen[key] = inspect(spec, *key)
            info = seen[key]
            for name in ("argument_bytes", "temp_bytes"):
                assert info[name] == row[name], (name, key, info, row)
            records.append(
                {
                    "series": series,
                    "mode": mode,
                    "m": m,
                    "k": k,
                    "n": n,
                    "bn": bn,
                    "silicon_us": round(row["median_ms"] * 1000, 5),
                    **info,
                }
            )
    return records


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    print(json.dumps(report(Path(sys.argv[1])), indent=2))
