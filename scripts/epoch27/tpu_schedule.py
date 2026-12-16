"""Audit the scheduled v5e HLO of all four whole-model programs.

Run JAX_PLATFORMS=cpu python -B tpu_schedule.py shapes.json > schedule.json
where tpu_compile.py compile works. Plain stdout contains just one JSON report.
Widths, counts and logical sizes are from HLO. No TPU execution is implied.
"""

import io
import json
import math
import re
import sys
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from pathlib import Path

# Fail on new lowering patterns rather than misclassifying a relayout as a direct load.
INST = re.compile(r"^  (?:ROOT )?%([^ ]+) = (.+?) ([-_a-z0-9]+)\(([^)]*)\)")
OP = re.compile(r"%([\w.\-]+)")
TARGET = re.compile(r'custom_call_target="([^"]+)"')
ARRAY = re.compile(r"^(\w+)\[([\d,]*)\]")
PARAM = re.compile(r"""params(?:\['layers'\]\[(\d+)\])?\['(\w+)'\]\['([ws])'\]""")
TYPES = {
    "pred": 1,
    "u8": 1,
    "s8": 1,
    "s16": 2,
    "u16": 2,
    "bf16": 2,
    "s32": 4,
    "u32": 4,
    "f32": 4,
}


def array(shape):
    dtype, dims = ARRAY.match(shape).groups()
    return dtype, tuple(int(x) for x in dims.split(",") if x)


def size(shape):
    dtype, dims = array(shape)
    return TYPES[dtype] * math.prod(dims)


def instructions(text):
    assert "is_scheduled=true" in text.splitlines()[0]
    entry = text.split("\nENTRY ")
    assert len(entry) == 2
    for line in entry[1].split("\n}")[0].splitlines()[1:]:
        if not line.strip():
            continue
        m = INST.match(line)
        if not m:
            raise ValueError(f"cannot parse HLO: {line[:100]}")
        name, shape, op, args = m.groups()
        if op == "custom-call":
            op = TARGET.search(line)[1]
        yield name, shape, op, OP.findall(args), line


def inspect(text):
    order, shapes, kind, inputs, labels = {}, {}, {}, {}, {}
    users = defaultdict(list)
    scoped = 0
    for j, (name, shape, op, args, line) in enumerate(instructions(text)):
        assert name not in order
        order[name], shapes[name], kind[name], inputs[name] = j, shape, op, args
        for arg in args:
            assert arg in order
            users[arg].append(name)
        if op == "parameter" and (m := PARAM.search(line.replace("\\", ""))):
            i, role, port = m.groups()
            labels[name] = (int(i) if i else 64, role, port)
        if op == "tpu_custom_call":
            for n in re.findall(
                r'"memory_space":"1","offset":"\d+","size":"(\d+)"', line
            ):
                scoped = max(scoped, int(n))
    assert len(labels) == 514 and len(set(labels.values())) == 514
    calls = defaultdict(dict)
    routes = defaultdict(Counter)
    # At the compiler-visible level, require each packed matrix and scale
    # to have a single consumer, optionally via asynchronous slice/copy DMA.
    windows = []
    for name, (layer, role, port) in labels.items():
        route = users[name]
        assert route and len(set(map(kind.get, route))) == 1
        path = kind[route[0]]
        assert path in ("copy-start", "slice-start", "tpu_custom_call")
        if path == "tpu_custom_call":
            (call,) = route
        else:
            done = []
            for start in route:
                (end,) = users[start]
                assert kind[end] == path.replace("-start", "-done")
                assert (
                    "S(1)" in shapes[end]
                    and array(shapes[end])[0] == array(shapes[name])[0]
                )
                done.append(end)
                windows.append((port, order[start], order[end], size(shapes[end])))
            assert sum(size(shapes[end]) for end in done) == size(shapes[name])
            if path == "slice-start":
                concat = {n for end in done for n in users[end]}
                (merged,) = concat
                assert kind[merged] == "ConcatBitcast" and set(inputs[merged]) == set(
                    done
                )
                assert array(shapes[merged]) == array(shapes[name])
                (call,) = users[merged]
            else:
                (only,) = done
                (call,) = users[only]
        assert kind[call] == "tpu_custom_call" and port not in calls[call]
        calls[call][port] = name
        entry = "direct" if path == "tpu_custom_call" else path.removesuffix("-start")
        routes[port][entry + "_parameters"] += 1
        routes[port][entry + "_bytes"] += size(shapes[name])
    actual = []
    for call in sorted(calls, key=order.get):
        w, s = calls[call]["w"], calls[call]["s"]
        layer, role, _ = labels[w]
        assert labels[s] == (layer, role, "s")
        typ, (g, n) = array(shapes[s])
        assert typ == "s16" and array(shapes[w]) == ("u8", (32 * g, n))
        assert array(shapes[inputs[call][-2]]) == array(shapes[w])
        assert array(shapes[inputs[call][-1]]) == array(shapes[s])
        actual.append((layer, role))
    expected = []
    for i in range(64):
        expected.extend(
            (i, r)
            for r in ("qkv" if i % 4 == 3 else "qkvz", "out", "ffn_gu", "ffn_down")
        )
    assert actual == [*expected, (64, "head")]
    ops = Counter(kind.values())
    # Sum scheduled transfer payloads, ignoring tile padding, repeated
    # reads inside loops/kernels and non-DMA loads such as direct weights.
    explicit = Counter()
    outside = Counter()
    for name, op in kind.items():
        if op in ("copy-done", "slice-done"):
            dest = "vmem" if "S(1)" in shapes[name] else "other"
            explicit[f"{op.removesuffix('-done')}_to_{dest}"] += size(shapes[name])
            if dest == "other":
                outside[shapes[name].split("{", 1)[0]] += 1
    indices = [order[n] for n in calls]
    dma = {}
    for port in ("w", "s"):
        events = Counter()
        spans = Counter()
        for p, start, end, amount in windows:
            if port == p:
                events[start] += amount
                events[end] -= amount
                spans[sum(start < i < end for i in indices)] += 1
        peak = live = 0
        for t in sorted(events):
            live += events[t]
            peak = max(peak, live)
        assert live == 0
        dma[port] = {
            "projection_calls_strictly_between_start_and_done": dict(
                sorted(spans.items())
            ),
            "peak_outstanding_logical_bytes": peak,
        }
    return {
        "entry_instructions": len(order),
        "entry_counts": {
            op: ops[op]
            for op in [
                "fusion",
                "while",
                "copy",
                "concatenate",
                "copy-start",
                "slice-start",
                "tpu_custom_call",
            ]
        },
        "projection_calls_in_order": len(calls),
        "other_mosaic_calls": ops["tpu_custom_call"] - len(calls),
        "packed_routes": dict(routes),
        "packed_dma": dma,
        "explicit_dma_logical_bytes": dict(explicit),
        "non_vmem_dma_by_shape": dict(outside),
        "packed_weight_and_scale_bytes": sum(size(shapes[n]) for n in labels),
        "largest_scoped_vmem_region": scoped,
        "projection_results_in_space_1": sum("S(1)" in shapes[n] for n in calls),
    }


def main(path):
    import tpu_compile

    data = {}

    def observe(name, code):
        data[name] = inspect(code.as_text())
        cost = code.cost_analysis()
        if isinstance(cost, list):
            (cost,) = cost
        data[name]["xla_bytes_accessed_hint"] = (
            int(cost["bytes accessed"]) if "bytes accessed" in cost else None
        )

    out = io.StringIO()
    with redirect_stdout(out):
        tpu_compile.compile_all(path, observe)
    report = json.loads(out.getvalue())
    assert list(report["programs"]) == list(data)
    report["interpretation"] = [
        "All 257 packed weight/scale pairs reach Mosaic in 64-layer order through direct operands or copy/slice DMA and concatenation only. No visible full weight unpack before Mosaic.",
        "Entry order supplies scheduling opportunities, not actual overlap, wall time or DMA bandwidth. Only entry operations are counted. Pallas bodies and loop iterations are opaque.",
        "DMA payload is the logical unpadded destination size at done. Outstanding bytes count start-to-done intervals only, not live buffers after done or allocator high-water marks.",
        "S(1) denotes VMEM. XLA bytes-accessed is a compiler hint, not a measured HBM traffic figure.",
    ]
    for name, stats in data.items():
        report["programs"][name]["schedule"] = stats
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]))
