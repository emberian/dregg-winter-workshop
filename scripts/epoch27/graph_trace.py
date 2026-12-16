"""Join Catgrad's declared dataflow to a real, instrumented 27B run.

Run graph_trace.rs into a new private trace.tsv on the build host. Then
python3 -B graph_trace.py trace.tsv --graph bonsai_catgrad/graph.json > report.json
Compare to docs/notes/epoch27-graph-trace.json. Standard library only.
This is a differential regression oracle, not a protocol for hostile traces.
"""

import argparse
import copy
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431"
TIP = "71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691"
PROMPT = [760, 6511, 314, 9338, 369]
DRAWS = [11751, 13, 248046, 198, 248045]


def require(condition, label):
    if not condition:
        raise ValueError(label)


def digest(*items):
    return hashlib.sha256(
        json.dumps(items, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def word(s):
    require(re.fullmatch("[0-9a-f]{64}", s) is not None, "expected digest")
    return s


def graph_check(g):
    """Check both the graph topology and the manifest's aliases for each wire."""
    require(g["schema"] == 1 and g["gguf_sha256"] == MODEL, "checkpoint")
    blocks = g["layers"]
    projections = g["projections"] + [g["head"]]
    require(len(blocks) == 64 and len(g["projections"]) == 256, "complete trunk")
    tokens, pos = g["token_input"], g["position_input"]
    for k, base, bound in [
        ("inputs", [tokens, pos], "state_in"),
        ("outputs", [g["token_output"], g["position_output"]], "state_out"),
    ]:
        expected = base + [v for layer in blocks for v in layer[bound]]
        require(g[k] == expected and len(set(expected)) == 130, "ordered interface")

    made = set(g["inputs"])
    ops = iter(g["ops"])

    def take(label, i, inputs, outputs, index=None):
        op = next(ops, None)
        require(
            op is not None and op["op"] == label and op["layer"] == i, "operation order"
        )
        require(op.get("index") == index, "projection order")
        require(
            op["inputs"] == inputs and op["outputs"] == outputs, "shared wire " + label
        )
        require(all(type(t) is int and t >= 0 for t in inputs + outputs), "wire number")
        require(all(t in made for t in inputs), "read before write")
        for t in outputs:
            require(t not in made, "multiple producers")
            made.add(t)

    def mat(j, i, role):
        p = projections[j]
        require((p["index"], p["layer"], p["kind"]) == (j, i, role), "projection port")
        require(
            p["names"] == p["name"].split("+")
            and len(p["names"]) == len(p["widths"])
            and sum(p["widths"]) == p["n"],
            "fusion",
        )
        take("rotate", i, [p["input"]], [p["rotated_input"]])
        take("project", i, [p["rotated_input"]], [p["output"]], j)
        return p["output"]

    x = blocks[0]["input"]
    take("embed", None, [tokens], [x])
    take("advance_position", None, [pos, tokens], [g["position_output"]])
    counts = {"gdn": 0, "attention": 0}
    for i, l in enumerate(blocks):
        kind = l["kind"]
        require(
            kind in counts
            and l["slot"] == counts[kind]
            and l["index"] == i
            and l["input"] == x,
            "state slot or skip",
        )
        counts[kind] += 1
        require(len(l["state_in"]) == len(l["state_out"]) == 2, "state arity")
        p, q, r, s = projections[4 * i : 4 * i + 4]
        take("pre_norm", i, [x], [p["input"]])
        first = mat(4 * i, i, "mixer_in")
        branch = [p["input"], first] if kind == "gdn" else [first]
        take(kind, i, [*branch, *l["state_in"], pos], [q["input"], *l["state_out"]])
        second = mat(4 * i + 1, i, "mixer_out")
        take("mixer_residual", i, [x, second], [l["mid"]])
        take("post_norm", i, [l["mid"]], [r["input"]])
        pair = mat(4 * i + 2, i, "gate_up")
        take("swiglu", i, [pair], [s["input"]])
        down = mat(4 * i + 3, i, "down")
        take("ffn_residual", i, [l["mid"], down], [l["output"]])
        x = l["output"]
    require(counts == {"gdn": 48, "attention": 16}, "model geometry")
    take("readout_norm", None, [x], [g["head"]["input"]])
    logits = mat(256, None, "head")
    take("greedy", None, [logits], [g["token_output"]])
    require(next(ops, None) is None, "extra op")
    return projections


def join(g, lines):
    mats = graph_check(g)
    rows = iter(lines)

    def read(label):
        row = next(rows, [])
        require(row and row[0] == label, "expected " + label)
        return row[1:]

    for i, l in enumerate(g["layers"]):
        index, kind, first, ffn = read("layer")
        require((int(index), kind) == (i, l["kind"]), "runtime mixer kind")
        require(
            mats[4 * i]["widths"] == json.loads(first)
            and mats[4 * i + 2]["widths"] == json.loads(ffn),
            "GGUF group widths",
        )

    passes = []
    plan = digest("epoch27/catgrad-static/v1", g)
    previous = plan
    for t, token in enumerate(DRAWS):
        start = 0 if t == 0 else t + 4
        ids = PROMPT if t == 0 else [DRAWS[t - 1]]
        step, count, h = read("embed")
        require((int(step), int(count)) == (t, len(ids)), "prefill length")
        # Boundary values are BLAKE3 digests of entire row-major f32 arrays.
        # Position, IDs and previous digest bind the repeated graph instances.
        wires = {g["layers"][0]["input"]: word(h)}
        for i, p in enumerate(mats):
            step, slot, count, k, n, name, x, y, res, plain = read("project")
            expected = (t, i, 1 if i == 256 else len(ids), p["k"], p["n"], p["name"])
            require(
                (int(step), int(slot), int(count), int(k), int(n), name) == expected,
                "live projection",
            )
            wires[p["rotated_input"]] = word(x)
            wires[p["output"]] = word(y)
            if i % 4 == 1:
                require(plain == "-", "opaque mixer")
            else:
                wires[p["input"]] = word(plain)
            if i % 4 in (1, 3):
                l = g["layers"][i // 4]
                wires[l["mid" if i % 4 == 1 else "output"]] = word(res)
            else:
                require(res == "-", "unexpected residual")
        step, pos, end, nxt, ah, lh, logits = read("draw")
        require(
            (int(step), int(pos), int(end), int(nxt))
            == (t, start, start + len(ids), token),
            "token sequence or cursor",
        )
        require(wires[g["head"]["output"]] == logits, "sampled logits")
        require(len(wires) == 1 + 257 * 2 + 193 + 128, "covered wire count")
        previous = digest(
            "epoch27/catgrad-step/v1",
            previous,
            start,
            ids,
            token,
            word(ah),
            word(lh),
            sorted(wires.items()),
        )
        passes.append(
            {
                "position": start,
                "rows": len(ids),
                "token": token,
                "wire_digests": len(wires),
                "chained_sha256": previous,
            }
        )
    pin, act, tip, x, y, logits = read("checked")
    require(
        tip == TIP and (int(x), int(y), int(logits)) == (19464192, 35094528, 1241600),
        "differential transcript",
    )
    require(next(rows, None) is None, "trailing record")
    return {
        "model_sha256": MODEL,
        "graph_pin": plan,
        "portable_plan_blake3": word(pin),
        "transcript": tip,
        "prompt": PROMPT,
        "passes": passes,
        "serial_trunk_calls": 1280,
        "serial_head_calls": 5,
        "serial_trunk_projection_rows": 2304,
        "gdn_layers": 48,
        "attention_layers": 16,
        "batch": {
            "trunk_calls": 256,
            "activation_blake3": word(act),
            "equal_binary32_words": {
                "rotated_trunk_inputs": int(x),
                "trunk_outputs": int(y),
                "rotated_head_inputs": 5120 * 5,
                "logits": int(logits),
            },
            "final_state_bit_eq_including_gdn_conv_kv_position": True,
        },
        "trace_pin": digest(
            "epoch27/catgrad-join/v1", previous, pin, act, tip, x, y, logits
        ),
    }


def controls(g, lines, expected):
    """Separate structural failures from changed (otherwise well-formed) hashes."""
    failed = {}

    def reject(label, mutate, *, wire_digest=False):
        graph = copy.deepcopy(g)
        records = copy.deepcopy(lines)
        mutate(graph, records)
        try:
            got = join(graph, records)
        except ValueError as err:
            require(not wire_digest, "digest control hit structural check")
            failed[label] = str(err)
        else:
            require(wire_digest and got["trace_pin"] != expected, "undetected " + label)
            failed[label] = "trace pin changed"

    def op(graph, name):
        return next(v for v in graph["ops"] if v["op"] == name and v["layer"] == 37)

    def skip(graph, _):
        op(graph, "ffn_residual")["inputs"][0] = graph["layers"][37]["input"]

    def state(graph, _):
        op(graph, "gdn")["inputs"][2] = graph["layers"][36]["state_in"][0]

    def split(graph, _):
        ports = graph["projections"][4 * 37 + 2]["widths"]
        ports[0] += 1
        ports[1] -= 1

    def swap(_, records):
        i = 65 + 37 * 4
        records[i : i + 2] = records[i : i + 2][::-1]

    def sub(_, records):
        # Same role, dimensions and number of rows at a different layer.
        records[65 + 37 * 4][6] = records[65 + 36 * 4][6]

    def omitted(_, records):
        del records[65 + 37 * 4 : 65 + 38 * 4]

    def output(_, records):
        records[-2][4] = "248044"

    def swapped_head(_, records):
        records[-3][8] = records[65 + 256][8]

    def altered_boundary(_, records):
        # A synthetic trace can change a digest; only an independently
        # trusted reference pin, or re-execution, detects that change.
        records[65 + 37 * 4 + 3][9] = "0" * 64

    reject("rewired_skip", skip)
    reject("aliased_state", state)
    reject("same_total_different_fusion", split)
    reject("swapped_calls", swap)
    reject("same_shape_wrong_weight", sub)
    reject("omitted_layer", omitted)
    reject("last_token", output)
    reject("old_head_digest", swapped_head)
    reject("wrong_residual_digest", altered_boundary, wire_digest=True)
    return failed


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("trace", type=Path)
    cmd.add_argument(
        "--graph", type=Path, default=HERE / "bonsai_catgrad" / "graph.json"
    )
    cmd.add_argument(
        "--check",
        type=Path,
        help="Require equality to independently pinned JSON report",
    )
    args = cmd.parse_args()
    lines = [s.split("\t") for s in args.trace.read_text().splitlines()]
    graph = json.loads(args.graph.read_text())
    result = join(graph, lines)
    result["negative_controls"] = controls(graph, lines, result["trace_pin"])
    result["scope"] = (
        "Local differential test on Ternary Bonsai 2.5 27B PTQ1_0 MTP with draft disabled. "
        "The Rust engine executed both runs, using ColMaxNorm7, 10-bit activations, ChunkBuf W=8. "
        "Catgrad supplies a typed schedule and shared ports. Names, fusion widths, shape, ordering, "
        "skip and state wiring were checked against the graph. BLAKE3 f32 digests cover each "
        "embedding, ordered residual, rotated input, projection output and unrotated input except "
        "the 64 mixer outputs before rotation. Reconstructed residuals matched engine activation "
        "hashes. RMS norms and SwiGLU inputs were recomputed using the same primitives. "
        "Mixer internals are opaque. The complete final state except MTP was compared across "
        "schedules inside the process. No per-layer state snapshots or private traces are included. "
        "A digest alone cannot authenticate computation by a malicious provider."
    )
    if args.check:
        require(result == json.loads(args.check.read_text()), "pinned report mismatch")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
