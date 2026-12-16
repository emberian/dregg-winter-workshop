"""Match a Catgrad schedule to the released GGUF tensor directory using only Python 3.11+."""

import hashlib
import json
import struct
import sys
from collections import Counter
from pathlib import Path

PIN = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431"
GRAPH = Path(__file__).with_name("graph.json")


def header(path):
    # This reader is for one hash-pinned GGUF v3, never for arbitrary files.
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != PIN:
            raise ValueError("unexpected checkpoint")
        f.seek(0)

        def unpack(fmt):
            return struct.unpack("<" + fmt, f.read(struct.calcsize("<" + fmt)))

        def string():
            return f.read(unpack("Q")[0]).decode(errors="replace")

        def value(tag):
            if tag == 8:
                return string()
            if tag == 9:
                element, count = unpack("IQ")
                return [value(element) for _ in range(count)]
            return unpack("BbHhIif?__Qqd"[tag])[0]

        magic, version, nt, nm = unpack("4sIQQ")
        assert magic == b"GGUF" and version == 3
        meta = {string(): value(unpack("I")[0]) for _ in range(nm)}
        tensors = {}
        for _ in range(nt):
            name = string()
            dims = unpack("Q" * unpack("I")[0])
            dtype, _ = unpack("IQ")
            tensors[name] = (dims, dtype)
        assert len(meta) == nm and len(tensors) == nt
        return meta, tensors


def check(graph, meta, tensors):
    assert graph["gguf_sha256"] == PIN
    assert meta["general.architecture"] == "qwen35"
    for name, expected in {
        "block_count": 65,
        "nextn_predict_layers": 1,
        "embedding_length": 5120,
        "feed_forward_length": 17408,
        "attention.head_count": 24,
        "attention.head_count_kv": 4,
        "attention.key_length": 256,
        "attention.value_length": 256,
        "full_attention_interval": 4,
        "ssm.conv_kernel": 4,
        "ssm.state_size": 128,
        "ssm.group_count": 16,
        "ssm.time_step_rank": 48,
        "ssm.inner_size": 6144,
        "rope.dimension_count": 64,
        "rope.dimension_sections": [11, 11, 10, 0],
        "rope.freq_base": 10_000_000,
    }.items():
        assert meta["qwen35." + name] == expected, name
    assert abs(meta["qwen35.attention.layer_norm_rms_epsilon"] - 1e-6) < 1e-13
    assert len(meta["tokenizer.ggml.tokens"]) == graph["head"]["n"] == 248320
    assert meta["prism.hadamard.block_size"] == 1024
    assert meta["prism.hadamard.gdn_v_grouped"] is True
    assert meta["prism.hadamard.sign_widths"] == [5120, 6144, 17408]
    assert meta["prism.hadamard.inverse_weight_names"] == ["token_embd.weight"]
    used = {}
    for i, proj in enumerate([*graph["projections"], graph["head"]]):
        assert proj["index"] == i
        assert proj["name"] == "+".join(proj["names"])
        assert proj["n"] == sum(proj["widths"])
        for name, width in zip(proj["names"], proj["widths"], strict=True):
            assert name not in used
            used[name] = ((proj["k"], width), 143)
    assert len(used) == 401 and set(used) == set(meta["prism.hadamard.weight_names"])
    used["token_embd.weight"] = ((5120, 248320), 143)
    used["output_norm.weight"] = ((5120,), 0)
    assert len(graph["layers"]) == 64
    for i, layer in enumerate(graph["layers"]):
        assert layer["index"] == i
        assert layer["kind"] == ("attention" if i % 4 == 3 else "gdn")
        norms = {"attn_norm.weight": (5120,), "post_attention_norm.weight": (5120,)}
        if layer["kind"] == "gdn":
            norms.update(
                {
                    "ssm_alpha.weight": (5120, 48),
                    "ssm_beta.weight": (5120, 48),
                    "ssm_conv1d.weight": (4, 10240),
                    "ssm_dt.bias": (48,),
                    "ssm_a": (48,),
                    "ssm_norm.weight": (128,),
                }
            )
        else:
            norms.update({"attn_q_norm.weight": (256,), "attn_k_norm.weight": (256,)})
        for name, dims in norms.items():
            used[f"blk.{i}.{name}"] = (dims, 0)
    assert used == {k: v for k, v in tensors.items() if not k.startswith("blk.64.")}
    return Counter(dtype for _, dtype in used.values())


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B check.py MODEL.gguf")
    md, ts = header(Path(sys.argv[1]))
    counts = check(json.loads(GRAPH.read_bytes()), md, ts)
    print(
        f"verified checkpoint {PIN}: PTQ1_0={counts[143]}, F32={counts[0]}, excluded MTP={len(ts) - counts.total()}"
    )
