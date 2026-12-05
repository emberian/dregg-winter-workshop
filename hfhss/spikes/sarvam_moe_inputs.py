"""Real inputs for `sarvam_moe_3proc`: the post-attention RMSNorm output of one Sarvam-30B layer (the MoE block's
input), with the stock checkpoint's own router decisions on those inputs.

Runs layers `0..L` of the FP8 checkpoint (dequantized per tensor, bf16 activations, the loader of
`moe_routing_capture.py`) on `--per-domain` tokens from each domain of the corpus, and hooks layer `L`'s
`post_attention_layernorm` output and its `mlp.gate` output. Writes
- `x_L{L}.f32`: `N x 4096` little-endian `f32`, the MoE inputs, domains in order;
- `x_L{L}.json`: domains, per-token domain index, token ids, and the stock router's top-k experts and weights.
The Rust bench reads `--x-file x_L{L}.f32`; `--route-check x_L{L}.json` compares its own reference selection with
the stock router's (same inputs, weights folded to integers at 2^20).

Usage: python3 sarvam_moe_inputs.py --model DIR --corpus corpus.json --layer 1 --per-domain 64 --out DIR
"""
import argparse
import gc
import json
import os
import sys

import numpy as np
import torch
from transformers import AutoConfig, AutoTokenizer
from transformers.dynamic_module_utils import get_class_from_dynamic_module

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from moe_routing_capture import Ckpt, build_layer  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--layer", type=int, default=1)
    ap.add_argument("--per-domain", type=int, default=64)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    dtype = torch.bfloat16
    config = AutoConfig.from_pretrained(args.model, trust_remote_code=True)
    if hasattr(config, "quantization_config"):
        del config.quantization_config
    config._attn_implementation = "sdpa"
    if args.layer < config.first_k_dense_replace:
        raise ValueError(f"layer {args.layer} is dense")
    LayerCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoEDecoderLayer", args.model)
    RotCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoERotaryEmbedding", args.model)
    ckpt = Ckpt(args.model)
    tok = AutoTokenizer.from_pretrained(args.model, trust_remote_code=True)
    with open(args.corpus) as f:
        corpus = json.load(f)
    names = sorted(corpus)
    seqs = []
    for name in names:
        ids = []
        for text in corpus[name]:
            ids.extend(tok(text, add_special_tokens=False)["input_ids"])
            if len(ids) >= args.per_domain:
                break
        if len(ids) < args.per_domain:
            raise ValueError(f"domain {name}: {len(ids)} tokens, fewer than {args.per_domain}")
        seqs.append(ids[: args.per_domain])
    seqs = torch.tensor(seqs, dtype=torch.long)  # one sequence per domain
    S, L = seqs.shape
    emb = ckpt.weight("model.word_embeddings.weight").to(dtype)
    h = emb[seqs]
    del emb
    rot = RotCls(config=config)
    pos = torch.arange(L).unsqueeze(0)
    cos, sin = rot(torch.zeros(1, L, config.hidden_size, dtype=dtype), pos)
    pe = (cos.expand(S, -1, -1), sin.expand(S, -1, -1))
    got = {}
    for i in range(args.layer + 1):
        layer = build_layer(LayerCls, config, i, ckpt, dtype)
        hooks = []
        if i == args.layer:
            hooks.append(layer.post_attention_layernorm.register_forward_hook(lambda _m, _i, o: got.__setitem__("x", o.detach().float().clone())))
            hooks.append(layer.mlp.gate.register_forward_hook(lambda _m, _i, o: got.__setitem__("route", (o[0].clone(), o[1].float().clone()))))
        with torch.no_grad():
            h = layer(h, attention_mask=None, position_ids=pos.expand(S, -1), position_embeddings=pe)[0]
        for hd in hooks:
            hd.remove()
        del layer
        gc.collect()
        print(f"layer {i} done", flush=True)
    x = got["x"].reshape(S * L, -1).numpy().astype("<f4")
    idx, w = got["route"]
    os.makedirs(args.out, exist_ok=True)
    x.tofile(os.path.join(args.out, f"x_L{args.layer}.f32"))
    meta = {
        "model": os.path.basename(os.path.normpath(args.model)),
        "layer": args.layer,
        "domains": names,
        "domain_of_token": [d for d in range(S) for _ in range(L)],
        "token_ids": seqs.reshape(-1).tolist(),
        "stock_topk": idx.reshape(S * L, -1).tolist(),
        "stock_weights": w.reshape(S * L, -1).tolist(),
        "x_abs_max": float(np.abs(x).max()),
    }
    with open(os.path.join(args.out, f"x_L{args.layer}.json"), "w") as f:
        json.dump(meta, f)
    print(f"wrote {S * L} inputs, max |x| {meta['x_abs_max']:.3f}", flush=True)


if __name__ == "__main__":
    main()
