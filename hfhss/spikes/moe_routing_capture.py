"""Capture the router decisions of a stock MoE checkpoint (Sarvam-30B, FP8 release) over a multi-domain corpus.

Cleartext measurement for the probe-moe lane (notes/probe-moe-routing.md). The model runs layer by layer: every
decoder layer is built from the checkpoint's own modeling code, its weights are loaded (FP8 weights dequantized with
their per-tensor `weight_scale`, activations kept in bf16), all hidden states go through it, the router outputs are
recorded with a forward hook on `mlp.gate`, and the layer is freed. Peak memory is one layer plus the hidden states.

The run checkpoints the hidden states after every layer (`resume.pt`) and resumes from there, so a kill on a shared
box costs one layer.

Checks that refuse to produce data:
  * every parameter of every built module is loaded from the checkpoint, and every checkpoint tensor of the layer is
    used or is a scale tensor (no default-initialised weights);
  * `--selftest`: the streamed forward over the first two layers matches the checkpoint's own `SarvamMoEModel` forward
    (built with two layers, same weights) on one sequence;
  * per-domain perplexity must stay below --max-ppl (a broken dequantisation gives hundreds; the selftest cannot see
    a wrong scale, because both sides use the same loader); a scale tensor on a non-FP8 weight is refused.

Usage (on a CPU box with ~12 GB free):
  python moe_routing_capture.py --model <dir> --corpus corpus.json --out <dir> --tokens-per-domain 24000 [--selftest]
"""

import argparse
import gc
import json
import math
import os
import time

import numpy as np
import torch
from safetensors import safe_open
from transformers import AutoConfig, AutoTokenizer
from transformers.dynamic_module_utils import get_class_from_dynamic_module

SCALE_SUFFIXES = (".weight_scale", ".input_scale")


def rss_gb():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE") / 1e9


class Ckpt:
    def __init__(self, model_dir):
        self.dir = model_dir
        with open(os.path.join(model_dir, "model.safetensors.index.json")) as f:
            self.map = json.load(f)["weight_map"]
        self.handles = {}

    def _h(self, shard):
        if shard not in self.handles:
            self.handles[shard] = safe_open(os.path.join(self.dir, shard), framework="pt")
        return self.handles[shard]

    def raw(self, key):
        return self._h(self.map[key]).get_tensor(key)

    def has(self, key):
        return key in self.map

    def keys_with_prefix(self, prefix):
        return [k for k in self.map if k.startswith(prefix)]

    def weight(self, key):
        t = self.raw(key)
        skey = key[: -len(".weight")] + ".weight_scale" if key.endswith(".weight") else None
        if t.dtype != torch.float8_e4m3fn and skey is not None and self.has(skey):
            raise ValueError(f"{key} is {t.dtype} but has a scale tensor {skey}")
        if t.dtype == torch.float8_e4m3fn:
            skey = key[: -len(".weight")] + ".weight_scale"
            if not self.has(skey):
                raise KeyError(f"fp8 tensor {key} without {skey}")
            s = self.raw(skey).float()
            if s.numel() != 1:
                raise ValueError(f"{skey} is not per-tensor: shape {tuple(s.shape)}")
            return t.float() * s
        return t.float()


def load_module(mod, ckpt, prefix, dtype, keep_fp32=()):
    """Load every parameter of `mod` from `ckpt` under `prefix`; refuse missing or unused tensors."""
    sd = {}
    for name, p in mod.named_parameters():
        key = prefix + name
        if not ckpt.has(key):
            raise KeyError(f"checkpoint has no tensor {key}")
        t = ckpt.weight(key)
        if tuple(t.shape) != tuple(p.shape):
            raise ValueError(f"{key}: checkpoint {tuple(t.shape)} vs module {tuple(p.shape)}")
        sd[name] = t if any(name.endswith(s) for s in keep_fp32) else t.to(dtype)
    used = set(prefix + n for n in sd)
    for k in ckpt.keys_with_prefix(prefix):
        if k not in used and not k.endswith(SCALE_SUFFIXES):
            raise KeyError(f"checkpoint tensor {k} not used by the module")
    mod.load_state_dict(sd, strict=True, assign=True)
    return mod


def no_meta(mod, what):
    left = [n for n, t in list(mod.named_parameters()) + list(mod.named_buffers()) if t.is_meta]
    if left:
        raise RuntimeError(f"{what}: tensors never loaded: {left[:5]}")


def build_layer(LayerCls, config, i, ckpt, dtype):
    # built on the meta device and loaded with assign=True: no throwaway fp32 allocation of the whole layer
    with torch.device("meta"):
        layer = LayerCls(config, i)
    load_module(layer, ckpt, f"model.layers.{i}.", dtype, keep_fp32=("gate.weight", "gate.expert_bias"))
    no_meta(layer, f"layer {i}")
    layer.eval()
    return layer


def tokenize_corpus(tok, corpus, per_domain, seq_len, eos):
    seqs, dom, names = [], [], sorted(corpus)
    for d_i, name in enumerate(names):
        ids = []
        for text in corpus[name]:
            ids.extend(tok(text, add_special_tokens=False)["input_ids"])
            ids.append(eos)
            if len(ids) >= per_domain:
                break
        if len(ids) < per_domain:
            raise ValueError(f"domain {name} has {len(ids)} tokens, fewer than the {per_domain} asked for")
        n = (per_domain // seq_len) * seq_len
        arr = np.array(ids[:n], dtype=np.int64).reshape(-1, seq_len)
        seqs.append(arr)
        dom.extend([d_i] * arr.shape[0])
    return np.concatenate(seqs), np.array(dom, dtype=np.int64), names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--tokens-per-domain", type=int, default=24000)
    ap.add_argument("--seq-len", type=int, default=512)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--max-ppl", type=float, default=60.0,
                    help="abort if any domain's perplexity exceeds this (a wrong FP8 scale gives hundreds)")
    args = ap.parse_args()
    torch.set_num_threads(args.threads)
    torch.manual_seed(0)
    os.makedirs(args.out, exist_ok=True)
    dtype = torch.bfloat16

    config = AutoConfig.from_pretrained(args.model, trust_remote_code=True)
    if hasattr(config, "quantization_config"):
        del config.quantization_config
    config._attn_implementation = "sdpa"
    LayerCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoEDecoderLayer", args.model)
    RotCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoERotaryEmbedding", args.model)
    NormCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoERMSNorm", args.model)
    ckpt = Ckpt(args.model)
    tok = AutoTokenizer.from_pretrained(args.model, trust_remote_code=True)

    with open(args.corpus) as f:
        corpus = json.load(f)
    eos = config.eos_token_id if isinstance(config.eos_token_id, int) else config.eos_token_id[0]
    seqs, dom, names = tokenize_corpus(tok, corpus, args.tokens_per_domain, args.seq_len, eos)
    S, L = seqs.shape
    print(f"{S} sequences x {L} tokens, domains {names}", flush=True)

    emb = ckpt.weight("model.word_embeddings.weight").to(dtype)
    rot = RotCls(config=config)
    pos = torch.arange(L).unsqueeze(0)
    dummy = torch.zeros(1, L, config.hidden_size, dtype=dtype)
    cos, sin = rot(dummy, pos)

    def run_layer(layer, h_all, capture):
        out = torch.empty_like(h_all)
        recs = []

        def hook(_m, _inp, outp):
            idx, w, logits = outp
            recs.append((idx.to(torch.uint8), w.to(torch.float16), logits.to(torch.float16)))

        hd = layer.mlp.gate.register_forward_hook(hook) if capture else None
        with torch.no_grad():
            for b in range(0, h_all.shape[0], args.batch):
                hb = h_all[b : b + args.batch]
                pe = (cos.expand(hb.shape[0], -1, -1), sin.expand(hb.shape[0], -1, -1))
                out[b : b + args.batch] = layer(
                    hb, attention_mask=None, position_ids=pos.expand(hb.shape[0], -1), position_embeddings=pe
                )[0]
        if hd:
            hd.remove()
        return out, recs

    if config.num_experts > 256:
        raise ValueError("expert ids are stored as uint8")
    state = os.path.join(args.out, "resume.pt")
    resume = torch.load(state) if os.path.exists(state) else None
    if resume is not None and (resume["S"], resume["L"]) != (S, L):
        raise ValueError("resume state is for a different corpus shape")

    if args.selftest and resume is None:
        ModelCls = get_class_from_dynamic_module("modeling_sarvam_moe.SarvamMoEModel", args.model)
        cfg2 = AutoConfig.from_pretrained(args.model, trust_remote_code=True)
        if hasattr(cfg2, "quantization_config"):
            del cfg2.quantization_config
        cfg2.num_hidden_layers = 2
        cfg2._attn_implementation = "sdpa"
        with torch.device("meta"):
            ref = ModelCls(cfg2)
        ref.rotary_emb = RotCls(config=cfg2)
        load_module(ref.word_embeddings, ckpt, "model.word_embeddings.", dtype)
        load_module(ref.norm, ckpt, "model.norm.", dtype)
        for i in range(2):
            load_module(ref.layers[i], ckpt, f"model.layers.{i}.", dtype, keep_fp32=("gate.weight", "gate.expert_bias"))
        no_meta(ref, "selftest reference")
        ref.eval()
        x = torch.from_numpy(seqs[:1])
        with torch.no_grad():
            want = ref(input_ids=x, use_cache=False).last_hidden_state
        del ref
        gc.collect()
        h = emb[x]
        for i in range(2):
            h, _ = run_layer(build_layer(LayerCls, config, i, ckpt, dtype), h, False)
        norm = NormCls(config.hidden_size, eps=config.rms_norm_eps)
        load_module(norm, ckpt, "model.norm.", dtype)
        with torch.no_grad():
            got = norm(h)
        err = (got.float() - want.float()).abs().max().item()
        scale = want.float().abs().max().item()
        print(f"selftest: max |streamed - reference| = {err:.3e} (reference max {scale:.3e})", flush=True)
        if not err <= 1e-2 * scale:
            raise SystemExit("selftest failed: streamed forward differs from the reference model")

    h_all = emb[torch.from_numpy(seqs)] if resume is None else resume["h"]
    start = 0 if resume is None else resume["next_layer"]
    del emb, resume
    gc.collect()
    meta = {"model": os.path.basename(os.path.normpath(args.model)), "domains": names, "seq_len": L,
            "num_experts": config.num_experts, "top_k": config.num_experts_per_tok,
            "first_k_dense_replace": config.first_k_dense_replace, "layers": []}
    for i in range(start, config.num_hidden_layers):
        t0 = time.time()
        layer = build_layer(LayerCls, config, i, ckpt, dtype)
        moe = i >= config.first_k_dense_replace
        h_all, recs = run_layer(layer, h_all, moe)
        del layer
        gc.collect()
        if moe:
            idx = torch.cat([r[0] for r in recs]).numpy()
            w = torch.cat([r[1] for r in recs]).numpy()
            lg = torch.cat([r[2] for r in recs]).numpy()
            np.savez(os.path.join(args.out, f"route_L{i:02d}.npz"), idx=idx, w=w, logits=lg)
        torch.save({"h": h_all, "next_layer": i + 1, "S": S, "L": L}, state + ".tmp")
        os.replace(state + ".tmp", state)
        print(f"layer {i} {'moe' if moe else 'dense'} {time.time() - t0:.1f}s rss {rss_gb():.1f} GB", flush=True)
    meta["layers"] = [i for i in range(config.num_hidden_layers) if i >= config.first_k_dense_replace]
    for i in meta["layers"]:
        if not os.path.exists(os.path.join(args.out, f"route_L{i:02d}.npz")):
            raise RuntimeError(f"routing of layer {i} missing")

    norm = NormCls(config.hidden_size, eps=config.rms_norm_eps)
    load_module(norm, ckpt, "model.norm.", dtype)
    head = ckpt.weight("lm_head.weight").to(dtype)
    nll = np.zeros((S, L - 1), dtype=np.float32)
    with torch.no_grad():
        for b in range(S):
            logits = (norm(h_all[b]) @ head.T).float()
            lp = torch.log_softmax(logits[:-1], dim=-1)
            tgt = torch.from_numpy(seqs[b, 1:])
            nll[b] = (-lp.gather(1, tgt[:, None])[:, 0]).numpy()
    ppl = {names[d]: float(math.exp(nll[dom == d].mean())) for d in range(len(names))}
    meta["ppl"] = ppl
    print("perplexity", ppl, flush=True)
    bad = {k: v for k, v in ppl.items() if not v <= args.max_ppl}
    if bad:
        raise SystemExit(f"perplexity above {args.max_ppl}: {bad}; the forward pass is wrong, routing not trusted")
    np.savez(os.path.join(args.out, "tokens.npz"), seqs=seqs, dom=dom, nll=nll)
    with open(os.path.join(args.out, "meta.json"), "w") as f:
        json.dump(meta, f, indent=1)


if __name__ == "__main__":
    main()
