"""Tokenise TinyStories for the architecture prototypes in this directory.

Uses the SmolLM2 tokenizer, then remaps token ids by training-set frequency to a dense vocabulary of
--vocab ids (the rarest ids fold into one UNK id, reported). Writes train.u16 / val.u16 (little-endian
uint16) and meta.json. Validation text is TinyStories' own validation split, so no story is in both.

usage: prep_tinystories.py <tinystories snapshot dir> <tokenizer dir> <out dir> [--train-stories N] [--vocab V]
"""
import argparse, glob, json, os, time
import numpy as np
import pyarrow.parquet as pq
from transformers import AutoTokenizer

ap = argparse.ArgumentParser()
ap.add_argument("snap"); ap.add_argument("tok"); ap.add_argument("out")
ap.add_argument("--train-stories", type=int, default=400_000)
ap.add_argument("--vocab", type=int, default=4096)
a = ap.parse_args()
tok = AutoTokenizer.from_pretrained(a.tok)
eos = tok.eos_token_id

def stories(split, n):
    files = sorted(glob.glob(os.path.join(a.snap, "data", f"{split}-*.parquet")))
    if not files:
        raise SystemExit(f"no {split} parquet under {a.snap}")
    out = []
    for f in files:
        out += pq.read_table(f, columns=["text"]).column("text").to_pylist()
        if len(out) >= n:
            break
    return out[:n]

def encode(texts):
    # numpy chunks, not one Python list: 89M Python ints would take several GB
    parts = []
    for i in range(0, len(texts), 4096):
        enc = tok(texts[i:i + 4096], add_special_tokens=False)["input_ids"]
        parts.append(np.fromiter((v for e in enc for v in (*e, eos)), dtype=np.int32))
    return np.concatenate(parts).astype(np.int64)

t0 = time.time()
tr = encode(stories("train", a.train_stories))
va = encode(stories("validation", 10**9))
cnt = np.bincount(tr, minlength=len(tok))
order = np.argsort(-cnt, kind="stable")
unk = a.vocab - 1
remap = np.full(len(tok), unk, dtype=np.int64)
remap[order[:unk]] = np.arange(unk)
trm, vam = remap[tr], remap[va]
os.makedirs(a.out, exist_ok=True)
trm.astype("<u2").tofile(os.path.join(a.out, "train.u16"))
vam.astype("<u2").tofile(os.path.join(a.out, "val.u16"))
meta = {"tokenizer": "HuggingFaceTB/SmolLM2-135M", "vocab": a.vocab, "unk_id": unk,
        "train_tokens": int(len(trm)), "val_tokens": int(len(vam)),
        "train_unk_frac": float((trm == unk).mean()), "val_unk_frac": float((vam == unk).mean()),
        "eos_id": int(remap[eos]), "train_stories": a.train_stories, "seconds": time.time() - t0}
json.dump(meta, open(os.path.join(a.out, "meta.json"), "w"), indent=1)
print(meta)
