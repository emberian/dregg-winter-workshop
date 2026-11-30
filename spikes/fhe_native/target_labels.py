"""Teacher-forced greedy labels of a target LM on code/JSON, for drafter acceptance.

For each position t of a corpus token stream, records the target's argmax next token given
tokens[:t+1] (context window CTX, documents packed with resets at boundaries). A greedy
speculative drafter's per-token acceptance at t is [draft(t) == label(t)]. Teacher forcing on
corpus text approximates the target's own greedy trajectory; label_vs_corpus reports how far
the two diverge.

Also saves sign bits of a random projection of the target's final hidden state (EAGLE-style
drafter input) so a feature-rich variant can be measured.

Output: npz with tokens, labels, doc_start mask, hidden_bits (packed), split index.
"""
import argparse, json, os, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer

ap = argparse.ArgumentParser()
ap.add_argument("--model", default="HuggingFaceTB/SmolLM2-360M")
ap.add_argument("--langs", default="json,python")
ap.add_argument("--data", required=True, help="directory with json_*.parquet and python.json.gz")
ap.add_argument("--tokens_per_lang", type=int, default=600_000)
ap.add_argument("--ctx", type=int, default=512)
ap.add_argument("--hbits", type=int, default=256)
ap.add_argument("--batch", type=int, default=8)
ap.add_argument("--threads", type=int, default=16)
ap.add_argument("--out", required=True)
a = ap.parse_args()
torch.set_num_threads(a.threads)
tok = AutoTokenizer.from_pretrained(a.model)
model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.float32).eval()
d = model.config.hidden_size
g = torch.Generator().manual_seed(0)
proj = torch.randn(d, a.hbits, generator=g)

def corpus(lang):
    """Documents of one language, from local copies of ungated datasets (shuffled, fixed seed)."""
    rng = np.random.default_rng(0)
    if lang == "json":  # JSON Schema documents from GitHub, SchemaStore and Kubernetes
        import glob, pandas as pd
        docs = [x for f in sorted(glob.glob(f"{a.data}/json_*.parquet")) for x in pd.read_parquet(f)["json_schema"]]
    elif lang == "python":  # codeparrot-clean-valid
        import gzip
        docs = [json.loads(l)["content"] for l in gzip.open(f"{a.data}/python.json.gz")]
    else:
        raise SystemExit(f"no local corpus for {lang}")
    rng.shuffle(docs)
    return docs

toks, starts, langid = [], [], []
for li, lang in enumerate(a.langs.split(",")):
    n = 0
    for text in corpus(lang):
        ids = tok(text)["input_ids"][: 4 * a.ctx]
        if len(ids) < 16:
            continue
        toks.extend(ids); starts.extend([1] + [0] * (len(ids) - 1)); langid.extend([li] * len(ids))
        n += len(ids)
        if n >= a.tokens_per_lang:
            break
    print(lang, n, flush=True)
toks = np.array(toks, np.int32); starts = np.array(starts, np.int8); langid = np.array(langid, np.int8)
N = len(toks)
labels = np.full(N, -1, np.int32)
hb = np.zeros((N, a.hbits // 8), np.uint8)
# chunk into windows that never cross a document start except at window position 0
bounds = list(np.flatnonzero(starts)) + [N]
windows = []
for s, e in zip(bounds[:-1], bounds[1:]):
    for w in range(s, e, a.ctx):
        windows.append((w, min(w + a.ctx, e)))
t0 = time.time()
with torch.inference_mode():
    for i in range(0, len(windows), a.batch):
        ws = windows[i : i + a.batch]
        L = max(e - s for s, e in ws)
        x = torch.full((len(ws), L), tok.eos_token_id or 0, dtype=torch.long)
        m = torch.zeros((len(ws), L), dtype=torch.long)
        for j, (s, e) in enumerate(ws):
            x[j, : e - s] = torch.from_numpy(toks[s:e].astype(np.int64)); m[j, : e - s] = 1
        out = model(input_ids=x, attention_mask=m, output_hidden_states=True)
        am = out.logits.argmax(-1).numpy()
        bits = (out.hidden_states[-1] @ proj > 0).numpy()
        for j, (s, e) in enumerate(ws):
            labels[s:e] = am[j, : e - s]
            hb[s:e] = np.packbits(bits[j, : e - s], axis=-1)
        if i % (50 * a.batch) == 0:
            print(f"{i}/{len(windows)} windows {time.time()-t0:.0f}s", flush=True)
nxt = np.roll(toks, -1); valid = np.roll(starts, -1) == 0; valid[-1] = False
agree = float((labels[valid] == nxt[valid]).mean())
print("label_vs_corpus top1 agreement", agree)
np.savez_compressed(a.out, tokens=toks, labels=labels, doc_start=starts, lang=langid, hidden_bits=hb,
                    meta=json.dumps(vars(a) | {"N": int(N), "label_vs_corpus": agree}))
