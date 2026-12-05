"""Tail evaluation of saved students on every test window with <|endoftext|> inserted.

distill_feasibility.py's stress set is 8 windows. This evaluates saved student weights
(--save of distill_feasibility.py) on all 589 non-overlapping wikitext-2 test windows,
BOS-prefixed, with one or two <|endoftext|> tokens at window-dependent positions, and
reports per-window KL to the teacher: mean, p99, max, and windows worse than deleting
the blocks. It also reports the teacher's own sink check, so a window set that does
not contain a sink cannot pass silently.
"""

import argparse
import json
import sys

import torch

import distill_feasibility as D


@torch.no_grad()
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--weights", nargs="+", required=True, help="kind=path pairs, e.g. static_tok=w5_static_tok.pt")
    ap.add_argument("--lo", type=int, default=12)
    ap.add_argument("--hi", type=int, default=16)
    ap.add_argument("--T", type=int, default=512)
    ap.add_argument("--eots", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    from transformers import AutoTokenizer
    teacher = "HuggingFaceTB/SmolLM2-135M"
    tok = AutoTokenizer.from_pretrained(D.snapshot(teacher))
    dev = "mps" if torch.backends.mps.is_available() else "cpu"
    t = D.Teacher(teacher, dev)
    cs = t.rope(args.T)
    lo, hi, T = args.lo, args.hi, args.T
    train_ids = D.load_tokens(tok, "train", 2_000_000)
    test_ids = D.load_tokens(tok, "test", 10**9)
    sig = D.measure_sigma(t, train_ids, cs, lo, hi, T, dev, True)
    n = (len(test_ids) - 1) // T
    wins, sink_ok = [], 0
    for j in range(n):
        w = D.window(test_ids, j, T, True)
        pos = [(100 + 37 * j + 151 * e) % 380 + 60 for e in range(args.eots)]
        for p in pos:
            w[p] = D.EOT
        r = D.resid_rms(t, w[:-1][None].to(dev), cs, lo)[0]
        sink_ok += all(bool(r[p] > 20 * r[1:].median()) for p in pos)
        wins.append(w)
    print(f"{n} windows, {args.eots} EOT each; teacher puts a sink at every inserted EOT in {sink_ok}")
    if sink_ok < n // 2:
        raise SystemExit("fewer than half the windows carry the sink: the set would not test what it claims")

    def kls(repl):
        out = []
        for w in wins:
            x = w[:-1][None].to(dev)
            tl = D.run(t, x, cs, lo, hi, None).log_softmax(-1)
            sl = D.run(t, x, cs, lo, hi, repl).log_softmax(-1)
            out.append((tl.exp() * (tl - sl)).sum(-1).mean().item())
        return torch.tensor(out)

    skip = kls("skip")
    res = {"windows": n, "eots_per_window": args.eots, "teacher_sink_at_every_eot": sink_ok,
           "skip": D.tail(skip, None)}
    print("skip", res["skip"], flush=True)
    for kv in args.weights:
        kind, path = kv.split("=", 1)
        repl = torch.nn.ModuleList([D.Student(t, i, kind, sig[i]) for i in range(lo, hi)]).to(dev)
        sd = torch.load(path, map_location=dev)
        for key in list(sd):
            # weights saved before the EOT entry existed have 2-entry scales; a kind
            # without _tok never reads entry 2, so it is padded with entry 1
            if key.endswith((".inv1", ".inv2")) and sd[key].numel() == 2:
                if kind.endswith("_tok"):
                    raise SystemExit(f"{path}: a _tok student needs its saved EOT scale")
                sd[key] = torch.cat([sd[key], sd[key][1:]])
        repl.load_state_dict(sd)
        repl.eval()
        k = kls(list(repl))
        res[kind] = D.tail(k, skip)
        res[kind]["nonfinite_windows"] = int((~torch.isfinite(k)).sum())
        print(kind, res[kind], flush=True)
        json.dump(res, open(args.out, "w"), indent=1)
    json.dump(res, open(args.out, "w"), indent=1)


if __name__ == "__main__":
    sys.exit(main())
