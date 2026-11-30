"""Which tokens does the teacher turn into a massive activation wherever they sit?

A per-token norm scale (the _tok students of distill_feasibility.py) only covers the
tokens in its table. This enumerates the whole vocabulary: each token id is placed at
one position inside BOS-prefixed natural-text contexts, and the residual RMS at the input
of block `lo` there is compared with the median of the window. A token is a sink in a
context when that ratio exceeds `factor`. Several contexts and positions are used, and
the result lists every token that is a sink in at least one of them, with how many.
"""

import argparse
import json

import torch

import distill_feasibility as D


@torch.no_grad()
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lo", type=int, default=12)
    ap.add_argument("--T", type=int, default=128)
    ap.add_argument("--positions", default="9,64,120")
    ap.add_argument("--contexts", type=int, default=2)
    ap.add_argument("--B", type=int, default=128)
    ap.add_argument("--factor", type=float, default=20.0)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    from transformers import AutoTokenizer
    name = "HuggingFaceTB/SmolLM2-135M"
    tok = AutoTokenizer.from_pretrained(D.snapshot(name))
    dev = "mps" if torch.backends.mps.is_available() else "cpu"
    t = D.Teacher(name, dev)
    T, lo = args.T, args.lo
    cs = t.rope(T)
    test_ids = D.load_tokens(tok, "test", 10**9)
    V = t.w["model.embed_tokens.weight"].shape[0]
    positions = [int(p) for p in args.positions.split(",")]
    hits = {}
    checks = 0
    for c in range(args.contexts):
        base = D.window(test_ids, 7 + 13 * c, T, True)[:-1]
        r0 = D.resid_rms(t, base[None].to(dev), cs, lo)[0]
        if (r0[1:] > args.factor * r0[1:].median()).any():
            raise SystemExit(f"context {c} already has a sink after position 0; pick another")
        for p in positions:
            for a in range(0, V, args.B):
                ids = torch.arange(a, min(V, a + args.B))
                x = base.repeat(len(ids), 1)
                x[:, p] = ids
                r = D.resid_rms(t, x.to(dev), cs, lo)
                med = r[:, 1:].median(dim=1).values
                ratio = (r[:, p] / med).cpu()
                for i in (ratio > args.factor).nonzero().flatten().tolist():
                    k = int(ids[i])
                    hits.setdefault(k, []).append({"context": c, "position": p, "ratio": float(ratio[i])})
                checks += len(ids)
            print(f"context {c} position {p}: {len(hits)} sink tokens so far", flush=True)
    rows = sorted(({"id": k, "text": tok.decode([k]), "cases": len(v),
                    "max_ratio": max(h["ratio"] for h in v)} for k, v in hits.items()),
                  key=lambda r: (-r["cases"], -r["max_ratio"]))
    n_cases = args.contexts * len(positions)
    res = {"teacher": name, "block_input": lo, "T": T, "positions": positions, "contexts": args.contexts,
           "factor": args.factor, "vocab": V, "placements_checked": checks,
           "sink_tokens": len(rows), "sink_in_every_case": sum(r["cases"] == n_cases for r in rows), "tokens": rows}
    print(f"{len(rows)} of {V} tokens are a sink in at least one of {n_cases} placements; "
          f"{res['sink_in_every_case']} in all of them")
    for r in rows[:40]:
        print(r)
    json.dump(res, open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
