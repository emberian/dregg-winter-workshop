#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Tokens per verification pass for greedy tree speculation, as a function of the tree's node budget B.

Greedy verification accepts the longest root path of the draft tree that equals the target's own greedy
continuation, plus one bonus token from the target. Only the branch that matches the target can be accepted, so a
tree is fully described by the set of drafter-rank tuples it contains: node (r1, ..., rd) is the path that takes the
drafter's r1-th most likely token at depth 1, its r2-th at depth 2 given that token, and so on. For a full tree
built by the drafter's own ranking, the matching branch exists iff the rank tuple of the target's continuation is a
node. That rank tuple is measured exactly by teacher-forcing the drafter along the target's greedy output:
r_j = rank of g_j in the drafter's distribution given the prompt and g_1 .. g_{j-1}.

Per prompt: (1) the target generates N tokens greedily; (2) one drafter forward over prompt + generation gives r_j
for every generated position. A pass that starts after position t accepts a(t) = max d such that
(r_{t+1}, ..., r_{t+d}) is a node, and yields a(t) + 1 tokens.

The tree for budget B is the B most frequent rank-tuple prefixes in a fit split of the prompts (Sequoia-style
static tree; frequencies are monotone along a path, so the top-B set is prefix-closed up to ties, which are broken
toward shorter tuples and then checked). It is evaluated on the held-out split. The chain baseline is the tuple
(0, 0, ..., 0) of length B.

This measures an independent small LM as the drafter. Trained draft heads (MTP, EAGLE) draft better; the numbers
here are what a drafter of that kind must beat, not an upper bound.
"""
import argparse
import json
import os
import time
from collections import Counter

import torch

PROMPTS = [
    "Write a Python function that returns the n-th Fibonacci number using iteration.",
    "Explain why the sky is blue to a ten-year-old.",
    "Summarize the causes of the French Revolution in one paragraph.",
    "Write a short poem about a lighthouse keeper who has never seen the sea at night.",
    "What is the difference between a mutex and a semaphore? Give an example of each.",
    "Translate into French: 'The meeting has been moved to Thursday afternoon because the room is being painted.'",
    "A train leaves at 3:40 pm and travels 210 km at 84 km/h. When does it arrive? Show the steps.",
    "Write a SQL query that returns the top three customers by total order value in 2023.",
    "Give me five ideas for a birthday party for a seven-year-old who likes dinosaurs.",
    "Explain gradient descent and why the learning rate matters.",
    "Write a cover letter opening paragraph for a junior data analyst position.",
    "What are the main differences between TCP and UDP?",
    "Write a bash script that finds the ten largest files under the current directory.",
    "Describe the water cycle in four steps.",
    "Draft a polite email declining a meeting invitation due to a scheduling conflict.",
    "Prove that the square root of 2 is irrational.",
    "Write a Rust function that reverses the words in a string.",
    "What should I consider when choosing between renting and buying a home?",
    "Explain what a hash table is and how collisions are handled.",
    "Write a dialogue between a customer and a barista about an unusual coffee order.",
    "List the planets of the solar system with one fact about each.",
    "Explain the concept of opportunity cost with an everyday example.",
    "Write a JavaScript function that debounces another function.",
    "Give a step-by-step recipe for a simple tomato pasta sauce.",
]


def rank_of(logits: torch.Tensor, tok: int) -> int:
    # a token outside the drafter's vocabulary (the target's extra multimodal ids) is never drafted
    if tok >= logits.shape[0]:
        return 1 << 30
    return int((logits > logits[tok]).sum().item())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", required=True)
    ap.add_argument("--drafter", required=True)
    ap.add_argument("--gen", type=int, default=128)
    ap.add_argument("--prompts", type=int, default=len(PROMPTS))
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--depth", type=int, default=8, help="maximum tree depth considered")
    ap.add_argument("--rank-cap", type=int, default=16, help="ranks at or above this are treated as never in the tree")
    ap.add_argument("--dtype", default="float32", choices=["float32", "bfloat16"],
                    help="bf16 makes generate() and the full forward disagree on near-ties (counted as tf_mismatch)")
    ap.add_argument("--json", required=True)
    a = ap.parse_args()
    dt = getattr(torch, a.dtype)
    torch.set_num_threads(a.threads)
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tok = AutoTokenizer.from_pretrained(a.target)
    dtok = AutoTokenizer.from_pretrained(a.drafter)
    # the rank tuple is only meaningful if both models index the same vocabulary
    probe = "Tokenizer agreement check: 12345 héllo, wörld! def f(x): return x**2"
    if tok(probe)["input_ids"] != dtok(probe)["input_ids"]:
        raise SystemExit("target and drafter tokenize differently")
    tm = AutoModelForCausalLM.from_pretrained(a.target, dtype=dt).eval()
    dm = AutoModelForCausalLM.from_pretrained(a.drafter, dtype=dt).eval()
    print(f"target {type(tm).__name__}, drafter {type(dm).__name__}", flush=True)

    per_prompt = []
    for i, p in enumerate(PROMPTS[: a.prompts]):
        msgs = [{"role": "user", "content": p}]
        kw = {"enable_thinking": False} if "qwen3" in a.target.lower() else {}
        ids = tok.apply_chat_template(msgs, add_generation_prompt=True, return_tensors="pt", return_dict=True, **kw)["input_ids"]
        t0 = time.time()
        with torch.no_grad():
            out = tm.generate(ids, max_new_tokens=a.gen, do_sample=False, temperature=None, top_p=None, top_k=None)
        gen = out[0, ids.shape[1]:].tolist()
        t1 = time.time()
        with torch.no_grad():
            dl = dm(out).logits[0].float()  # position j predicts token j + 1
        n0 = ids.shape[1]
        ranks = [rank_of(dl[n0 - 1 + j], gen[j]) for j in range(len(gen))]
        # the target's own greedy argmax must reproduce gen under teacher forcing, or the model is not deterministic
        with torch.no_grad():
            tl = tm(out).logits[0].float()
        tf = [int(tl[n0 - 1 + j].argmax()) for j in range(len(gen))]
        mism = sum(int(x != y) for x, y in zip(tf, gen))
        per_prompt.append({"prompt": i, "gen": len(gen), "ranks": ranks, "tf_mismatch": mism})
        print(f"prompt {i}: {len(gen)} tokens, gen {t1 - t0:.1f} s, rank0 rate {sum(r == 0 for r in ranks) / len(ranks):.3f}, "
              f"teacher-forced argmax mismatches {mism}", flush=True)

    def tuples(rs, D, cap):
        # rank tuples of every pass start t (the pass sees r_{t}, r_{t+1}, ... in this list's indexing)
        res = []
        for t in range(len(rs)):
            tup = []
            for r in rs[t:t + D]:
                if r >= cap:
                    break
                tup.append(r)
            res.append((tuple(tup), len(rs) - t))
        return res

    def tree_for(budget, fit):
        cnt = Counter()
        for rs in fit:
            for tup, _ in tuples(rs, a.depth, a.rank_cap):
                for d in range(1, len(tup) + 1):
                    cnt[tup[:d]] += 1
        order = sorted(cnt.items(), key=lambda kv: (-kv[1], len(kv[0]), kv[0]))
        nodes = set()
        for k, _ in order:
            if len(nodes) >= budget:
                break
            if len(k) == 1 or k[:-1] in nodes:
                nodes.add(k)
        return nodes

    def tau(nodes, ev):
        tot, n = 0, 0
        for rs in ev:
            for tup, rem in tuples(rs, a.depth, a.rank_cap):
                acc = 0
                for d in range(1, len(tup) + 1):
                    if tup[:d] in nodes:
                        acc = d
                    else:
                        break
                tot += min(acc, rem - 1) + 1
                n += 1
        return tot / n

    R = [pp["ranks"] for pp in per_prompt]
    half = len(R) // 2
    splits = [(R[:half], R[half:]), (R[half:], R[:half])]
    budgets = [1, 2, 4, 8, 16, 32, 64, 128]
    rows = []
    for B in budgets:
        tr = sum(tau(tree_for(B, f), e) for f, e in splits) / 2
        tr_in = sum(tau(tree_for(B, R), [r]) * len(r) for r in R) / sum(len(r) for r in R)
        chain = {tuple([0] * d) for d in range(1, min(B, a.depth) + 1)}
        tc = tau(chain, R)
        rows.append({"B": B, "tau_tree_heldout": tr, "tau_tree_in_sample": tr_in, "tau_chain": tc})
        print(f"B={B:4d}  tree (held-out) {tr:.3f}  tree (in-sample) {tr_in:.3f}  chain {tc:.3f}", flush=True)

    json.dump({"target": a.target, "drafter": a.drafter, "gen": a.gen, "depth": a.depth, "rank_cap": a.rank_cap,
               "prompts": len(per_prompt), "rows": rows, "per_prompt": per_prompt,
               "torch": torch.__version__, "dtype": a.dtype, "threads": a.threads}, open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
