#!/usr/bin/env python3
"""Picard / Anderson iteration over the layer trajectory of a dense decoder, in cleartext.

For one decode step the residual stack `y_l = y_{l-1} + D_l(y_{l-1})` (`y_0` the token embedding, `D_l` the
attention-plus-MLP update of layer `l` against that layer's KV cache) is solved as a fixed point over
`Y = (y_1 .. y_L)`. One sweep evaluates all `L` layers on the previous iterate, which in the dark engine costs one
layer's communication rounds. Maps:

* `jacobi`: `y_l <- F_l(y_{l-1})` (every layer reads the previous iterate).
* `prefix`: `y_l <- y_0 + sum_{j <= l} D_j(y_{j-1})` (Parareal with the identity as coarse propagator; the prefix sum
  is linear, so local in the dark engine).
* `parareal`: `y_l <- C_l(y_{l-1}^new) + F_l(y_{l-1}) - C_l(y_{l-1})` with an affine coarse propagator
  `C_l(y) = y + y A_l + b_l` fitted by ridge regression on the exact trajectories of calibration text
  (wikitext-2 train). `C_l` is linear, so its sequential pass is local in the dark engine (0 rounds).

Any map may be Anderson-accelerated (type II, `m` most recent residual differences, Tikhonov-regularized; spec `m`).
Spec `ms` keeps the exact head: after sweep `k` layers `1..k` are exact under the plain map (they read exact inputs),
so those layers take the plain update and only the tail is mixed. Plain Anderson perturbs the head and loses the
exactness at sweep `L`; the kept head restores it.
Starts: `cold` (`y_l = y_0`), `warm` (the previous token's trajectory), `shift` (previous trajectory plus the change
in embedding), `coarse` (the sequential pass of the fitted `C_l` from `y_0`).

Modes:

* `--mode converge`: the KV cache is exact. Per sweep `k`, every variant's greedy token is compared with the
  sequential one, with KL of the next-token distribution, trajectory error and fixed-point residual.
* `--mode tokens`: Picard along the other axis, over the generated tokens (Jacobi decoding). A window of `n` guessed
  tokens gets one full-depth causal pass against the exact cache; the longest prefix whose guesses equal the greedy
  predictions is committed (always at least one token), so the output is exactly greedy. Guesses come from the
  previous pass's predictions (`jacobi`) or, where the context contains the last two tokens earlier, from the tokens
  that followed them there (`ngram`, falling back to the previous predictions). In the dark engine one pass costs
  one full-depth round count whatever `n` is, so committed tokens per pass is the round reduction, at `n + 1`
  token-forwards of compute per pass.
* `--mode fixed`: every token uses exactly `K` sweeps and appends the K/V of its last sweep to its own cache, as a
  deployment would. Teacher-forced NLL and top-1 agreement on held-out text against the exact sequential pass, and
  greedy-generation agreement length against exact greedy decoding.

All variants of a step run as independent rows of one batched layer call. The script first checks that its own
layer evaluation reproduces the Hugging Face forward pass (logits) and refuses to continue if it does not.
"""
import argparse
import json
import math
import sys
import time

import torch

torch.set_grad_enabled(False)

PROMPTS = [
    "The history of the printing press begins in",
    "def merge_sorted(a, b):\n    \"\"\"Merge two sorted lists into one sorted list.\"\"\"\n",
    "Question: A train travels 120 km in 1.5 hours. What is its average speed?\nAnswer:",
    "In thermodynamics, the second law states that",
]


class Stack:
    """Per-layer evaluation of a Llama-family decoder (Qwen3, SmolLM3) from the Hugging Face modules' weights."""

    def __init__(self, model):
        m = model.model
        self.model = model
        self.layers = m.layers
        self.L = len(self.layers)
        self.embed = m.embed_tokens
        self.norm = m.norm
        self.head = model.lm_head
        self.rot = m.rotary_emb
        cfg = model.config
        self.nh = cfg.num_attention_heads
        self.nkv = cfg.num_key_value_heads
        self.g = self.nh // self.nkv
        a0 = self.layers[0].self_attn
        self.hd = a0.head_dim
        self.d = cfg.hidden_size
        self.apply_rope = sys.modules[type(a0).__module__].apply_rotary_pos_emb
        self.coarse = None  # per layer (A [d, d], b [d]) once fitted
        for lay in self.layers:
            a = lay.self_attn
            if getattr(a, "sliding_window", None):
                raise SystemExit("sliding-window layers are not modelled here")
            for attr in ("input_layernorm", "post_attention_layernorm", "mlp"):
                if not hasattr(lay, attr):
                    raise SystemExit(f"layer lacks {attr}: not a Llama-family pre-norm block")

    def cos_sin(self, pos):
        """`pos` [R] -> cos, sin [R, 1, hd]."""
        dummy = torch.zeros(1, dtype=torch.float32)
        return self.rot(dummy, pos[:, None])

    def qkv(self, l, x, pos):
        """Normed input `x` [R, d] at positions `pos` [R] -> q [R, nh, hd], k, v [R, nkv, hd]."""
        a = self.layers[l].self_attn
        R = x.shape[0]
        q = a.q_proj(x).view(R, self.nh, self.hd)
        k = a.k_proj(x).view(R, self.nkv, self.hd)
        v = a.v_proj(x).view(R, self.nkv, self.hd)
        if hasattr(a, "q_norm"):
            q = a.q_norm(q)
            k = a.k_norm(k)
        if getattr(a, "use_rope", True):
            cos, sin = self.cos_sin(pos)
            q4, k4 = self.apply_rope(q[:, :, None, :], k[:, :, None, :], cos, sin)
            q, k = q4[:, :, 0, :], k4[:, :, 0, :]
        return q, k, v

    def finish(self, l, h, o):
        lay = self.layers[l]
        h2 = h + lay.self_attn.o_proj(o)
        return h2 + lay.mlp(lay.post_attention_layernorm(h2))

    def layer_rows(self, l, h, pos, ck, cv):
        """Independent rows: row `r` is one token at position `pos[r]` whose earlier keys are `ck[r, :S]`.

        `h` [R, d]; `ck`, `cv` [R, S, nkv, hd] (may be an expanded view). Returns output [R, d], k, v [R, nkv, hd].
        """
        lay = self.layers[l]
        a = lay.self_attn
        R = h.shape[0]
        q, k, v = self.qkv(l, lay.input_layernorm(h), pos)
        qg = q.view(R, self.nkv, self.g, self.hd)
        s_cache = torch.einsum("rkgd,rskd->rkgs", qg, ck)
        s_self = torch.einsum("rkgd,rkd->rkg", qg, k)[..., None]
        p = torch.softmax(torch.cat([s_cache, s_self], -1) * a.scaling, -1)
        S = ck.shape[1]
        o = torch.einsum("rkgs,rskd->rkgd", p[..., :S], cv) + p[..., S:] * v[:, :, None, :]
        return self.finish(l, h, o.reshape(R, self.nh * self.hd)), k, v

    def prefill(self, ids):
        """Causal pass over one sequence. Returns logits [T, V], per-layer k, v [T, nkv, hd], trajectory [L+1, T, d]."""
        T = ids.shape[0]
        pos = torch.arange(T)
        h = self.embed(ids).float()
        traj = [h]
        ks, vs = [], []
        mask = torch.full((T, T), float("-inf")).triu(1)
        for l in range(self.L):
            lay = self.layers[l]
            a = lay.self_attn
            q, k, v = self.qkv(l, lay.input_layernorm(h), pos)
            qg = q.view(T, self.nkv, self.g, self.hd)
            s = torch.einsum("tkgd,skd->kgts", qg, k) * a.scaling + mask
            p = torch.softmax(s, -1)
            o = torch.einsum("kgts,skd->tkgd", p, v).reshape(T, self.nh * self.hd)
            h = self.finish(l, h, o)
            traj.append(h)
            ks.append(k)
            vs.append(v)
        return self.logits(h), ks, vs, torch.stack(traj)

    def logits(self, h):
        return self.head(self.norm(h)).float()

    def extend(self, ids, ck, cv):
        """Causal pass of `ids` [T] after a cache of `S` positions (`ck[l]`, `cv[l]` [S, nkv, hd]).

        Returns logits [T, V] and the new per-layer k, v [T, nkv, hd] (not appended)."""
        T, S = ids.shape[0], ck[0].shape[0]
        pos = torch.arange(S, S + T)
        h = self.embed(ids).float()
        mask = torch.cat([torch.zeros(T, S), torch.full((T, T), float("-inf")).triu(1)], 1)
        ks, vs = [], []
        for l in range(self.L):
            lay = self.layers[l]
            q, k, v = self.qkv(l, lay.input_layernorm(h), pos)
            K, V = torch.cat([ck[l], k]), torch.cat([cv[l], v])
            qg = q.view(T, self.nkv, self.g, self.hd)
            p = torch.softmax(torch.einsum("tkgd,skd->kgts", qg, K) * lay.self_attn.scaling + mask, -1)
            h = self.finish(l, h, torch.einsum("kgts,skd->tkgd", p, V).reshape(T, self.nh * self.hd))
            ks.append(k)
            vs.append(v)
        return self.logits(h), ks, vs

    def c(self, l, y):
        A, b = self.coarse[l]
        return y + y @ A + b

    def coarse_pass(self, y0):
        """`y0` [R, d] -> the sequential pass of the coarse propagators [R, L, d]."""
        out, y = [], y0
        for l in range(self.L):
            y = self.c(l, y)
            out.append(y)
        return torch.stack(out, 1)


def calib_windows(tok, split, n_tok, T):
    from datasets import load_dataset

    text = "\n\n".join(t for t in load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1", split=split)["text"]
                       if len(t) > 200)
    ids = tok(text[: 40 * n_tok])["input_ids"]
    return [torch.tensor(ids[i : i + T]) for i in range(0, min(len(ids), n_tok) - T + 1, T)]


def fit_coarse(st, tok, n_tok, ridge, report):
    """Ridge fit of `D_l(y) ~ y A_l + b_l` on exact trajectories of wikitext-2 train; R^2 on a held-out window."""
    wins = calib_windows(tok, "train", n_tok + 256, 256)
    fit, held = wins[:-1], wins[-1]
    d, L = st.d, st.L
    xx = [torch.zeros(d, d, dtype=torch.float64) for _ in range(L)]
    xt = [torch.zeros(d, d, dtype=torch.float64) for _ in range(L)]
    sx = [torch.zeros(d, dtype=torch.float64) for _ in range(L)]
    stt = [torch.zeros(d, dtype=torch.float64) for _ in range(L)]
    n = 0
    for w in fit:
        traj = st.prefill(w)[3].double()
        n += traj.shape[1]
        for l in range(L):
            x, t = traj[l], traj[l + 1] - traj[l]
            xx[l] += x.T @ x
            xt[l] += x.T @ t
            sx[l] += x.sum(0)
            stt[l] += t.sum(0)
    coarse, r2 = [], []
    htraj = st.prefill(held)[3].double()
    for l in range(L):
        mx, mt = sx[l] / n, stt[l] / n
        cxx = xx[l] / n - torch.outer(mx, mx)
        cxt = xt[l] / n - torch.outer(mx, mt)
        lam = ridge * torch.diagonal(cxx).mean()
        A = torch.linalg.solve(cxx + lam * torch.eye(d, dtype=cxx.dtype), cxt)
        b = mt - mx @ A
        x, t = htraj[l], htraj[l + 1] - htraj[l]
        resid = t - (x @ A + b)
        r2.append(1 - (resid.pow(2).sum() / (t - t.mean(0)).pow(2).sum()).item())
        coarse.append((A.float(), b.float()))
    st.coarse = coarse
    report["coarse_fit"] = {"tokens": n, "ridge": ridge, "heldout_r2": r2}
    print(f"coarse fit on {n} tokens: held-out R^2 per layer " + " ".join(f"{v:.2f}" for v in r2), flush=True)


def validate(st, tok, report):
    """Our layer evaluation against the Hugging Face forward pass; abort on mismatch."""
    ids = torch.tensor(tok(PROMPTS[0] + " the fifteenth century, when")["input_ids"])
    ref = st.model(ids[None]).logits[0].float()
    lg, ks, vs, _ = st.prefill(ids)
    d_pre = (lg - ref).abs().max().item() / ref.abs().max().item()
    # The decode-row path: the last token as a row against the cache of the others.
    T = ids.shape[0]
    h = st.embed(ids[T - 1 :]).float()
    for l in range(st.L):
        h, _, _ = st.layer_rows(l, h, torch.tensor([T - 1]), ks[l][None, : T - 1], vs[l][None, : T - 1])
    d_row = (st.logits(h)[0] - ref[-1]).abs().max().item() / ref.abs().max().item()
    agree = bool((lg.argmax(-1) == ref.argmax(-1)).all())
    report["validation"] = {"prefill_rel_maxdiff": d_pre, "row_rel_maxdiff": d_row, "argmax_agree": agree}
    print(f"validation: prefill rel {d_pre:.2e}, row rel {d_row:.2e}, argmax agree {agree}", flush=True)
    if not (d_pre < 1e-4 and d_row < 1e-4 and agree):
        raise SystemExit("layer evaluation does not reproduce the Hugging Face forward pass")


class Iter:
    """A batch of independent fixed-point solves, one per row, advanced one sweep at a time."""

    def __init__(self, st, maps, ms, y0, Y, lam):
        self.st, self.maps, self.y0, self.Y, self.lam = st, maps, y0, Y, lam
        self.ms = [int(str(m).rstrip("s")) for m in ms]
        self.safe = [str(m).endswith("s") for m in ms]
        self.count = [0] * len(maps)
        self.hist = [[] for _ in maps]  # (G, residual) pairs, flattened

    def sweep(self, rows, pos, ck, cv):
        """Advance `rows` (indices) by one sweep. Returns the per-layer k, v of this sweep for those rows."""
        st = self.st
        y0 = self.y0[rows]
        Yr = self.Y[rows]
        X = torch.cat([y0[:, None], Yr[:, :-1]], 1)
        F = torch.empty_like(Yr)
        ks, vs = [], []
        for l in range(st.L):
            F[:, l], k, v = st.layer_rows(l, X[:, l], pos[rows], ck(l, rows), cv(l, rows))
            ks.append(k)
            vs.append(v)
        G = F.clone()
        pre = torch.tensor([self.maps[r] == "prefix" for r in rows])
        if pre.any():
            G[pre] = y0[pre][:, None] + torch.cumsum(F[pre] - X[pre], 1)
        par = torch.tensor([self.maps[r] == "parareal" for r in rows])
        if par.any():
            Xp, Fp = X[par], F[par]
            prev = y0[par]
            out = []
            for l in range(st.L):
                prev = st.c(l, prev) + Fp[:, l] - st.c(l, Xp[:, l])
                out.append(prev)
            G[par] = torch.stack(out, 1)
        res = []
        for i, r in enumerate(rows):
            self.count[r] += 1
            g = G[i].reshape(-1).double()
            y = Yr[i].reshape(-1).double()
            rk = g - y
            res.append((rk.norm() / y.norm().clamp_min(1e-30)).item())
            m = self.ms[r]
            if m == 0:
                self.Y[r] = G[i]
                continue
            h = self.hist[r]
            h.append((g, rk))
            if len(h) > m + 1:
                h.pop(0)
            if len(h) == 1:
                self.Y[r] = G[i]
                continue
            dR = torch.stack([h[j + 1][1] - h[j][1] for j in range(len(h) - 1)], 1)
            dG = torch.stack([h[j + 1][0] - h[j][0] for j in range(len(h) - 1)], 1)
            A = dR.T @ dR
            A = A + self.lam * torch.trace(A) / A.shape[0] * torch.eye(A.shape[0], dtype=A.dtype)
            gamma = torch.linalg.solve(A, dR.T @ rk)
            self.Y[r] = (g - dG @ gamma).float().view_as(self.Y[r])
            if self.safe[r]:
                kh = min(self.count[r], st.L)
                self.Y[r, :kh] = G[i, :kh]
        return ks, vs, res


def variants(names):
    out = []
    for n in names.split(","):
        mp, init, m = n.split(":")
        int(m.rstrip("s"))
        out.append((n, mp, init, m))
    return out


def init_one(st, init, y0, prev_y0, prev_Y):
    """Starting trajectory [L, d] for one row."""
    if init == "cold":
        return y0[None].expand(st.L, -1).clone()
    if init == "warm":
        return prev_Y.clone()
    if init == "shift":
        return prev_Y + (y0 - prev_y0)[None]
    if init == "coarse":
        return st.coarse_pass(y0[None])[0]
    raise SystemExit(f"unknown start {init}")


def kl(p_logits, q_logits):
    lp = torch.log_softmax(p_logits.double(), -1)
    lq = torch.log_softmax(q_logits.double(), -1)
    return (lp.exp() * (lp - lq)).sum(-1)


def converge(st, tok, args, report):
    var = variants(args.variants)
    L = st.L
    kmax = args.kmax or L
    per = {n: [] for n, *_ in var}
    for pi, prompt in enumerate(PROMPTS[: args.prompts]):
        ids = torch.tensor(tok(prompt)["input_ids"])
        lg, ks, vs, traj = st.prefill(ids)
        ck = [k.clone() for k in ks]
        cv = [v.clone() for v in vs]
        prev_Y, prev_y0 = traj[1:, -1].clone(), traj[0, -1].clone()
        nxt = lg[-1].argmax().item()
        for t in range(args.tokens):
            t0 = time.time()
            pos_i = ids.shape[0] + t
            y0 = st.embed(torch.tensor([nxt])).float()[0]
            # Exact sequential trajectory and K/V.
            h = y0[None]
            Ys, kx, vx = [], [], []
            for l in range(L):
                h, k, v = st.layer_rows(l, h, torch.tensor([pos_i]), ck[l][None], cv[l][None])
                Ys.append(h[0])
                kx.append(k)
                vx.append(v)
            Ystar = torch.stack(Ys)
            ex_logits = st.logits(h)[0]
            ex_tok = ex_logits.argmax().item()
            R = len(var)
            it = Iter(st, [mp for _, mp, _, _ in var], [m for *_, m in var], y0[None].expand(R, -1).clone(),
                      torch.stack([init_one(st, init, y0, prev_y0, prev_Y) for _, _, init, _ in var]), args.lam)
            pos = torch.full((R,), pos_i)
            recs = [{"tok": [], "kl": [], "err": [], "res": []} for _ in var]
            rows = list(range(R))
            ystar_n = Ystar.double().norm()
            for k in range(1, kmax + 1):
                _, _, res = it.sweep(rows, pos, lambda l, rr: ck[l][None].expand(len(rr), -1, -1, -1),
                                     lambda l, rr: cv[l][None].expand(len(rr), -1, -1, -1))
                lgk = st.logits(it.Y[:, -1])
                kls = kl(ex_logits[None], lgk)
                for r in range(R):
                    recs[r]["tok"].append(int(lgk[r].argmax().item() == ex_tok))
                    recs[r]["kl"].append(kls[r].item())
                    recs[r]["err"].append(((it.Y[r].double() - Ystar.double()).norm() / ystar_n).item())
                    recs[r]["res"].append(res[r])  # residual of iterate k - 1
            for (n, *_), rec in zip(var, recs):
                tk = rec["tok"]
                settle = next((k + 1 for k in range(kmax) if all(tk[k:])), None)
                rec["k_token"] = settle
                rec["k_err1e-3"] = next((k + 1 for k in range(kmax) if rec["err"][k] < 1e-3), None)
                rec["k_err1e-5"] = next((k + 1 for k in range(kmax) if rec["err"][k] < 1e-5), None)
                per[n].append(rec)
            line = " ".join(f"{n}={rec['k_token']}/{rec['k_err1e-3']}" for (n, *_), rec in zip(var, recs))
            print(f"p{pi} t{t} tok {ex_tok!r}: k_token/k_err1e-3 {line} ({time.time() - t0:.0f}s)", flush=True)
            for l in range(L):
                ck[l] = torch.cat([ck[l], kx[l]])
                cv[l] = torch.cat([cv[l], vx[l]])
            prev_Y, prev_y0 = Ystar, y0
            nxt = ex_tok
    summ = {}
    for n, *_ in var:
        recs = per[n]
        kt = [r["k_token"] for r in recs]
        ke = [r["k_err1e-3"] for r in recs]
        by_k = []
        for k in range(kmax):
            by_k.append({
                "k": k + 1,
                "tok_match": sum(r["tok"][k] for r in recs) / len(recs),
                "kl_mean": sum(r["kl"][k] for r in recs) / len(recs),
                "err_median": sorted(r["err"][k] for r in recs)[len(recs) // 2],
            })
        summ[n] = {
            "k_token_mean": sum(x if x else kmax + 1 for x in kt) / len(kt),
            "k_token_max": max(x if x else kmax + 1 for x in kt),
            "k_token_hist": {str(x): kt.count(x) for x in sorted(set(kt), key=lambda z: z or 999)},
            "k_err1e-3_mean": sum(x if x else kmax + 1 for x in ke) / len(ke),
            "by_k": by_k,
        }
        print(f"{n:>18}: k_token mean {summ[n]['k_token_mean']:.2f} max {summ[n]['k_token_max']} | "
              f"k_err1e-3 mean {summ[n]['k_err1e-3_mean']:.2f} | match@k "
              + " ".join(f"{b['tok_match']:.2f}" for b in by_k[: min(kmax, 18)]), flush=True)
    report["converge"] = {"L": L, "kmax": kmax, "steps": len(per[var[0][0]]), "variants": summ, "raw": per}


def tokens_mode(st, tok, args, report):
    """Jacobi decoding over tokens: committed tokens per full-depth pass, exact greedy by construction."""
    out = {}
    refs = []
    for prompt in PROMPTS[: args.prompts]:  # sequential greedy, the reference every window must reproduce
        ids = torch.tensor(tok(prompt)["input_ids"])
        lg2, ks2, vs2, _ = st.prefill(ids)
        ck2, cv2 = [k.clone() for k in ks2], [v.clone() for v in vs2]
        seq = [lg2[-1].argmax().item()]
        while len(seq) < args.gen_tokens:
            l1, k1, v1 = st.extend(torch.tensor([seq[-1]]), ck2, cv2)
            for l in range(st.L):
                ck2[l] = torch.cat([ck2[l], k1[l]])
                cv2[l] = torch.cat([cv2[l], v1[l]])
            seq.append(l1[-1].argmax().item())
        refs.append(seq)
    for n in [int(x) for x in args.windows_tok.split(",")]:
        for guess in ("jacobi", "ngram"):
            passes = committed = 0
            per_prompt = []
            for prompt, seq in zip(PROMPTS[: args.prompts], refs):
                ids = torch.tensor(tok(prompt)["input_ids"])
                lg, ks, vs, _ = st.prefill(ids)
                ck, cv = [k.clone() for k in ks], [v.clone() for v in vs]
                ctx = ids.tolist()
                ctx.append(lg[-1].argmax().item())  # first generated token: one ordinary pass (the prefill)
                gen, pp = 1, 1
                pred = [ctx[-1]] * n  # previous pass's predictions for the window
                ref = list(ctx)
                while gen < args.gen_tokens:
                    window = list(pred)
                    if guess == "ngram":
                        a, b = ctx[-2], ctx[-1]
                        for j in range(len(ctx) - 3, -1, -1):
                            if ctx[j] == a and ctx[j + 1] == b:
                                cand = ctx[j + 2 : j + 2 + n]
                                window = cand + window[len(cand):]
                                break
                    inp = torch.tensor([ctx[-1]] + window)
                    lgw, kw, vw = st.extend(inp, ck, cv)
                    g = lgw.argmax(-1).tolist()  # g[i]: greedy token after inp[: i + 1]
                    acc = 1
                    while acc <= n and window[acc - 1] == g[acc - 1]:
                        acc += 1
                    acc = min(acc, args.gen_tokens - gen)
                    # Commit inp[0 .. acc - 1]'s K/V (the last committed token, plus accepted guesses) and g[0 .. acc - 1].
                    for l in range(st.L):
                        ck[l] = torch.cat([ck[l], kw[l][:acc]])
                        cv[l] = torch.cat([cv[l], vw[l][:acc]])
                    ctx.extend(g[:acc])
                    gen += acc
                    pp += 1
                    pred = g[acc:] + [g[-1]] * acc
                    pred = pred[:n]
                if ctx[len(ids):] != seq:
                    raise SystemExit(f"window {n} {guess}: parallel decoding diverged from sequential greedy")
                passes += pp
                committed += gen
                per_prompt.append(gen / pp)
            key = f"{guess}@n{n}"
            out[key] = {"tokens_per_pass": committed / passes, "per_prompt": per_prompt, "passes": passes,
                        "tokens": committed, "forwards_per_pass": n + 1}
            print(f"{key:>12}: {committed / passes:.3f} tokens/pass over {committed} tokens (per prompt "
                  + " ".join(f"{x:.2f}" for x in per_prompt) + ")", flush=True)
    report["tokens"] = out


def fixed(st, tok, args, report):
    """Teacher-forced NLL / top-1 at fixed K with self-written caches; then greedy-generation agreement."""
    var = variants(args.variants)
    Ks = [int(x) for x in args.ks.split(",")]
    runs = [(n, mp, init, m, K) for (n, mp, init, m) in var for K in Ks]
    L = st.L
    from datasets import load_dataset

    text = "\n\n".join(t for t in load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1", split="test")["text"]
                       if len(t) > 200)
    all_ids = tok(text)["input_ids"]
    if len(all_ids) < args.windows * (args.ctx + args.steps) * 3:
        raise SystemExit("not enough test text for the requested windows")
    res = {f"{n}@K{K}": {"nll": 0.0, "top1": 0, "n": 0} for (n, _, _, _, K) in runs}
    exact = {"nll": 0.0, "n": 0}
    for w in range(args.windows):
        ids = torch.tensor(all_ids[w * (args.ctx + args.steps) * 3 : w * (args.ctx + args.steps) * 3 + args.ctx + args.steps + 1])
        lg_all, _, _, _ = st.prefill(ids)  # exact teacher-forced reference
        lg_ctx, ks, vs, traj = st.prefill(ids[: args.ctx])
        R = len(runs)
        Smax = args.ctx + args.steps
        CK = [torch.zeros(R, Smax, st.nkv, st.hd) for _ in range(L)]
        CV = [torch.zeros(R, Smax, st.nkv, st.hd) for _ in range(L)]
        for l in range(L):
            CK[l][:, : args.ctx] = ks[l]
            CV[l][:, : args.ctx] = vs[l]
        prev_Y = traj[1:, -1][None].expand(R, -1, -1).clone()
        prev_y0 = traj[0, -1][None].expand(R, -1).clone()
        t0 = time.time()
        for s in range(args.steps):
            p = args.ctx + s
            y0 = st.embed(ids[p : p + 1]).float()[0]
            Y0 = torch.stack([init_one(st, init, y0, prev_y0[r], prev_Y[r]) for r, (_, _, init, _, _) in enumerate(runs)])
            it = Iter(st, [mp for _, mp, _, _, _ in runs], [m for *_, m, _ in runs], y0[None].expand(R, -1).clone(),
                      Y0, args.lam)
            pos = torch.full((R,), p)
            for k in range(1, max(Ks) + 1):
                rows = [r for r, run in enumerate(runs) if run[4] >= k]
                ri = torch.tensor(rows)
                kk, vv, _ = it.sweep(rows, pos, lambda l, rr: CK[l][torch.tensor(rr), :p],
                                     lambda l, rr: CV[l][torch.tensor(rr), :p])
                last = [i for i, r in enumerate(rows) if runs[r][4] == k]
                if last:
                    rl = ri[last]
                    for l in range(L):
                        CK[l][rl, p] = kk[l][last]
                        CV[l][rl, p] = vv[l][last]
            lgk = st.logits(it.Y[:, -1])
            tgt = ids[p + 1].item()
            ex_top = lg_all[p].argmax().item()
            lsm = torch.log_softmax(lgk.double(), -1)
            for r, (n, _, _, _, K) in enumerate(runs):
                e = res[f"{n}@K{K}"]
                e["nll"] -= lsm[r, tgt].item()
                e["top1"] += int(lgk[r].argmax().item() == ex_top)
                e["n"] += 1
            exact["nll"] -= torch.log_softmax(lg_all[p].double(), -1)[tgt].item()
            exact["n"] += 1
            prev_Y = it.Y.clone()
            prev_y0 = y0[None].expand(R, -1).clone()
            if s % 16 == 15:
                print(f"window {w} step {s + 1}/{args.steps} ({time.time() - t0:.0f}s)", flush=True)
    ppl_ex = math.exp(exact["nll"] / exact["n"])
    out = {"exact_ppl": ppl_ex, "positions": exact["n"], "runs": {}}
    print(f"exact teacher-forced ppl {ppl_ex:.4f} over {exact['n']} positions", flush=True)
    for key, e in res.items():
        ppl = math.exp(e["nll"] / e["n"])
        out["runs"][key] = {"ppl": ppl, "ppl_ratio": ppl / ppl_ex, "top1_agree": e["top1"] / e["n"]}
        print(f"{key:>24}: ppl {ppl:.4f} (x{ppl / ppl_ex:.4f}) top1 agree {e['top1'] / e['n']:.4f}", flush=True)
    report["fixed"] = out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--mode", choices=["converge", "fixed", "tokens"], required=True)
    ap.add_argument("--windows-tok", default="4,8,16")
    ap.add_argument("--gen-tokens", type=int, default=64)
    ap.add_argument("--variants", default="jacobi:cold:0,jacobi:warm:0,prefix:cold:0,prefix:warm:0,prefix:shift:0,"
                    "prefix:cold:4,prefix:warm:4,jacobi:warm:4")
    ap.add_argument("--prompts", type=int, default=4)
    ap.add_argument("--tokens", type=int, default=8)
    ap.add_argument("--kmax", type=int, default=0)
    ap.add_argument("--lam", type=float, default=1e-8)
    ap.add_argument("--ks", default="2,3,4,6,9,12,18")
    ap.add_argument("--ctx", type=int, default=64)
    ap.add_argument("--steps", type=int, default=64)
    ap.add_argument("--windows", type=int, default=2)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--calib-tokens", type=int, default=4096)
    ap.add_argument("--ridge", type=float, default=1e-3)
    ap.add_argument("--json", required=True)
    args = ap.parse_args()
    torch.set_num_threads(args.threads)
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tok = AutoTokenizer.from_pretrained(args.model)
    model = AutoModelForCausalLM.from_pretrained(args.model, dtype=torch.float32, attn_implementation="eager").eval()
    st = Stack(model)
    report = {"model": args.model, "L": st.L, "args": vars(args)}
    validate(st, tok, report)
    if any(p in args.variants for p in ("parareal", "coarse")):
        fit_coarse(st, tok, args.calib_tokens, args.ridge, report)
    t0 = time.time()
    {"converge": converge, "fixed": fixed, "tokens": tokens_mode}[args.mode](st, tok, args, report)
    report["seconds"] = time.time() - t0
    with open(args.json, "w") as f:
        json.dump(report, f)


if __name__ == "__main__":
    main()
