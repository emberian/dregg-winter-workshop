"""Loss gap per multiplicative-depth budget when a bilinear core replaces a block of a target LM.

Idea (b) of the FHE-native lane: replace a few consecutive blocks of a pretrained model with a
core that has no RMSNorm and no SiLU, whose only nonlinearity is a bilinear gate
(x W1) * (x W2), with input re-injection, trained by layer-wise hidden-state distillation
(MOHAWK/RADLADS stage 2). Sequence mixing inside the core is a causal depthwise dilated
convolution (a ct x pt operation), the same in every student, so students differ only in the
nonlinearity.

Kill criterion (written before running). With gap closure
    g = (CE_drop - CE_student) / (CE_drop - CE_teacher),
where CE_drop is the spliced model with the replaced blocks deleted (identity):
  * kill if the bilinear core at multiplicative depth 8 closes less than half the gap, or does
    not beat the depth-0 linear student by more than the run-to-run noise;
  * promote if depth <= 4 closes >= 80% of the gap and is within 0.05 nats of the
    unconstrained reference (same core with RMSNorm + SiLU-GLU), at this tiny scale;
  * otherwise 'needs': report which ingredient is missing.
Also reported: the activation range the core needs (max |activation| over the test set), since a
norm-free core evaluated in fixed point must hold it without overflow.

Steps: --stage cache   teacher hidden states entering block LO and leaving block HI-1
       --stage train   one student, MSE on the residual delta, then spliced next-token CE
"""
import argparse, json, math, os, time
import numpy as np, torch, torch.nn as nn, torch.nn.functional as F

ap = argparse.ArgumentParser()
ap.add_argument("--stage", choices=["cache", "train"], required=True)
ap.add_argument("--model", default="models/SmolLM2-360M")
ap.add_argument("--labels", default="labels_smol360.npz", help="token stream from target_labels.py")
ap.add_argument("--lo", type=int, default=12)
ap.add_argument("--hi", type=int, default=16)
ap.add_argument("--seq", type=int, default=256)
ap.add_argument("--train_seqs", type=int, default=1200)
ap.add_argument("--test_seqs", type=int, default=160)
ap.add_argument("--cache", default="hcache_12_16.pt")
ap.add_argument("--student", default="bilinear", choices=["drop", "linear", "bilinear", "reference"])
ap.add_argument("--depth", type=int, default=4, help="number of passes (one gate each)")
ap.add_argument("--tied", type=int, default=1, help="1: one pass weight-tied and looped")
ap.add_argument("--gate", type=int, default=1920)
ap.add_argument("--steps", type=int, default=3000)
ap.add_argument("--bseq", type=int, default=8)
ap.add_argument("--lr", type=float, default=1e-3)
ap.add_argument("--threads", type=int, default=4)
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--out", default=None)
a = ap.parse_args()
torch.set_num_threads(a.threads)
torch.manual_seed(a.seed)


def load_teacher():
    from transformers import AutoModelForCausalLM
    return AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.float32).eval()


def sequences():
    """Fixed-length windows of the packed corpus that do not cross a document start."""
    Z = np.load(a.labels)
    tok, ds, lang = Z["tokens"].astype(np.int64), Z["doc_start"], Z["lang"]
    docid = np.cumsum(ds) - 1
    starts = [s for s in range(0, len(tok) - a.seq, a.seq) if docid[s] == docid[s + a.seq - 1]]
    rng = np.random.default_rng(0)
    test = [s for s in starts if docid[s] % 10 == 9]  # same document split as drafter_acceptance
    train = [s for s in starts if docid[s] % 10 != 9]
    rng.shuffle(test); rng.shuffle(train)
    pick = lambda ss, n: torch.from_numpy(np.stack([tok[s:s + a.seq] for s in ss[:n]]))
    langs = lambda ss, n: torch.from_numpy(np.array([lang[s] for s in ss[:n]]))
    return pick(train, a.train_seqs), pick(test, a.test_seqs), langs(test, a.test_seqs)


if a.stage == "cache":
    m = load_teacher()
    tr, te, te_lang = sequences()
    out = {}
    with torch.inference_mode():
        for name, X in (("train", tr), ("test", te)):
            H0, H1, ce = [], [], []
            for i in range(0, len(X), 8):
                o = m(input_ids=X[i:i + 8], output_hidden_states=True)
                H0.append(o.hidden_states[a.lo].half()); H1.append(o.hidden_states[a.hi].half())
                ce.append(F.cross_entropy(o.logits[:, :-1].flatten(0, 1), X[i:i + 8, 1:].flatten(), reduction="none").view(-1, a.seq - 1))
                print(name, i, len(X), flush=True)
            out[name] = {"ids": X, "h_in": torch.cat(H0), "h_out": torch.cat(H1), "teacher_ce": torch.cat(ce)}
    out["test_lang"] = te_lang
    out["args"] = vars(a)
    torch.save(out, a.cache)
    raise SystemExit


class DilatedMix(nn.Module):
    """Causal depthwise convolution, kernel 4 at dilations 1, 4, 16, 64: a ct x pt mixer."""
    def __init__(s, d):
        super().__init__()
        s.dil = (1, 4, 16, 64)
        s.w = nn.Parameter(torch.zeros(len(s.dil), d, 4))
    def forward(s, z):  # z: (B, T, d)
        x = z.transpose(1, 2)
        y = 0
        for j, dl in enumerate(s.dil):
            y = y + F.conv1d(F.pad(x, (3 * dl, 0)), s.w[j].unsqueeze(1), dilation=dl, groups=x.shape[1])
        return y.transpose(1, 2)


class Pass(nn.Module):
    def __init__(s, d, kind):
        super().__init__()
        s.kind = kind
        s.mix = DilatedMix(d)
        if kind == "linear":
            s.lin = nn.Linear(d, d); nn.init.zeros_(s.lin.weight); nn.init.zeros_(s.lin.bias)
        else:
            s.w1 = nn.Linear(d, a.gate); s.w2 = nn.Linear(d, a.gate); s.wd = nn.Linear(a.gate, d)
            nn.init.zeros_(s.wd.weight); nn.init.zeros_(s.wd.bias)
            if kind == "reference":
                s.norm = nn.RMSNorm(d)
        s.inj = nn.Parameter(torch.zeros(d))
    def forward(s, z, x):
        z = z + s.mix(z)
        if s.kind == "linear":
            z = z + s.lin(z)
        elif s.kind == "bilinear":
            z = z + s.wd(s.w1(z) * s.w2(z))
        else:
            u = s.norm(z); z = z + s.wd(F.silu(s.w1(u)) * s.w2(u))
        return z + s.inj * x


class Core(nn.Module):
    """h_out = h_in + W_out z_K, z_0 = c_in * h_in, z_{k+1} = Pass_k(z_k) + inj_k * z_0.

    c_in is a static per-channel scale (the 'spectral-normalised weights + affine channel
    scale' replacement for RMSNorm): it does not depend on the token."""
    def __init__(s, d, kind, depth, tied):
        super().__init__()
        s.depth = depth
        s.c_in = nn.Parameter(torch.ones(d))
        n = 1 if tied else depth
        s.passes = nn.ModuleList(Pass(d, kind) for _ in range(n))
        s.out = nn.Linear(d, d); nn.init.zeros_(s.out.weight); nn.init.zeros_(s.out.bias)
        s.track = None
    def forward(s, h):
        x = h * s.c_in
        z = x
        for k in range(s.depth):
            z = s.passes[k % len(s.passes)](z, x)
            if s.track is not None:
                s.track = max(s.track, z.abs().max().item())
        return h + s.out(z)


C = torch.load(a.cache)
d = C["train"]["h_in"].shape[-1]
if a.student == "drop":
    core = None
else:
    core = Core(d, a.student, a.depth, a.tied)
Hin, Hout = C["train"]["h_in"], C["train"]["h_out"]
delta_var = (Hout.float() - Hin.float()).var().item()
# Inputs are standardised by one global scalar (a ct x pt constant), never per token.
in_scale = Hin.float().std().item()
log = {"args": vars(a), "delta_var": delta_var, "in_scale": in_scale}
t0 = time.time()
if core is not None:
    opt = torch.optim.AdamW(core.parameters(), lr=a.lr, weight_decay=0.0)
    sched = torch.optim.lr_scheduler.OneCycleLR(opt, max_lr=a.lr, total_steps=a.steps, pct_start=0.1)
    nonfinite = 0
    for step in range(a.steps):
        i = torch.randint(0, len(Hin), (a.bseq,))
        hi, ho = Hin[i].float() / in_scale, Hout[i].float() / in_scale
        loss = F.mse_loss(core(hi), ho) / (delta_var / in_scale ** 2)
        if not torch.isfinite(loss):
            nonfinite += 1
            opt.zero_grad(); continue
        opt.zero_grad(); loss.backward()
        torch.nn.utils.clip_grad_norm_(core.parameters(), 1.0)
        opt.step(); sched.step()
        if step % 250 == 0:
            print(f"step {step} fvu {loss.item():.4f} {time.time()-t0:.0f}s", flush=True)
    log["nonfinite_steps"] = nonfinite
    log["train_s"] = time.time() - t0
    log["params"] = sum(p.numel() for p in core.parameters())

# test: fraction of the residual delta's variance unexplained, activation range, spliced CE
T = C["test"]
with torch.no_grad():
    if core is not None:
        core.eval(); core.track = 0.0
        preds = torch.cat([core(T["h_in"][i:i + 8].float() / in_scale) * in_scale for i in range(0, len(T["h_in"]), 8)])
        log["max_abs_core_activation_scaled"] = core.track
        core.track = None
    else:
        preds = T["h_in"].float()
    dv = (T["h_out"].float() - T["h_in"].float()).var().item()
    log["test_fvu"] = F.mse_loss(preds, T["h_out"].float()).item() / dv
log["max_abs_h_in_scaled"] = (T["h_in"].float().abs().max() / in_scale).item()

teacher = load_teacher()
layers = teacher.model.layers
state = {}

def first_hook(mod, args, kwargs, output):
    h = args[0] if args else kwargs["hidden_states"]
    y = (core(h / in_scale) * in_scale) if core is not None else h
    return (y,) + tuple(output[1:]) if isinstance(output, tuple) else y

def skip_hook(mod, args, kwargs, output):
    h = args[0] if args else kwargs["hidden_states"]
    return (h,) + tuple(output[1:]) if isinstance(output, tuple) else h

hooks = [layers[a.lo].register_forward_hook(first_hook, with_kwargs=True)]
hooks += [layers[j].register_forward_hook(skip_hook, with_kwargs=True) for j in range(a.lo + 1, a.hi)]
ces = []
with torch.inference_mode():
    for i in range(0, len(T["ids"]), 8):
        X = T["ids"][i:i + 8]
        lg = teacher(input_ids=X).logits
        ces.append(F.cross_entropy(lg[:, :-1].flatten(0, 1), X[:, 1:].flatten(), reduction="none").view(-1, a.seq - 1))
ce = torch.cat(ces)
log["spliced_ce"] = ce.mean().item()
log["teacher_ce"] = T["teacher_ce"].mean().item()
langs = C["test_lang"]
for li in sorted(set(langs.tolist())):
    log[f"spliced_ce_lang{li}"] = ce[langs == li].mean().item()
    log[f"teacher_ce_lang{li}"] = T["teacher_ce"][langs == li].mean().item()
print(json.dumps(log, indent=1))
out = a.out or f"core_{a.student}_d{a.depth}_t{a.tied}_s{a.seed}.json"
json.dump(log, open(out, "w"), indent=1)
