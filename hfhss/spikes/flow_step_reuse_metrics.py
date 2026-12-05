"""Scores the images and statistics written by `flow_step_reuse.py`.

Per variant: LPIPS (AlexNet) and PSNR against the reference image of the same prompt and seed, CLIP score
(ViT-L/14 image-text cosine x 100), wall seconds, and the dark gate budget relative to the reference
(spline gates and secret products summed over the run, from the counters in `runs.jsonl`).

`--stats`: from the sampled input trajectories of the reference runs, per site kind (SiLU gate input, attention
score) and per lag (1 and 2 steps, the lags a K = 3 reuse schedule sees):
* `range_ratio`: max |x| over the run divided by max |x_s - x_(s - lag)|; the factor by which a table indexed by the
  step delta would be narrower than one indexed by the input (the proposal claims 8-16x);
* `bucket_change`: the fraction of sampled elements whose spline bucket (the calibrated grid of the run: 256
  buckets for SiLU, 2048 for the exponent) differs between step s - lag and step s;
* the same split into the first, middle and last third of the steps.
"""

import argparse
import glob
import json
import os
from collections import defaultdict

import numpy as np


def stats(out):
    cal = json.load(open(os.path.join(out, "calibration.json")))
    cal = cal.get("domains", cal)
    res = {}
    for f in sorted(glob.glob(os.path.join(out, "traj_*.npz"))):
        z = np.load(f)
        acc = defaultdict(lambda: defaultdict(list))
        for key in z.files:
            kind, b, s = key.split("_")
            site = int(s[1:])
            x = z[key].astype(np.float64)  # [steps, n]
            r = cal.get(f"{'silu' if kind == 'silu' else 'attn'}:{site}")
            if kind == "silu":
                lo, w = -1.05 * r, 2.1 * r / 256
            else:
                lo, w = None, 1.05 * r / 2048
            n = x.shape[0]
            for lag in (1, 2):
                d = x[lag:] - x[:-lag]
                acc[(kind, lag)]["range_ratio"].append(np.abs(x).max() / max(np.abs(d).max(), 1e-30))
                acc[(kind, lag)]["range_ratio_p999"].append(
                    np.quantile(np.abs(x), 0.999) / max(np.quantile(np.abs(d), 0.999), 1e-30))
                if kind == "silu":
                    bk = np.floor((x - lo) / w).clip(0, 255)
                    ch = bk[lag:] != bk[:-lag]
                else:
                    # Scores are sampled unshifted; the row shift moves every score of a row together, so the
                    # bucket of a score changes at least when its own move exceeds a bucket width less the shift's
                    # move. Reported: the fraction whose move exceeds one bucket width (an estimate).
                    ch = np.abs(d) > w
                acc[(kind, lag)]["bucket_change"].append(ch.mean())
                thirds = np.array_split(np.arange(ch.shape[0]), 3)
                for name, idx in zip(("early", "mid", "late"), thirds):
                    acc[(kind, lag)][f"bucket_change_{name}"].append(ch[idx].mean())
        for (kind, lag), m in acc.items():
            res.setdefault(f"{kind}_lag{lag}", defaultdict(list))
            for k, v in m.items():
                res[f"{kind}_lag{lag}"][k].extend(v)
    summary = {}
    for k, m in res.items():
        summary[k] = {
            mk: {"median": float(np.median(v)), "min": float(np.min(v)), "max": float(np.max(v)), "sites": len(v)}
            for mk, v in m.items()
        }
    return summary


def images(out, device):
    import lpips
    import torch
    from PIL import Image
    from transformers import CLIPModel, CLIPProcessor

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "flow_step_reuse.py")) as fh:
        src = fh.read()
    ns = {}
    start = src.index("PROMPTS = [")
    end = src.index("]\n", start) + 2
    exec(src[start:end], ns)
    prompts = ns["PROMPTS"]

    runs = {}
    for line in open(os.path.join(out, "runs.jsonl")):
        r = json.loads(line)
        runs[(r["variant"], r["prompt"])] = r
    lp = lpips.LPIPS(net="alex").to(device)
    clip = CLIPModel.from_pretrained("openai/clip-vit-large-patch14").to(device).eval()
    proc = CLIPProcessor.from_pretrained("openai/clip-vit-large-patch14")

    def load(fn):
        a = np.asarray(Image.open(fn).convert("RGB"), dtype=np.float32) / 255.0
        return a

    def to_t(a):
        return torch.from_numpy(a).permute(2, 0, 1)[None].to(device) * 2 - 1

    per = defaultdict(lambda: defaultdict(list))
    with torch.no_grad():
        for (v, p), r in sorted(runs.items()):
            fn = os.path.join(out, f"{v}_{p:02d}.png")
            rf = os.path.join(out, f"ref_{p:02d}.png")
            if not (os.path.exists(fn) and os.path.exists(rf)):
                continue
            a, b = load(fn), load(rf)
            per[v]["lpips"].append(float(lp(to_t(a), to_t(b)).item()))
            mse = float(((a - b) ** 2).mean())
            per[v]["psnr"].append(10 * np.log10(1.0 / max(mse, 1e-12)))
            inp = proc(text=[prompts[p]], images=Image.open(fn).convert("RGB"), return_tensors="pt").to(device)
            o = clip(**inp)
            ie = o.image_embeds / o.image_embeds.norm(dim=-1, keepdim=True)
            te = o.text_embeds / o.text_embeds.norm(dim=-1, keepdim=True)
            per[v]["clip"].append(float((ie * te).sum()) * 100)
            per[v]["seconds"].append(r["seconds"])
            g = r["gates"]
            per[v]["spline_gates"].append(g["silu_spline"] + g["exp_spline"])
            per[v]["silu_gates"].append(g["silu_spline"])
            per[v]["exp_gates"].append(g["exp_spline"])
            per[v]["products"].append(g["products"])
            per[v]["prompt"].append(p)
    ref_g = np.mean(per["ref"]["spline_gates"]) if "ref" in per else None
    summary = {}
    for v, m in per.items():
        s = {"n": len(m["lpips"])}
        for k in ("lpips", "psnr", "clip", "seconds"):
            x = np.array(m[k])
            s[k] = {"mean": float(x.mean()), "sd": float(x.std(ddof=1)) if len(x) > 1 else 0.0,
                    "max": float(x.max()), "min": float(x.min())}
        s["spline_gates_rel_ref"] = float(np.mean(m["spline_gates"]) / ref_g) if ref_g else None
        s["spline_gates"] = float(np.mean(m["spline_gates"]))
        s["silu_gates"] = float(np.mean(m["silu_gates"]))
        s["exp_gates"] = float(np.mean(m["exp_gates"]))
        s["products"] = float(np.mean(m["products"]))
        s["per_prompt_lpips"] = dict(zip(m["prompt"], m["lpips"]))
        s["per_prompt_clip"] = dict(zip(m["prompt"], m["clip"]))
        summary[v] = s
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--stats", action="store_true")
    ap.add_argument("--images", action="store_true")
    ap.add_argument("--device", default="cuda")
    ap.add_argument("--json", required=True)
    a = ap.parse_args()
    res = {}
    if a.stats:
        res["stats"] = stats(a.out)
    if a.images:
        res["images"] = images(a.out, a.device)
    json.dump(res, open(a.json, "w"), indent=1, sort_keys=True)
    print(json.dumps(res, indent=1, sort_keys=True)[:6000])


if __name__ == "__main__":
    main()
