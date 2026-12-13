"""Evaluation suite for `Bonsai-2B-Algebraic3`: Perplexity (PPL), KL fidelity, greedy decode, and MTP speculative speedup."""

from __future__ import annotations

import argparse
import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import torch
import torch.nn.functional as F

from .config import AttnMixerMode, FfnMode, GdnMixerMode, NormMode
from .gguf_io import BonsaiGgufReader
from .model import BonsaiAlgebraicModel, BonsaiDecoderLayer


@dataclass
class EvalMetrics:
    stage: str
    ce_loss: float
    perplexity: float
    token_top1_acc: float
    teacher_kl: Optional[float]
    teacher_top1_agreement: Optional[float]
    active_rmsnorms: int
    folded_identity_norms: int
    bilinear_ffns: int
    power_retention_layers: int
    bpmax_layers: int
    has_mtp: bool
    mtp_top1_agreement: Optional[float] = None


def audit_algebraic_operators(model: BonsaiAlgebraicModel) -> Dict[str, int]:
    """Count remaining non-polynomial `RMSNorm` barriers vs folded `IdentityScale` norms and algebraic mixers/FFNs."""
    active_rms = 1  # final `output_norm`
    folded_id = 0
    bilin = 0
    pr_layers = 0
    bpmax_layers = 0

    for layer in model.layers:
        assert isinstance(layer, BonsaiDecoderLayer)
        for nm in (layer.attn_norm, layer.post_attention_norm):
            if nm.mode == NormMode.RMS_NORM and (nm.is_anchor or float(nm.gate_g.item()) > 1e-6):
                active_rms += 1
            else:
                folded_id += 1
        if layer.ffn.ffn_mode == FfnMode.BILINEAR_GLU or float(layer.ffn.swish_beta.item()) <= 1e-7:
            bilin += 1
        if layer.gdn_mixer is not None and layer.gdn_mixer.mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
            pr_layers += 1
        if layer.attn_mixer is not None and layer.attn_mixer.mode == AttnMixerMode.BPMAX_P4:
            bpmax_layers += 1

    return {
        "active_rmsnorms": active_rms,
        "folded_identity_norms": folded_id,
        "bilinear_ffns": bilin,
        "power_retention_layers": pr_layers,
        "bpmax_layers": bpmax_layers,
    }


@torch.no_grad()
def evaluate_model(
    model: BonsaiAlgebraicModel,
    eval_batches: Sequence[torch.Tensor],
    teacher: Optional[BonsaiAlgebraicModel] = None,
    temperature: float = 1.0,
) -> EvalMetrics:
    """Evaluate next-token cross-entropy, perplexity, teacher KL/top-1 agreement, and optional MTP draft agreement."""
    was_training = model.training
    model.eval()
    if teacher is not None:
        teacher.eval()

    device = next(model.parameters()).device
    total_ce = 0.0
    total_correct = 0
    total_tokens = 0
    total_kl = 0.0
    total_agree = 0
    total_mtp_agree = 0
    total_mtp_tokens = 0

    for batch in eval_batches:
        raw_ids = batch.input_ids if hasattr(batch, "input_ids") else batch
        raw_doc_ids = batch.doc_ids.to(device) if (hasattr(batch, "doc_ids") and batch.doc_ids is not None) else None
        ids = raw_ids.to(device)
        if ids.shape[1] < 2:
            continue
        out = model(ids, compute_radial_loss=False, doc_ids=raw_doc_ids)
        logits = out.logits[:, :-1, :].float()  # [B, T-1, V]
        targets = ids[:, 1:]  # [B, T-1]
        v_sz = logits.shape[-1]

        ce = F.cross_entropy(logits.reshape(-1, v_sz), targets.reshape(-1), reduction="sum")
        total_ce += float(ce.item())
        preds = logits.argmax(dim=-1)
        total_correct += int((preds == targets).sum().item())
        ntok = int(targets.numel())
        total_tokens += ntok

        if teacher is not None:
            t_out = teacher(ids, compute_radial_loss=False, doc_ids=raw_doc_ids)
            t_logits = t_out.logits[:, :-1, :].float()
            t_probs = F.softmax(t_logits / temperature, dim=-1)
            s_log_probs = F.log_softmax(logits / temperature, dim=-1)
            kl = F.kl_div(s_log_probs, t_probs, reduction="batchmean") * (temperature ** 2)
            total_kl += float(kl.item()) * ids.shape[0] * (ids.shape[1] - 1)
            t_preds = t_logits.argmax(dim=-1)
            total_agree += int((preds == t_preds).sum().item())

        if model.mtp is not None and ids.shape[1] >= 3:
            _, mtp_logits = model.forward_mtp(ids, trunk_hidden=out.hidden, doc_ids=raw_doc_ids)
            # `mtp_logits[:, t]` predicts position `t + 2`, corresponding to `out.logits[:, t + 1]`
            mtp_pred = mtp_logits[:, :-1, :].argmax(dim=-1)
            trunk_pred_t2 = out.logits[:, 1:-1, :].argmax(dim=-1)
            total_mtp_agree += int((mtp_pred == trunk_pred_t2).sum().item())
            total_mtp_tokens += int(trunk_pred_t2.numel())

    if was_training:
        model.train()

    denom = max(1, total_tokens)
    mean_ce = total_ce / float(denom)
    ppl = math.exp(min(30.0, mean_ce))
    op_counts = audit_algebraic_operators(model)

    return EvalMetrics(
        stage=model.cfg.algebraic.stage,
        ce_loss=mean_ce,
        perplexity=ppl,
        token_top1_acc=total_correct / float(denom),
        teacher_kl=(total_kl / float(denom)) if teacher is not None else None,
        teacher_top1_agreement=(total_agree / float(denom)) if teacher is not None else None,
        active_rmsnorms=op_counts["active_rmsnorms"],
        folded_identity_norms=op_counts["folded_identity_norms"],
        bilinear_ffns=op_counts["bilinear_ffns"],
        power_retention_layers=op_counts["power_retention_layers"],
        bpmax_layers=op_counts["bpmax_layers"],
        has_mtp=model.mtp is not None,
        mtp_top1_agreement=(total_mtp_agree / float(total_mtp_tokens)) if total_mtp_tokens > 0 else None,
    )


@torch.no_grad()
def greedy_generate(
    model: BonsaiAlgebraicModel,
    prompt_ids: Sequence[int],
    max_new_tokens: int = 16,
) -> List[int]:
    """Stateful incremental greedy generation (`[prompt || generated]`, O(P + N) with persistent trunk KV/state)."""
    was_training = model.training
    model.eval()
    device = next(model.parameters()).device
    seq = list(int(t) for t in prompt_ids)
    if max_new_tokens <= 0:
        if was_training:
            model.train()
        return seq

    state = model.new_state(batch_size=1, device=device)
    inp = torch.tensor([seq], dtype=torch.long, device=device)
    out, _ = model.forward_stateful(inp, state)
    nxt = int(out.logits[0, -1, :].argmax().item())
    seq.append(nxt)
    for _ in range(max_new_tokens - 1):
        step_in = torch.tensor([[nxt]], dtype=torch.long, device=device)
        step_out, _ = model.forward_stateful(step_in, state)
        nxt = int(step_out.logits[0, -1, :].argmax().item())
        seq.append(nxt)
    if was_training:
        model.train()
    return seq


@torch.no_grad()
def speculative_generate_mtp(
    model: BonsaiAlgebraicModel,
    prompt_ids: Sequence[int],
    max_new_tokens: int = 16,
    draft_k: int = 2,
) -> Tuple[List[int], Dict[str, float]]:
    """Exact stateful greedy speculative decoding with `blk.{L}` MTP draft head (provably lossless vs `greedy_generate`).

    Maintains persistent `trunk_state` and canonical `mtp_kv` caches at exact advancing `pos0` (matching Rust
    `AlgebraicBonsaiModel::forward_tokens` / `forward_mtp`), committing strictly verified trunk hidden states
    into `mtp.hnorm` and rolling back rejected trunk draft tokens in O(1) without prompt re-prefills.
    """
    if model.mtp is None or max_new_tokens <= 0 or draft_k <= 0:
        seq = greedy_generate(model, prompt_ids, max_new_tokens=max_new_tokens)
        return seq, {
            "trunk_passes": float(max(0, max_new_tokens)),
            "drafted_total": 0.0,
            "accepted_drafts": 0.0,
            "accept_rate": 0.0,
            "tokens_per_trunk_pass": 1.0,
            "mtp_kv_len": 0.0,
        }

    was_training = model.training
    model.eval()
    device = next(model.parameters()).device
    seq = list(int(t) for t in prompt_ids)
    target_len = len(seq) + max_new_tokens
    trunk_passes = 0
    drafted_total = 0
    accepted_drafts = 0

    # 1. Initial stateful trunk prefill (`pos = 0..P`)
    trunk_state = model.new_state(batch_size=1, device=device)
    inp = torch.tensor([seq], dtype=torch.long, device=device)
    out, _ = model.forward_stateful(inp, trunk_state)
    trunk_passes += 1
    t1 = int(out.logits[0, -1, :].argmax().item())
    seq.append(t1)

    if len(seq) >= target_len:
        if was_training:
            model.train()
        return seq[:target_len], {
            "trunk_passes": float(trunk_passes),
            "drafted_total": 0.0,
            "accepted_drafts": 0.0,
            "accept_rate": 0.0,
            "tokens_per_trunk_pass": float((len(seq) - len(prompt_ids)) / max(1, trunk_passes)),
            "mtp_kv_len": 0.0,
        }

    # 2. Prefill canonical `mtp_kv` at `pos0 = 0` strictly from verified trunk hidden states `out.hidden` (`h_0..h_{P-1}`)
    #    paired with verified tokens `seq[1:]` (`p_1..p_{P-1}, t_1`) -> `mtp_kv.seq_len == P == trunk_state.pos`!
    mtp_prefill_next = torch.tensor([seq[1:]], dtype=torch.long, device=device)
    mtp_hid, mtp_logits, mtp_kv = model.forward_mtp_stateful(
        mtp_prefill_next, out.hidden, mtp_kv=None, pos0=0
    )
    next_draft_0 = int(mtp_logits[0, -1, :].argmax().item())
    next_mtp_hid = mtp_hid[:, -1:, :]

    while len(seq) < target_len:
        max_draft = min(draft_k, target_len - len(seq))
        # First draft token comes directly from verified trunk hidden state + full canonical `mtp_kv`!
        draft_tokens: List[int] = [next_draft_0]

        # For multi-token speculative lookahead (`draft_k > 1`), advance a tentative clone of `mtp_kv` at exact `pos0`
        # (never `kv_cache=None, pos0=0`!) and discard tentative KV entries upon trunk verification.
        if max_draft > 1:
            draft_kv = (mtp_kv[0].clone(), mtp_kv[1].clone())
            draft_pos = int(draft_kv[0].shape[1])
            cur_tok = next_draft_0
            cur_hid = next_mtp_hid
            for _ in range(1, max_draft):
                tok_t = torch.tensor([[cur_tok]], dtype=torch.long, device=device)
                cur_hid, d_logits, draft_kv = model.forward_mtp_stateful(
                    tok_t, cur_hid, mtp_kv=draft_kv, pos0=draft_pos
                )
                draft_pos += 1
                cand = int(d_logits[0, -1, :].argmax().item())
                draft_tokens.append(cand)
                cur_tok = cand

        drafted_total += len(draft_tokens)

        # 3. Verify `[pending_tok, d_0, ..., d_{k-1}]` in ONE incremental stateful trunk pass (no prompt re-prefill!)
        pos_before = trunk_state.pos
        verify_tokens = [seq[-1]] + draft_tokens
        v_inp = torch.tensor([verify_tokens], dtype=torch.long, device=device)
        v_out, snaps = model.forward_stateful(v_inp, trunk_state, save_step_snapshots=True)
        assert snaps is not None
        trunk_passes += 1

        emitted_next: List[int] = []
        all_accepted = True
        for j, cand in enumerate(draft_tokens):
            true_tok = int(v_out.logits[0, j, :].argmax().item())
            if cand == true_tok:
                seq.append(cand)
                emitted_next.append(cand)
                accepted_drafts += 1
                if len(seq) >= target_len:
                    all_accepted = False
                    break
            else:
                seq.append(true_tok)
                emitted_next.append(true_tok)
                all_accepted = False
                break

        if all_accepted and len(seq) < target_len:
            bonus = int(v_out.logits[0, len(draft_tokens), :].argmax().item())
            seq.append(bonus)
            emitted_next.append(bonus)

        # Roll back trunk state to the exact accepted prefix and commit strictly verified trunk hidden states into `mtp_kv`
        if len(seq) < target_len:
            keep_count = len(emitted_next)
            if keep_count < len(verify_tokens):
                model.rollback_state_from_snapshots(
                    trunk_state, snaps, pos_before=pos_before, keep_count=keep_count
                )
            commit_pos0 = int(mtp_kv[0].shape[1])
            commit_next = torch.tensor([emitted_next], dtype=torch.long, device=device)
            commit_hid = v_out.hidden[:, :keep_count, :]
            mtp_hid, mtp_logits, mtp_kv = model.forward_mtp_stateful(
                commit_next, commit_hid, mtp_kv=mtp_kv, pos0=commit_pos0
            )
            next_draft_0 = int(mtp_logits[0, -1, :].argmax().item())
            next_mtp_hid = mtp_hid[:, -1:, :]

    if was_training:
        model.train()
    gen_count = len(seq) - len(prompt_ids)
    stats = {
        "trunk_passes": float(trunk_passes),
        "drafted_total": float(drafted_total),
        "accepted_drafts": float(accepted_drafts),
        "accept_rate": float(accepted_drafts / max(1, drafted_total)),
        "tokens_per_trunk_pass": float(gen_count / max(1, trunk_passes)),
        "mtp_kv_len": float(mtp_kv[0].shape[1]),
    }
    return seq[:target_len], stats


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Evaluate a Bonsai PTQ1_0 GGUF checkpoint (PPL, operators, greedy/MTP).")
    parser.add_argument("--gguf", required=True, help="Path to PTQ1_0 GGUF checkpoint")
    parser.add_argument("--teacher-gguf", default=None, help="Optional teacher GGUF for KL/agreement comparison")
    parser.add_argument("--seq-len", type=int, default=32)
    parser.add_argument("--num-batches", type=int, default=4)
    parser.add_argument("--batch-size", type=int, default=2)
    parser.add_argument("--device", default="cpu")
    args = parser.parse_args(argv)

    ckpt = BonsaiGgufReader(args.gguf).load_checkpoint()
    model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True).to(args.device)
    teacher = None
    if args.teacher_gguf:
        t_ckpt = BonsaiGgufReader(args.teacher_gguf).load_checkpoint()
        teacher = BonsaiAlgebraicModel.from_checkpoint(t_ckpt, qat_enabled=False).to(args.device)

    g = torch.Generator().manual_seed(1234)
    batches = [
        torch.randint(0, model.cfg.vocab_size, (args.batch_size, args.seq_len), generator=g)
        for _ in range(args.num_batches)
    ]
    metrics = evaluate_model(model, batches, teacher=teacher)
    prompt = [1, 2, 3, 4]
    gen = greedy_generate(model, prompt, max_new_tokens=8)
    payload = {"metrics": asdict(metrics), "greedy_sample": gen}
    if model.mtp is not None:
        spec_gen, spec_stats = speculative_generate_mtp(model, prompt, max_new_tokens=8, draft_k=2)
        payload["mtp_speculative_sample"] = spec_gen
        payload["mtp_speculative_stats"] = spec_stats
        payload["mtp_exact_match"] = spec_gen == gen
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
