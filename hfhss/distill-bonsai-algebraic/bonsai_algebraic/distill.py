"""Turnkey 3-Stage Co-Design PyTorch QAT/STE Distillation Trainer for `Bonsai-2B-Algebraic3` (+ `blk.24` MTP).

Stages:
1. `tapernorm-bilinear`:
   - Calibrates `TaperNorm` least-squares `c_star` (Eq. 4) and radial target `s_tgt` (Eq. 5).
   - Smoothly decays `taper_g: 1.0 -> 0.0` (cosine gate) on 45/48 internal norms (keeping 3 periodic 0-homogeneous
     scale-anchor barriers after layers `7, 15, 23` on 24L 2B) and anneals `swish_beta: 1.0 -> 0.0`.
   - Folds `(1 - g) * c_star * gamma_tilde` and `0.5` (`Swish_0 -> BilinearGLU`) at export, verifying folded vs
     unfolded `max_abs_diff < 1e-5`.
2. `algebraic3`:
   - Converts all GDN mixers into division-free Chunked Power-Retention (`p = 2, W = 32`) via `Taylor-Calibrate`
     and all Full-GQA layers into division-free `BPMax` (`p = 4`) (`(s_ij + c)^4 / R_d`).
   - Runs QAT/STE distillation (`L_KL + L_hid + L_rad`) to recover full teacher capability.
3. `mtp-head`:
   - Attaches & trains the `blk.{num_layers}` (`blk.24` on 2B) 1-layer Multi-Token Prediction (`MTP`) draft head
     against teacher `t + 2` logits and hidden states while keeping the `Algebraic3` trunk frozen.
"""

from __future__ import annotations

import argparse
import copy
import json
import math
import os
import time
from contextlib import nullcontext
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable, Dict, Iterator, List, Optional, Sequence, Tuple, Union

import numpy as np
import torch
import torch.distributed as dist
import torch.nn as nn
import torch.nn.functional as F
from torch.nn.parallel import DistributedDataParallel as DDP

from .eval_suite import EvalMetrics, evaluate_model, greedy_generate, speculative_generate_mtp
from .gguf_io import (
    BonsaiCheckpointData,
    BonsaiGgufReader,
    export_ptq1_gguf,
    export_safetensors_bundle,
    generate_synthetic_gguf,
)
from .model import BonsaiAlgebraicModel


# ---------------------------------------------------------------------------
# Streaming Token Data Pipeline (HuggingFace / Local JSONL / Structured Corpus)
# ---------------------------------------------------------------------------


DEFAULT_TRAJECTORY_MIX: Tuple[Tuple[str, Optional[str], str, float], ...] = (
    # (hf_dataset, hf_subset, hf_split, weight) — 90% verified agentic/tool/reasoning trajectories + 10% fluency anchor
    ("nanoswe/nanoswe-trajs-261002", None, "train", 0.25),
    ("open-thoughts/OpenThoughts-Agent-SFT-100K", None, "train", 0.15),
    ("nvidia/Nemotron-Post-Training-Dataset-v1", None, "tool_calling", 0.25),
    ("open-thoughts/OpenThoughts3-1.2M", None, "train", 0.25),
    ("HuggingFaceFW/fineweb-edu", "sample-10BT", "train", 0.10),
)


def render_record_to_chatml(rec: Dict[str, object], tokenizer=None) -> Optional[str]:
    """Render multi-turn agent trajectories (`messages` / `conversations` / `parts` / `tool_calls`) or raw text.

    Automatically filters out failed rollouts (`verified == False`) when a dataset provides rollout verification.
    """
    if rec.get("verified") is False:
        return None

    raw_msgs = rec.get("messages")
    if isinstance(raw_msgs, str) and raw_msgs.strip().startswith("["):
        try:
            raw_msgs = json.loads(raw_msgs)
        except Exception:
            raw_msgs = None
    if raw_msgs is None:
        raw_msgs = rec.get("conversations")

    if isinstance(raw_msgs, list) and len(raw_msgs) > 0:
        role_map = {
            "human": "user",
            "user": "user",
            "gpt": "assistant",
            "assistant": "assistant",
            "model": "assistant",
            "system": "system",
            "tool": "tool",
            "observation": "tool",
            "environment": "tool",
        }
        norm_msgs: List[Dict[str, str]] = []
        sys_txt = rec.get("system")
        if isinstance(sys_txt, str) and sys_txt.strip():
            norm_msgs.append({"role": "system", "content": sys_txt.strip()})
        meta = rec.get("metadata")
        if isinstance(meta, str) and '"tools"' in meta:
            try:
                m_obj = json.loads(meta)
                if m_obj.get("tools") and not norm_msgs:
                    norm_msgs.append(
                        {"role": "system", "content": "Available tools:\n" + json.dumps(m_obj["tools"])}
                    )
            except Exception:
                pass

        for turn in raw_msgs:
            if not isinstance(turn, dict):
                continue
            raw_r = str(turn.get("role") or turn.get("from") or "user").lower()
            role = role_map.get(raw_r, raw_r)
            pieces: List[str] = []
            content = turn.get("content") if "content" in turn else turn.get("value")
            if isinstance(content, str) and content.strip():
                pieces.append(content)
            # `nanoswe` structured reasoning + tool-call `parts`
            parts = turn.get("parts")
            if isinstance(parts, list):
                for pt in parts:
                    if not isinstance(pt, dict):
                        continue
                    ptype = str(pt.get("type") or "")
                    if ptype == "text":
                        ptxt = str(pt.get("text") or pt.get("content") or "").strip()
                        if ptxt:
                            pieces.append(f"<think>\n{ptxt}\n</think>")
                    elif ptype in ("python", "tool_call", "function"):
                        tname = pt.get("name")
                        targs = pt.get("arguments")
                        payload = (
                            {"name": tname, "arguments": targs}
                            if tname is not None
                            else {k: v for k, v in pt.items() if k != "type"}
                        )
                        pieces.append(f"<tool_call>\n{json.dumps(payload, ensure_ascii=False)}\n</tool_call>")
            # OpenAI / Nemotron `tool_calls`
            tcalls = turn.get("tool_calls")
            if isinstance(tcalls, list) and tcalls:
                for tc in tcalls:
                    if isinstance(tc, dict):
                        fn = tc.get("function") if isinstance(tc.get("function"), dict) else tc
                        pieces.append(f"<tool_call>\n{json.dumps(fn, ensure_ascii=False)}\n</tool_call>")
            joined = "\n".join(p for p in pieces if p).strip()
            if joined:
                norm_msgs.append({"role": role, "content": joined})

        if not norm_msgs:
            return None

        if tokenizer is not None and hasattr(tokenizer, "apply_chat_template"):
            try:
                rendered = tokenizer.apply_chat_template(norm_msgs, tokenize=False, add_generation_prompt=False)
                if isinstance(rendered, str) and rendered.strip():
                    return rendered
            except Exception:
                pass
        return "".join(f"<|im_start|>{m['role']}\n{m['content']}<|im_end|>\n" for m in norm_msgs)

    txt = str(rec.get("text") or rec.get("content") or "").strip()
    return txt if txt else None


@dataclass
class TokenBatch:
    """Packed token micro-batch carrying per-token document IDs (for state/mask resets) and ChatML assistant loss masks."""

    input_ids: torch.Tensor  # [B, T] int64
    loss_mask: torch.Tensor  # [B, T] float32 (1.0 on supervised targets, 0.0 on masked system/user/tool turns)
    doc_ids: torch.Tensor  # [B, T] int64 (increments at every document/trajectory boundary)

    def to(self, device: torch.device) -> "TokenBatch":
        return TokenBatch(
            input_ids=self.input_ids.to(device),
            loss_mask=self.loss_mask.to(device),
            doc_ids=self.doc_ids.to(device),
        )


def load_qwen_tokenizer(
    tokenizer_name: Optional[str],
    vocab_size: int,
    tokenizer_loader: Optional[Callable[[str], object]] = None,
    max_vocab_padding: int = 512,
):
    """Resolve and strictly validate a HuggingFace tokenizer against `vocab_size`.

    NEVER silently falls back from a 248,320-vocab Bonsai/Qwen3.5 model to 151,936-vocab `Qwen/Qwen3-1.7B`!
    For real checkpoints (`vocab_size > 4096`), asserts the loaded tokenizer's vocabulary size matches
    `vocab_size` within standard embedding alignment padding (`vocab_size - max_vocab_padding <= len(tok) <= vocab_size`).
    """
    name = tokenizer_name
    if not name and vocab_size >= 240_000:
        # Auto-default for Ternary-Bonsai-2-2B / Ternary-Bonsai-2.5-27B (Qwen3.5 248,320-token BPE vocabulary)
        name = "Qwen/Qwen3.5-4B"
    if not name:
        if vocab_size > 4096:
            raise ValueError(
                f"Raw text corpus provided for vocab_size={vocab_size} without --tokenizer. "
                "Pass --tokenizer (e.g. Qwen/Qwen3.5-4B for 248,320-vocab Ternary-Bonsai) or pre-tokenized "
                "{'input_ids': [...]} JSONL so QAT never trains on synthetic fallback token IDs."
            )
        return None

    if tokenizer_loader is None:
        from transformers import AutoTokenizer  # type: ignore

        tok = AutoTokenizer.from_pretrained(name)
    else:
        tok = tokenizer_loader(name)

    tok_len = len(tok)
    if tok_len > vocab_size:
        raise ValueError(
            f"Tokenizer {name!r} has len(tokenizer)={tok_len} > model vocab_size={vocab_size}; "
            "refusing silent modulo wrapping."
        )
    if vocab_size > 4096 and tok_len < vocab_size - max_vocab_padding:
        raise ValueError(
            f"Tokenizer {name!r} has len(tokenizer)={tok_len}, incompatible with model vocab_size={vocab_size} "
            f"(expected >= {vocab_size - max_vocab_padding} and <= {vocab_size}; e.g. Qwen/Qwen3.5-4B for "
            "248,320-vocab Ternary-Bonsai, never 151,936-vocab Qwen3-1.7B)."
        )
    return tok


def _chatml_assistant_char_spans(text: str) -> List[Tuple[int, int]]:
    """Return `[start, end)` character spans corresponding to `<|im_start|>assistant\\n...` response bodies."""
    marker = "<|im_start|>"
    spans: List[Tuple[int, int]] = []
    pos = 0
    n = len(text)
    while pos < n:
        start = text.find(marker, pos)
        if start == -1:
            break
        nxt = text.find(marker, start + len(marker))
        seg_end = nxt if nxt != -1 else n
        after_marker = start + len(marker)
        if text.startswith("assistant\n", after_marker):
            body_start = after_marker + len("assistant\n")
            if body_start < seg_end:
                spans.append((body_start, seg_end))
        elif text.startswith("assistant\r\n", after_marker):
            body_start = after_marker + len("assistant\r\n")
            if body_start < seg_end:
                spans.append((body_start, seg_end))
        pos = seg_end
    return spans


def encode_text_with_loss_mask(
    text: str,
    tokenizer,
    fallback_encoder: Callable[[str], List[int]],
) -> Tuple[List[int], List[float]]:
    """Tokenize `text` and return `(token_ids, loss_mask)`.

    - On ChatML trajectories (containing `<|im_start|>`), masks CE/KL loss strictly to `<|im_start|>assistant` turns
      (`1.0` on assistant content + `<|im_end|>`, `0.0` on `system`/`user`/`tool` turns and role headers).
    - On non-ChatML prose documents (e.g. FineWeb-Edu), supervises all tokens (`1.0`).
    """
    is_chatml = "<|im_start|>" in text
    if not is_chatml:
        ids = tokenizer.encode(text, add_special_tokens=False) if tokenizer is not None else fallback_encoder(text)
        return [int(t) for t in ids], [1.0] * len(ids)

    asst_spans = _chatml_assistant_char_spans(text)

    # Fast exact char-offset path when supported by fast HuggingFace tokenizers (avoids any BPE boundary split)
    if tokenizer is not None and callable(tokenizer):
        try:
            enc = tokenizer(text, add_special_tokens=False, return_offsets_mapping=True)
            ids_raw = enc["input_ids"]
            offsets = enc.get("offset_mapping")
            if offsets is not None and len(offsets) == len(ids_raw):
                masks: List[float] = []
                for s_ch, e_ch in offsets:
                    in_asst = False
                    if e_ch > s_ch:
                        for bs, be in asst_spans:
                            if e_ch > bs and s_ch < be:
                                in_asst = True
                                break
                    masks.append(1.0 if in_asst else 0.0)
                return [int(t) for t in ids_raw], masks
        except Exception:
            pass

    # Segment-exact path for simple/custom tokenizers or byte-pair fallback
    def _enc(seg: str) -> List[int]:
        if not seg:
            return []
        raw = tokenizer.encode(seg, add_special_tokens=False) if tokenizer is not None else fallback_encoder(seg)
        return [int(t) for t in raw]

    all_ids: List[int] = []
    all_masks: List[float] = []
    cur = 0
    for bs, be in asst_spans:
        if bs > cur:
            pre_ids = _enc(text[cur:bs])
            all_ids.extend(pre_ids)
            all_masks.extend([0.0] * len(pre_ids))
        body_ids = _enc(text[bs:be])
        all_ids.extend(body_ids)
        all_masks.extend([1.0] * len(body_ids))
        cur = be
    if cur < len(text):
        tail_ids = _enc(text[cur:])
        all_ids.extend(tail_ids)
        all_masks.extend([0.0] * len(tail_ids))
    return all_ids, all_masks


class TokenBatchStream:
    """Deterministic or streaming token batch iterator supporting weighted HF trajectory mixes, JSONL, or synthetic sequences."""

    def __init__(
        self,
        vocab_size: int,
        batch_size: int,
        seq_len: int,
        jsonl_path: Optional[Union[str, Path]] = None,
        hf_dataset: Optional[str] = None,
        hf_subset: Optional[str] = None,
        hf_split: str = "train",
        mix_preset: Optional[str] = None,
        tokenizer_name: Optional[str] = None,
        eos_token_id: Optional[int] = None,
        tokenizer_loader: Optional[Callable[[str], object]] = None,
        seed: int = 42,
        rank: int = 0,
        world_size: int = 1,
        fixed_pool_batches: Optional[int] = None,
    ) -> None:
        self.vocab_size = vocab_size
        self.batch_size = batch_size
        self.seq_len = seq_len
        self.jsonl_path = Path(jsonl_path) if jsonl_path is not None else None
        self.hf_dataset = hf_dataset
        self.hf_subset = hf_subset
        self.hf_split = hf_split
        self.mix_preset = mix_preset
        self.tokenizer_name = tokenizer_name
        self.eos_token_id = eos_token_id
        self._tokenizer_loader = tokenizer_loader
        self.seed = seed
        self.rank = rank
        self.world_size = world_size
        self.fixed_pool_batches = fixed_pool_batches
        self._fixed_pool: Optional[List[TokenBatch]] = None
        if fixed_pool_batches is not None and fixed_pool_batches > 0:
            self._fixed_pool = self._build_structured_pool(fixed_pool_batches)

    def _resolve_tokenizer(self):
        return load_qwen_tokenizer(
            self.tokenizer_name,
            self.vocab_size,
            tokenizer_loader=self._tokenizer_loader,
        )

    def _resolve_doc_eos_id(self, tokenizer) -> Optional[int]:
        """Resolve inter-document separator token ID (prefers `<|endoftext|>` over intra-chat `<|im_end|>`)."""
        if self.eos_token_id is not None:
            return self._validate_token_id(int(self.eos_token_id))
        if tokenizer is not None:
            if hasattr(tokenizer, "convert_tokens_to_ids"):
                try:
                    eot = tokenizer.convert_tokens_to_ids("<|endoftext|>")
                    if isinstance(eot, int) and 0 <= eot < self.vocab_size:
                        return eot
                except Exception:
                    pass
            eos = getattr(tokenizer, "eos_token_id", None)
            if eos is not None:
                return self._validate_token_id(int(eos))
        # Synthetic small-vocab fallback when no HF tokenizer is attached
        if self.vocab_size <= 4096:
            return 0
        return None

    def _validate_token_id(self, tid: int) -> int:
        t = int(tid)
        if t < 0 or t >= self.vocab_size:
            raise ValueError(
                f"Token ID {t} out of valid range [0, {self.vocab_size}); refusing silent modulo wrap!"
            )
        return t

    def _validate_doc_ids(self, ids: Sequence[int]) -> List[int]:
        return [self._validate_token_id(t) for t in ids]

    def _encode_text_fallback(self, text: str) -> List[int]:
        if self.vocab_size > 4096:
            raise ValueError(
                f"Refusing byte-pair fallback tokenizer on real model vocab_size={self.vocab_size}; pass --tokenizer."
            )
        raw = text.encode("utf-8", errors="ignore")
        if self.vocab_size <= 256:
            # Reserve 0 as EOS separator when possible
            mod = max(1, self.vocab_size - 1)
            return [1 + (b % mod) for b in raw]
        out: List[int] = []
        mod = max(1, self.vocab_size - 1)
        for i in range(0, len(raw), 2):
            if i + 1 < len(raw):
                tok = 1 + ((raw[i] * 257 + raw[i + 1] + 3) % mod)
            else:
                tok = 1 + (raw[i] % mod)
            out.append(tok)
        return out

    def _build_structured_pool(self, num_batches: int) -> List[TokenBatch]:
        """Generate structured repeating/Markov sequences so student QAT learns real temporal + associative patterns."""
        rng = np.random.default_rng(self.seed + 97 * self.rank)
        pool: List[TokenBatch] = []
        v = self.vocab_size
        for _ in range(num_batches):
            rows = np.zeros((self.batch_size, self.seq_len), dtype=np.int64)
            for b in range(self.batch_size):
                motif_len = min(max(4, self.seq_len // 4), 8)
                motif = rng.integers(1, v, size=(motif_len,), dtype=np.int64)
                for t in range(self.seq_len):
                    if t < motif_len:
                        rows[b, t] = motif[t]
                    elif t % 5 == 0:
                        rows[b, t] = (rows[b, t - 1] * 3 + 7) % v
                    else:
                        rows[b, t] = (motif[t % motif_len] + (t // motif_len)) % v
            ids_t = torch.from_numpy(rows)
            mask_t = torch.ones((self.batch_size, self.seq_len), dtype=torch.float32)
            doc_t = torch.zeros((self.batch_size, self.seq_len), dtype=torch.long)
            pool.append(TokenBatch(input_ids=ids_t, loss_mask=mask_t, doc_ids=doc_t))
        return pool

    def _append_doc_eos(
        self,
        ids: List[int],
        masks: List[float],
        eos_id: Optional[int],
        is_chatml: bool,
    ) -> Tuple[List[int], List[float]]:
        if eos_id is not None and (not ids or ids[-1] != eos_id):
            ids.append(int(eos_id))
            # On ChatML, `<|im_end|>` already closes the assistant turn; `<|endoftext|>` is strictly a doc separator
            masks.append(0.0 if is_chatml else 1.0)
        return ids, masks

    def _iter_jsonl_docs(self) -> Iterator[Tuple[List[int], List[float]]]:
        assert self.jsonl_path is not None
        tokenizer = None
        resolved_for_text = False
        eos_id = self._resolve_doc_eos_id(None)
        while True:
            with self.jsonl_path.open("r", encoding="utf-8") as f:
                for line_idx, line in enumerate(f):
                    if line_idx % self.world_size != self.rank:
                        continue
                    line = line.strip()
                    if not line:
                        continue
                    rec = json.loads(line)
                    if "input_ids" in rec:
                        ids = self._validate_doc_ids(rec["input_ids"])
                        if not ids:
                            continue
                        if "loss_mask" in rec:
                            masks = [float(m) for m in rec["loss_mask"]]
                            if len(masks) != len(ids):
                                raise ValueError(f"loss_mask len {len(masks)} != input_ids len {len(ids)}")
                        else:
                            masks = [1.0] * len(ids)
                        ids, masks = self._append_doc_eos(ids, masks, eos_id, is_chatml=False)
                        yield ids, masks
                    else:
                        if not resolved_for_text:
                            tokenizer = self._resolve_tokenizer()
                            eos_id = self._resolve_doc_eos_id(tokenizer)
                            resolved_for_text = True
                        rendered = render_record_to_chatml(rec, tokenizer=tokenizer)
                        if not rendered:
                            continue
                        ids, masks = encode_text_with_loss_mask(rendered, tokenizer, self._encode_text_fallback)
                        if not ids:
                            continue
                        ids = self._validate_doc_ids(ids)
                        ids, masks = self._append_doc_eos(ids, masks, eos_id, is_chatml=("<|im_start|>" in rendered))
                        yield ids, masks

    def _iter_single_hf_docs(
        self,
        ds_name: str,
        subset: Optional[str],
        split: str,
        tokenizer,
    ) -> Iterator[Tuple[List[int], List[float]]]:
        from datasets import load_dataset  # type: ignore

        eos_id = self._resolve_doc_eos_id(tokenizer)
        while True:
            ds = load_dataset(ds_name, subset, split=split, streaming=True)
            for idx, rec in enumerate(ds):
                if idx % self.world_size != self.rank:
                    continue
                rendered = render_record_to_chatml(rec, tokenizer=tokenizer)
                if not rendered:
                    continue
                ids, masks = encode_text_with_loss_mask(rendered, tokenizer, self._encode_text_fallback)
                if not ids:
                    continue
                ids = self._validate_doc_ids(ids)
                ids, masks = self._append_doc_eos(ids, masks, eos_id, is_chatml=("<|im_start|>" in rendered))
                yield ids, masks

    def _iter_hf_docs(self) -> Iterator[Tuple[List[int], List[float]]]:
        tokenizer = self._resolve_tokenizer()
        if self.mix_preset == "trajectory-agentic":
            streams = [
                (self._iter_single_hf_docs(ds_name, sub, spl, tokenizer), weight)
                for ds_name, sub, spl, weight in DEFAULT_TRAJECTORY_MIX
            ]
            rng = np.random.default_rng(self.seed + 131 * self.rank)
            probs = np.array([w for _, w in streams], dtype=np.float64)
            probs /= probs.sum()
            while True:
                pick = int(rng.choice(len(streams), p=probs))
                yield next(streams[pick][0])
        else:
            assert self.hf_dataset is not None
            yield from self._iter_single_hf_docs(self.hf_dataset, self.hf_subset, self.hf_split, tokenizer)

    def iter_batches(self) -> Iterator[TokenBatch]:
        """Yield `TokenBatch(input_ids, loss_mask, doc_ids)` preserving exact document boundaries & assistant masks."""
        if self._fixed_pool is not None:
            idx = 0
            while True:
                yield self._fixed_pool[idx % len(self._fixed_pool)]
                idx += 1

        if self.jsonl_path is not None and self.jsonl_path.exists():
            doc_iter = self._iter_jsonl_docs()
        elif self.mix_preset or self.hf_dataset:
            doc_iter = self._iter_hf_docs()
        else:
            pool = self._build_structured_pool(16)
            idx = 0
            while True:
                yield pool[idx % len(pool)]
                idx += 1

        need = self.batch_size * self.seq_len
        buf_ids: List[int] = []
        buf_masks: List[float] = []
        buf_docs: List[int] = []
        doc_counter = 0
        for doc_tokens, doc_masks in doc_iter:
            doc_counter += 1
            for tid, m in zip(doc_tokens, doc_masks):
                buf_ids.append(tid)
                buf_masks.append(m)
                buf_docs.append(doc_counter)
                if len(buf_ids) == need:
                    yield TokenBatch(
                        input_ids=torch.tensor(buf_ids, dtype=torch.long).reshape(self.batch_size, self.seq_len),
                        loss_mask=torch.tensor(buf_masks, dtype=torch.float32).reshape(self.batch_size, self.seq_len),
                        doc_ids=torch.tensor(buf_docs, dtype=torch.long).reshape(self.batch_size, self.seq_len),
                    )
                    buf_ids = []
                    buf_masks = []
                    buf_docs = []

    def iterator(self) -> Iterator[torch.Tensor]:
        for tb in self.iter_batches():
            yield tb.input_ids

    def sample_token_batches(self, count: int) -> List[TokenBatch]:
        it = self.iter_batches()
        return [next(it) for _ in range(count)]

    def sample_batches(self, count: int) -> List[torch.Tensor]:
        return [tb.input_ids for tb in self.sample_token_batches(count)]


# ---------------------------------------------------------------------------
# Distillation Loss & Schedules
# ---------------------------------------------------------------------------


def compute_distill_loss(
    student_out_logits: torch.Tensor,
    teacher_out_logits: torch.Tensor,
    student_anchors: Dict[int, torch.Tensor],
    teacher_anchors: Dict[int, torch.Tensor],
    radial_loss: torch.Tensor,
    target_ids: torch.Tensor,
    temperature: float = 2.0,
    alpha_kl: float = 1.0,
    alpha_ce: float = 0.1,
    lambda_hid: float = 0.5,
    lambda_rad: float = 0.05,
    loss_mask: Optional[torch.Tensor] = None,
    doc_ids: Optional[torch.Tensor] = None,
) -> Tuple[torch.Tensor, Dict[str, float]]:
    """Composite QAT co-design objective: `alpha_kl * L_KL + alpha_ce * L_CE + lambda_hid * L_hid + lambda_rad * L_rad`."""
    s_logits = student_out_logits[:, :-1, :].float()
    t_logits = teacher_out_logits[:, :-1, :].float()
    labels = target_ids[:, 1:]

    eff_mask = torch.ones_like(labels, dtype=torch.float32)
    if loss_mask is not None:
        eff_mask = eff_mask * loss_mask[:, 1:].to(dtype=torch.float32, device=s_logits.device)
    if doc_ids is not None:
        same_next = (doc_ids[:, :-1] == doc_ids[:, 1:]).to(dtype=torch.float32, device=s_logits.device)
        eff_mask = eff_mask * same_next
    denom = eff_mask.sum().clamp(min=1.0)

    s_log_p = F.log_softmax(s_logits / temperature, dim=-1)
    t_p = F.softmax(t_logits / temperature, dim=-1)
    # Masked token-averaged KL divergence (keeps s_logits attached even if eff_mask==0 for DDP safety)
    kl_tok = F.kl_div(s_log_p, t_p, reduction="none").sum(dim=-1)
    kl_per_tok = (kl_tok * eff_mask).sum() / denom * (temperature ** 2)

    ce_tok = F.cross_entropy(
        s_logits.reshape(-1, s_logits.shape[-1]), labels.reshape(-1), reduction="none"
    ).reshape_as(eff_mask)
    ce_loss = (ce_tok * eff_mask).sum() / denom

    hid_terms: List[torch.Tensor] = []
    for l_idx, s_h in student_anchors.items():
        if l_idx in teacher_anchors:
            sf = s_h.float()
            tf = teacher_anchors[l_idx].float()
            cos_loss = (1.0 - F.cosine_similarity(sf, tf, dim=-1, eps=1e-6)).mean()
            denom = tf.pow(2).mean().clamp(min=1e-4)
            nmse = (sf - tf).pow(2).mean() / denom
            hid_terms.append(0.5 * cos_loss + 0.5 * nmse)
    hid_loss = torch.stack(hid_terms).mean() if hid_terms else torch.zeros_like(kl_per_tok)

    total = (
        alpha_kl * kl_per_tok
        + alpha_ce * ce_loss
        + lambda_hid * hid_loss
        + lambda_rad * radial_loss.float()
    )
    parts = {
        "total": float(total.detach().item()),
        "kl": float(kl_per_tok.detach().item()),
        "ce": float(ce_loss.detach().item()),
        "hid": float(hid_loss.detach().item()),
        "rad": float(radial_loss.detach().item()),
    }
    return total, parts


def cosine_decay_value(step: int, warmup_steps: int, decay_end_step: int) -> float:
    """Cosine decay from `1.0` (for `step < warmup_steps`) down to `0.0` (for `step >= decay_end_step`)."""
    if step < warmup_steps:
        return 1.0
    if step >= decay_end_step or decay_end_step <= warmup_steps:
        return 0.0
    prog = float(step - warmup_steps) / float(decay_end_step - warmup_steps)
    return 0.5 * (1.0 + math.cos(math.pi * prog))


def cosine_lr(step: int, total_steps: int, base_lr: float, min_lr_ratio: float = 0.1, warmup_steps: int = 2) -> float:
    if total_steps <= 1:
        return base_lr
    if step < warmup_steps and warmup_steps > 0:
        return base_lr * float(step + 1) / float(warmup_steps)
    denom = max(1, total_steps - warmup_steps)
    prog = min(1.0, max(0.0, float(step - warmup_steps) / float(denom)))
    cosine = 0.5 * (1.0 + math.cos(math.pi * prog))
    return base_lr * (min_lr_ratio + (1.0 - min_lr_ratio) * cosine)


# ---------------------------------------------------------------------------
# Stage Runners & End-to-End Orchestrator
# ---------------------------------------------------------------------------


@dataclass
class DistillConfig:
    stage: str = "all"  # "tapernorm-bilinear" | "algebraic3" | "mtp-head" | "all"
    steps_stage1: int = 15
    steps_stage2: int = 15
    steps_stage3: int = 15
    lr_stage1: float = 3e-4
    lr_stage2: float = 3e-4
    lr_stage3: float = 5e-4
    weight_decay: float = 0.0
    grad_clip: float = 1.0
    temperature: float = 2.0
    alpha_kl: float = 1.0
    alpha_ce: float = 0.1
    lambda_hid: float = 0.5
    lambda_rad: float = 0.05
    calib_batches: int = 4
    eval_batches: int = 4
    eval_every: int = 5
    chunk_size: int = 32
    bpmax_shift_c: float = 4.0
    anchor_cadence: Optional[int] = None
    bf16: bool = False
    gradient_checkpointing: bool = False
    grad_accum_steps: int = 1
    device: str = "cpu"
    algebraic_mtp: bool = True


@dataclass
class StageReport:
    stage: str
    steps: int
    loss_history: List[float] = field(default_factory=list)
    initial_loss: float = 0.0
    final_loss: float = 0.0
    fold_max_abs_diff: Optional[float] = None
    calibration_stats: Dict[str, float] = field(default_factory=dict)
    eval_metrics: Optional[Dict[str, object]] = None


def _unwrap(m: nn.Module) -> BonsaiAlgebraicModel:
    return m.module if isinstance(m, DDP) else m  # type: ignore[return-value]


def _autocast_ctx(device_str: str, use_bf16: bool):
    if not use_bf16:
        return torch.autocast(device_type="cpu", enabled=False)
    dev_type = "cuda" if device_str.startswith("cuda") else ("mps" if device_str.startswith("mps") else "cpu")
    return torch.autocast(device_type=dev_type, dtype=torch.bfloat16, enabled=True)


def _wrap_ddp(mod: nn.Module, use_ddp: bool, device: torch.device, local_rank: int) -> nn.Module:
    if not use_ddp:
        return mod
    ddp_kwargs = {"device_ids": [local_rank]} if device.type == "cuda" else {}
    return DDP(mod, find_unused_parameters=False, **ddp_kwargs)


def run_stage1_tapernorm_bilinear(
    teacher: BonsaiAlgebraicModel,
    student: BonsaiAlgebraicModel,
    stream: TokenBatchStream,
    dcfg: DistillConfig,
    use_ddp: bool = False,
    local_rank: int = 0,
) -> StageReport:
    """Execute Stage 1 (`--stage tapernorm-bilinear`), fold weights at `g=0, beta=0`, and verify `< 1e-5` fold parity."""
    device = torch.device(dcfg.device)
    teacher.eval()
    for p in teacher.parameters():
        p.requires_grad_(False)

    tapered_count, barrier_count = student.configure_stage1_tapernorm_bilinear(
        anchor_cadence=dcfg.anchor_cadence,
    )
    calib = [b.to(device) for b in stream.sample_token_batches(dcfg.calib_batches)]
    cal_stats = student.calibrate_stage1(calib)
    cal_stats["kept_barriers"] = float(barrier_count)

    student.gradient_checkpointing = dcfg.gradient_checkpointing
    student.train()
    trainable = student.prepare_ddp_trainable_params("tapernorm-bilinear")

    wrapped = _wrap_ddp(student, use_ddp, device, local_rank)
    opt = torch.optim.AdamW(trainable, lr=dcfg.lr_stage1, weight_decay=dcfg.weight_decay)

    total_steps = max(2, dcfg.steps_stage1)
    # Decay `g: 1 -> 0` and `beta: 1 -> 0` over the first ~65% of Stage 1 so the final ~35% fine-tunes at exact `g=0, beta=0`!
    warmup_gate = max(1, total_steps // 6)
    decay_end = max(warmup_gate + 1, (2 * total_steps) // 3)

    batch_iter = stream.iter_batches()
    losses: List[float] = []
    at_zero_losses: List[float] = []

    for step in range(total_steps):
        g_val = cosine_decay_value(step, warmup_gate, decay_end)
        beta_val = cosine_decay_value(step, 0, decay_end)
        student.set_stage1_schedule(taper_g=g_val, swish_beta=beta_val)

        lr = cosine_lr(step, total_steps, dcfg.lr_stage1, warmup_steps=min(2, total_steps // 4))
        for pg in opt.param_groups:
            pg["lr"] = lr

        accum = max(1, dcfg.grad_accum_steps)
        opt.zero_grad(set_to_none=True)
        step_total = 0.0
        for micro_step in range(accum):
            batch = next(batch_iter).to(device)
            sync_ctx = wrapped.no_sync() if (use_ddp and micro_step < accum - 1) else nullcontext()
            with sync_ctx:
                with torch.no_grad():
                    t_out = teacher(batch.input_ids, compute_radial_loss=False, doc_ids=batch.doc_ids)
                with _autocast_ctx(dcfg.device, dcfg.bf16):
                    s_out = (
                        wrapped(batch.input_ids, compute_radial_loss=True, doc_ids=batch.doc_ids)
                        if use_ddp
                        else student(batch.input_ids, compute_radial_loss=True, doc_ids=batch.doc_ids)
                    )
                    loss, parts = compute_distill_loss(
                        s_out.logits,
                        t_out.logits,
                        s_out.anchor_hiddens,
                        t_out.anchor_hiddens,
                        s_out.radial_loss,
                        batch.input_ids,
                        temperature=dcfg.temperature,
                        alpha_kl=dcfg.alpha_kl,
                        alpha_ce=dcfg.alpha_ce,
                        lambda_hid=dcfg.lambda_hid,
                        lambda_rad=dcfg.lambda_rad,
                        loss_mask=batch.loss_mask,
                        doc_ids=batch.doc_ids,
                    )
                (loss / float(accum)).backward()
            step_total += parts["total"] / float(accum)
        if dcfg.grad_clip > 0.0:
            torch.nn.utils.clip_grad_norm_(trainable, dcfg.grad_clip)
        opt.step()

        losses.append(step_total)
        if g_val == 0.0 and beta_val == 0.0:
            at_zero_losses.append(step_total)

    # Lock exact g=0.0, beta=0.0 and verify folded vs unfolded bit/float parity (< 1e-5)!
    student.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)
    student.eval()
    probe_batch = calib[0]
    with torch.no_grad():
        unfolded_out = student(probe_batch.input_ids, compute_radial_loss=False, doc_ids=probe_batch.doc_ids)
        unfolded_logits = unfolded_out.logits.float().detach().clone()
        unfolded_hidden = unfolded_out.hidden.float().detach().clone()

    student.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)

    with torch.no_grad():
        folded_out = student(probe_batch.input_ids, compute_radial_loss=False, doc_ids=probe_batch.doc_ids)
        logit_diff = float((folded_out.logits.float() - unfolded_logits).abs().max().item())
        hidden_diff = float((folded_out.hidden.float() - unfolded_hidden).abs().max().item())
        fold_max_diff = max(logit_diff, hidden_diff)

    if fold_max_diff >= 1e-5:
        raise RuntimeError(
            f"Stage 1 TaperNorm + Swish_0 weight-folding parity check exceeded 1e-5: max_diff={fold_max_diff:.3e}"
        )

    eval_b = [b.to(device) for b in stream.sample_token_batches(dcfg.eval_batches)]
    ev = evaluate_model(student, eval_b, teacher=teacher, temperature=dcfg.temperature)

    init_l = at_zero_losses[0] if len(at_zero_losses) >= 2 else losses[0]
    fin_l = at_zero_losses[-1] if len(at_zero_losses) >= 2 else losses[-1]
    return StageReport(
        stage="tapernorm-bilinear",
        steps=total_steps,
        loss_history=losses,
        initial_loss=init_l,
        final_loss=fin_l,
        fold_max_abs_diff=fold_max_diff,
        calibration_stats=cal_stats,
        eval_metrics=asdict(ev),
    )


def run_stage2_algebraic3(
    teacher: BonsaiAlgebraicModel,
    student: BonsaiAlgebraicModel,
    stream: TokenBatchStream,
    dcfg: DistillConfig,
    use_ddp: bool = False,
    local_rank: int = 0,
) -> StageReport:
    """Execute Stage 2 (`--stage algebraic3`): Taylor-Calibrate Chunked Power-Retention (`p=2, W=32`) + `BPMax` (`p=4`)."""
    device = torch.device(dcfg.device)
    teacher.eval()
    for p in teacher.parameters():
        p.requires_grad_(False)

    # Ensure Stage-1 norm/FFN folding is active before Stage-2 conversion
    if student.cfg.algebraic.ffn_mode != student.layers[0].ffn.ffn_mode or student.cfg.algebraic.stage == "stock":
        student.configure_stage1_tapernorm_bilinear(anchor_cadence=dcfg.anchor_cadence)
        calib0 = [b.to(device) for b in stream.sample_token_batches(dcfg.calib_batches)]
        student.calibrate_stage1(calib0)
        student.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)
        student.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)

    calib = [b.to(device) for b in stream.sample_token_batches(dcfg.calib_batches)]
    cal_stats = student.calibrate_and_convert_stage2_algebraic3(
        calib,
        chunk_size=dcfg.chunk_size,
        bpmax_shift_c=dcfg.bpmax_shift_c,
    )
    if use_ddp:
        student.all_reduce_bpmax_rd_max()

    student.gradient_checkpointing = dcfg.gradient_checkpointing
    student.train()
    # Explicitly freeze replaced GDN params (`ssm_conv1d`, `ssm_alpha`, `ssm_beta`) and dead `gamma_tilde` before DDP!
    trainable = student.prepare_ddp_trainable_params("algebraic3")

    # Allow running-max R_d tracking only during the first quarter warmup steps, then freeze R_d as a fixed public constant!
    total_steps = max(2, dcfg.steps_stage2)
    rd_freeze_step = max(1, total_steps // 4)
    for layer in student.layers:
        if layer.attn_mixer is not None:
            layer.attn_mixer.update_bpmax_rd_running = True

    wrapped = _wrap_ddp(student, use_ddp, device, local_rank)
    opt = torch.optim.AdamW(trainable, lr=dcfg.lr_stage2, weight_decay=dcfg.weight_decay)
    batch_iter = stream.iter_batches()
    losses: List[float] = []

    # Measure initial post-conversion loss on calibration batch before step 0 updates
    with torch.no_grad():
        t_probe = teacher(calib[0].input_ids, compute_radial_loss=False, doc_ids=calib[0].doc_ids)
        s_probe = student(calib[0].input_ids, compute_radial_loss=True, doc_ids=calib[0].doc_ids)
        _, init_parts = compute_distill_loss(
            s_probe.logits,
            t_probe.logits,
            s_probe.anchor_hiddens,
            t_probe.anchor_hiddens,
            s_probe.radial_loss,
            calib[0].input_ids,
            temperature=dcfg.temperature,
            alpha_kl=dcfg.alpha_kl,
            alpha_ce=dcfg.alpha_ce,
            lambda_hid=dcfg.lambda_hid,
            lambda_rad=dcfg.lambda_rad,
            loss_mask=calib[0].loss_mask,
            doc_ids=calib[0].doc_ids,
        )
        probe_loss_0 = init_parts["total"]

    for step in range(total_steps):
        if step == rd_freeze_step:
            student.sync_bpmax_rd_to_config()

        lr = cosine_lr(step, total_steps, dcfg.lr_stage2, warmup_steps=min(2, total_steps // 4))
        for pg in opt.param_groups:
            pg["lr"] = lr

        accum = max(1, dcfg.grad_accum_steps)
        opt.zero_grad(set_to_none=True)
        step_total = 0.0
        for micro_step in range(accum):
            batch = next(batch_iter).to(device)
            sync_ctx = wrapped.no_sync() if (use_ddp and micro_step < accum - 1) else nullcontext()
            with sync_ctx:
                with torch.no_grad():
                    t_out = teacher(batch.input_ids, compute_radial_loss=False, doc_ids=batch.doc_ids)
                with _autocast_ctx(dcfg.device, dcfg.bf16):
                    s_out = (
                        wrapped(batch.input_ids, compute_radial_loss=True, doc_ids=batch.doc_ids)
                        if use_ddp
                        else student(batch.input_ids, compute_radial_loss=True, doc_ids=batch.doc_ids)
                    )
                    loss, parts = compute_distill_loss(
                        s_out.logits,
                        t_out.logits,
                        s_out.anchor_hiddens,
                        t_out.anchor_hiddens,
                        s_out.radial_loss,
                        batch.input_ids,
                        temperature=dcfg.temperature,
                        alpha_kl=dcfg.alpha_kl,
                        alpha_ce=dcfg.alpha_ce,
                        lambda_hid=dcfg.lambda_hid,
                        lambda_rad=dcfg.lambda_rad,
                        loss_mask=batch.loss_mask,
                        doc_ids=batch.doc_ids,
                    )
                (loss / float(accum)).backward()
            step_total += parts["total"] / float(accum)
        if dcfg.grad_clip > 0.0:
            torch.nn.utils.clip_grad_norm_(trainable, dcfg.grad_clip)
        opt.step()
        if use_ddp and step < rd_freeze_step:
            student.all_reduce_bpmax_rd_max()
        losses.append(step_total)

    student.sync_bpmax_rd_to_config()
    student.eval()
    with torch.no_grad():
        s_probe_end = student(calib[0].input_ids, compute_radial_loss=True, doc_ids=calib[0].doc_ids)
        _, end_parts = compute_distill_loss(
            s_probe_end.logits,
            t_probe.logits,
            s_probe_end.anchor_hiddens,
            t_probe.anchor_hiddens,
            s_probe_end.radial_loss,
            calib[0].input_ids,
            temperature=dcfg.temperature,
            alpha_kl=dcfg.alpha_kl,
            alpha_ce=dcfg.alpha_ce,
            lambda_hid=dcfg.lambda_hid,
            lambda_rad=dcfg.lambda_rad,
            loss_mask=calib[0].loss_mask,
            doc_ids=calib[0].doc_ids,
        )
        probe_loss_end = end_parts["total"]

    eval_b = [b.to(device) for b in stream.sample_token_batches(dcfg.eval_batches)]
    ev = evaluate_model(student, eval_b, teacher=teacher, temperature=dcfg.temperature)

    return StageReport(
        stage="algebraic3",
        steps=total_steps,
        loss_history=losses,
        initial_loss=probe_loss_0,
        final_loss=probe_loss_end,
        calibration_stats=cal_stats,
        eval_metrics=asdict(ev),
    )


def run_stage3_mtp_head(
    teacher: BonsaiAlgebraicModel,
    student: BonsaiAlgebraicModel,
    stream: TokenBatchStream,
    dcfg: DistillConfig,
    use_ddp: bool = False,
    local_rank: int = 0,
) -> StageReport:
    """Execute Stage 3 (`--stage mtp-head`): attach & train `blk.{num_layers}` (`blk.24` on 2B) 1-layer MTP draft head."""
    device = torch.device(dcfg.device)
    teacher.eval()
    for p in teacher.parameters():
        p.requires_grad_(False)

    mtp_head = student.attach_or_init_stage3_mtp_head(algebraic_mtp=dcfg.algebraic_mtp)

    # Freeze trunk + embeddings + output_norm AND unused MTP anchor `gamma_tilde`; train strictly active MTP params!
    student.eval()
    mtp_head.train()
    trainable_mtp = student.prepare_ddp_trainable_params("mtp-head")

    if mtp_head.block.attn_mixer is not None and dcfg.algebraic_mtp:
        mtp_head.block.attn_mixer.update_bpmax_rd_running = True

    total_steps = max(2, dcfg.steps_stage3)
    rd_freeze_step = max(1, total_steps // 4)
    wrapped_mtp = _wrap_ddp(mtp_head, use_ddp, device, local_rank)
    opt = torch.optim.AdamW(trainable_mtp, lr=dcfg.lr_stage3, weight_decay=dcfg.weight_decay)

    calib = [b.to(device) for b in stream.sample_token_batches(max(1, dcfg.calib_batches))]
    batch_iter = stream.iter_batches()
    losses: List[float] = []

    def mtp_step_loss(batch: TokenBatch) -> torch.Tensor:
        batch_ids = batch.input_ids
        doc_ids = batch.doc_ids
        with torch.no_grad():
            t_out = teacher(batch_ids, compute_radial_loss=False, doc_ids=doc_ids)
            s_trunk = student(batch_ids, compute_radial_loss=False, doc_ids=doc_ids)
            emb_next = student.embed_tokens(batch_ids[:, 1:])
            hid_prev = s_trunk.hidden[:, :-1, :]

        mtp_doc_ids = doc_ids[:, :-1] if doc_ids is not None else None
        mtp_hid, mtp_logits = (
            wrapped_mtp(emb_next, hid_prev, student.project_lm_head, pos0=0, doc_ids=mtp_doc_ids)
            if use_ddp
            else mtp_head(emb_next, hid_prev, student.project_lm_head, pos0=0, doc_ids=mtp_doc_ids)
        )
        # `mtp_logits[:, t]` predicts `batch_ids[:, t + 2]`, matching `s_trunk.logits[:, t + 1]` and `t_out.logits[:, t + 1]`!
        pred_logits = mtp_logits[:, :-1, :].float()
        target_logits = t_out.logits[:, 1:-1, :].float()
        trunk_next_logits = s_trunk.logits[:, 1:-1, :].float()
        labels_t2 = batch_ids[:, 2:]

        eff_mask = batch.loss_mask[:, 2:].to(dtype=torch.float32, device=pred_logits.device)
        if doc_ids is not None:
            same_doc3 = (
                (doc_ids[:, :-2] == doc_ids[:, 1:-1]) & (doc_ids[:, 1:-1] == doc_ids[:, 2:])
            ).to(dtype=torch.float32, device=pred_logits.device)
            eff_mask = eff_mask * same_doc3
        denom = eff_mask.sum().clamp(min=1.0)

        s_log_p = F.log_softmax(pred_logits / dcfg.temperature, dim=-1)
        # Blend 50% teacher + 50% student trunk distribution so MTP maximizes speculative acceptance on student trunk!
        blend_p = 0.5 * F.softmax(target_logits / dcfg.temperature, dim=-1) + 0.5 * F.softmax(
            trunk_next_logits / dcfg.temperature, dim=-1
        )
        kl = (F.kl_div(s_log_p, blend_p, reduction="none").sum(dim=-1) * eff_mask).sum() / denom * (dcfg.temperature ** 2)
        ce_tok = F.cross_entropy(
            pred_logits.reshape(-1, pred_logits.shape[-1]), labels_t2.reshape(-1), reduction="none"
        ).reshape_as(eff_mask)
        ce = (ce_tok * eff_mask).sum() / denom
        cos_h_tok = 1.0 - F.cosine_similarity(mtp_hid[:, :-1, :].float(), s_trunk.hidden[:, 1:-1, :].float(), dim=-1)
        cos_h = (cos_h_tok * eff_mask).sum() / denom
        return dcfg.alpha_kl * kl + dcfg.alpha_ce * ce + dcfg.lambda_hid * cos_h

    with torch.no_grad():
        probe_loss_0 = float(mtp_step_loss(calib[0]).item())

    for step in range(total_steps):
        if step == rd_freeze_step:
            student.sync_bpmax_rd_to_config()
        lr = cosine_lr(step, total_steps, dcfg.lr_stage3, warmup_steps=min(2, total_steps // 4))
        for pg in opt.param_groups:
            pg["lr"] = lr

        accum = max(1, dcfg.grad_accum_steps)
        opt.zero_grad(set_to_none=True)
        step_total = 0.0
        for micro_step in range(accum):
            batch = next(batch_iter).to(device)
            sync_ctx = wrapped_mtp.no_sync() if (use_ddp and micro_step < accum - 1) else nullcontext()
            with sync_ctx:
                with _autocast_ctx(dcfg.device, dcfg.bf16):
                    loss = mtp_step_loss(batch)
                (loss / float(accum)).backward()
            step_total += float(loss.detach().item()) / float(accum)
        if dcfg.grad_clip > 0.0:
            torch.nn.utils.clip_grad_norm_(trainable_mtp, dcfg.grad_clip)
        opt.step()
        if use_ddp and step < rd_freeze_step:
            student.all_reduce_bpmax_rd_max()
        losses.append(step_total)

    student.sync_bpmax_rd_to_config()
    student.eval()
    with torch.no_grad():
        probe_loss_end = float(mtp_step_loss(calib[0]).item())

    eval_b = [b.to(device) for b in stream.sample_token_batches(dcfg.eval_batches)]
    ev = evaluate_model(student, eval_b, teacher=teacher, temperature=dcfg.temperature)

    return StageReport(
        stage="mtp-head",
        steps=total_steps,
        loss_history=losses,
        initial_loss=probe_loss_0,
        final_loss=probe_loss_end,
        eval_metrics=asdict(ev),
    )


def run_distillation_pipeline(
    teacher_gguf: Union[str, Path],
    out_dir: Union[str, Path],
    dcfg: DistillConfig,
    stream: TokenBatchStream,
    student_init_gguf: Optional[Union[str, Path]] = None,
) -> Tuple[BonsaiAlgebraicModel, List[StageReport], Path, Path]:
    """Run requested distillation stage(s) and export both `PTQ1_0` GGUF and Safetensors bundle to `out_dir`."""
    use_ddp = "RANK" in os.environ and "WORLD_SIZE" in os.environ and int(os.environ["WORLD_SIZE"]) > 1
    local_rank = int(os.environ.get("LOCAL_RANK", "0"))
    rank = int(os.environ.get("RANK", "0"))
    if use_ddp and not dist.is_initialized():
        backend = "nccl" if torch.cuda.is_available() else "gloo"
        dist.init_process_group(backend=backend)
        if torch.cuda.is_available():
            torch.cuda.set_device(local_rank)
            dcfg.device = f"cuda:{local_rank}"

    t_ckpt = BonsaiGgufReader(teacher_gguf).load_checkpoint()
    s_ckpt = (
        BonsaiGgufReader(student_init_gguf).load_checkpoint()
        if student_init_gguf is not None
        else copy.deepcopy(t_ckpt)
    )

    device = torch.device(dcfg.device)
    teacher = BonsaiAlgebraicModel.from_checkpoint(t_ckpt, qat_enabled=True).to(device)
    student = BonsaiAlgebraicModel.from_checkpoint(s_ckpt, qat_enabled=True).to(device)

    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)

    reports: List[StageReport] = []
    if dcfg.stage in ("tapernorm-bilinear", "all"):
        reports.append(run_stage1_tapernorm_bilinear(teacher, student, stream, dcfg, use_ddp, local_rank))
        if rank == 0 and dcfg.stage == "all":
            export_ptq1_gguf(student.to_checkpoint(), out_path / "stage1-tapernorm-bilinear.ptq1_0.gguf")
    if dcfg.stage in ("algebraic3", "all"):
        reports.append(run_stage2_algebraic3(teacher, student, stream, dcfg, use_ddp, local_rank))
        if rank == 0 and dcfg.stage == "all":
            export_ptq1_gguf(student.to_checkpoint(), out_path / "stage2-algebraic3.ptq1_0.gguf")
    if dcfg.stage in ("mtp-head", "all"):
        reports.append(run_stage3_mtp_head(teacher, student, stream, dcfg, use_ddp, local_rank))

    gguf_out = out_path / "bonsai-algebraic.ptq1_0.gguf"
    st_dir = out_path / "safetensors"

    if rank == 0:
        exported_ckpt = student.to_checkpoint()
        export_ptq1_gguf(exported_ckpt, gguf_out)
        export_safetensors_bundle(exported_ckpt, st_dir)
        summary = {
            "stage": dcfg.stage,
            "model_name": exported_ckpt.config.name,
            "algebraic_profile": {
                "stage": exported_ckpt.config.algebraic.stage,
                "gdn_mixer_mode": exported_ckpt.config.algebraic.gdn_mixer_mode.value,
                "attn_mixer_mode": exported_ckpt.config.algebraic.attn_mixer_mode.value,
                "ffn_mode": exported_ckpt.config.algebraic.ffn_mode.value,
                "norm_policy": exported_ckpt.config.algebraic.norm_policy.value,
                "anchor_cadence": exported_ckpt.config.algebraic.anchor_cadence,
                "anchor_barriers": exported_ckpt.config.algebraic.anchor_barriers,
                "chunk_size": exported_ckpt.config.algebraic.chunk_size,
                "bpmax_shift_c": exported_ckpt.config.algebraic.bpmax_shift_c,
                "has_mtp": exported_ckpt.config.mtp is not None,
            },
            "reports": [asdict(r) for r in reports],
        }
        (out_path / "distill_report.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    if use_ddp and dist.is_initialized():
        dist.barrier()
    return student, reports, gguf_out, st_dir


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="3-Stage Co-Design PyTorch QAT Trainer for Bonsai-2B-Algebraic3.")
    parser.add_argument("--teacher-gguf", default=None, help="Input Ternary-Bonsai PTQ1_0 GGUF (or omit with --synth-preset)")
    parser.add_argument("--student-gguf", default=None, help="Optional intermediate student GGUF to resume from")
    parser.add_argument("--synth-preset", default=None, choices=["tiny_test", "2b"], help="Generate synthetic teacher GGUF if --teacher-gguf omitted")
    parser.add_argument("--out-dir", required=True, help="Output directory for PTQ1_0 GGUF + Safetensors + report")
    parser.add_argument(
        "--stage",
        default="all",
        choices=["tapernorm-bilinear", "algebraic3", "mtp-head", "all"],
        help="Distillation stage to execute",
    )
    parser.add_argument("--preset", default=None, choices=["bonsai-2b-homelab"], help="Apply tuned homelab QAT hyperparameters (2B 3-stage cosine + grad accumulation + BF16 + activation checkpointing)")
    parser.add_argument("--steps", type=int, default=None, help="Steps per stage (overrides preset)")
    parser.add_argument("--batch-size", type=int, default=None)
    parser.add_argument("--seq-len", type=int, default=None)
    parser.add_argument("--grad-accum-steps", type=int, default=None, help="Micro-batches accumulated per optimizer step")
    parser.add_argument("--lr", type=float, default=None)
    parser.add_argument("--temperature", type=float, default=2.0)
    parser.add_argument("--lambda-hid", type=float, default=0.5)
    parser.add_argument("--lambda-rad", type=float, default=0.05)
    parser.add_argument("--chunk-size", type=int, default=32)
    parser.add_argument("--bpmax-shift-c", type=float, default=4.0)
    parser.add_argument(
        "--anchor-cadence",
        type=int,
        default=None,
        choices=[4, 8],
        help="0-homogeneous RMSNorm anchor barrier cadence: 4 ([3,7,11,15,19,23] 6-anchor, 15 mult levels on 2B) or 8 ([7,15,23] 3-anchor)",
    )
    parser.add_argument("--jsonl-corpus", default=None, help="Local JSONL corpus path ({'messages':...}, {'conversations':...}, {'text':...}, or {'input_ids':...})")
    parser.add_argument("--mix", default=None, choices=["trajectory-agentic"], help="Built-in multi-dataset trajectory mixture (90%% SWE/agent/tool-call/<think> trajectories + 10%% web anchor; default under --preset bonsai-2b-homelab)")
    parser.add_argument("--hf-dataset", default=None, help="Single streaming HuggingFace dataset override")
    parser.add_argument("--hf-subset", default=None, help="HuggingFace subset")
    parser.add_argument("--hf-split", default="train", help="HuggingFace split (default: train)")
    parser.add_argument("--tokenizer", default=None, help="HuggingFace tokenizer ID (auto-defaults to Qwen/Qwen3.5-4B for 248k Bonsai vocab)")
    parser.add_argument("--bf16", action="store_true", help="Enable BF16 mixed-precision autocast")
    parser.add_argument("--gradient-checkpointing", action="store_true", help="Enable per-layer activation checkpointing (< 14 GB VRAM on 2B)")
    parser.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args(argv)

    is_homelab = args.preset == "bonsai-2b-homelab"
    batch_size = args.batch_size if args.batch_size is not None else 2
    seq_len = args.seq_len if args.seq_len is not None else (1024 if is_homelab else 32)
    grad_accum = args.grad_accum_steps if args.grad_accum_steps is not None else (16 if is_homelab else 1)
    s1_steps = args.steps if args.steps is not None else (1800 if is_homelab else 15)
    s2_steps = args.steps if args.steps is not None else (3800 if is_homelab else 15)
    s3_steps = args.steps if args.steps is not None else (1800 if is_homelab else 15)
    lr1 = args.lr if args.lr is not None else (1.5e-4 if is_homelab else 3e-3)
    lr2 = args.lr if args.lr is not None else (1.5e-4 if is_homelab else 3e-3)
    lr3 = args.lr if args.lr is not None else (3.0e-4 if is_homelab else 3e-3)
    use_bf16 = args.bf16 or (is_homelab and args.device.startswith("cuda"))
    use_ckpt = args.gradient_checkpointing or is_homelab

    torch.manual_seed(args.seed)
    np.random.seed(args.seed)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    teacher_path: Path
    if args.teacher_gguf is not None:
        teacher_path = Path(args.teacher_gguf)
    elif args.synth_preset is not None:
        teacher_path = out_dir / f"synth_teacher_{args.synth_preset}.gguf"
        generate_synthetic_gguf(teacher_path, preset=args.synth_preset, seed=args.seed)
    else:
        raise ValueError("Provide either --teacher-gguf or --synth-preset")

    hdr = BonsaiGgufReader(teacher_path)
    t_cfg = hdr.to_config()
    rank = int(os.environ.get("RANK", "0"))
    world_size = int(os.environ.get("WORLD_SIZE", "1"))

    mix_preset = args.mix
    if mix_preset is None and is_homelab and args.jsonl_corpus is None and args.hf_dataset is None:
        mix_preset = "trajectory-agentic"

    gguf_doc_eos = hdr.metadata.get("tokenizer.ggml.padding_token_id")
    if gguf_doc_eos is None:
        gguf_doc_eos = hdr.metadata.get("tokenizer.ggml.eos_token_id")
    stream = TokenBatchStream(
        vocab_size=t_cfg.vocab_size,
        batch_size=batch_size,
        seq_len=seq_len,
        jsonl_path=args.jsonl_corpus,
        hf_dataset=args.hf_dataset,
        hf_subset=args.hf_subset,
        hf_split=args.hf_split,
        mix_preset=mix_preset,
        tokenizer_name=args.tokenizer,
        eos_token_id=int(gguf_doc_eos) if gguf_doc_eos is not None else None,
        seed=args.seed,
        rank=rank,
        world_size=world_size,
        fixed_pool_batches=8 if (args.jsonl_corpus is None and args.hf_dataset is None and mix_preset is None) else None,
    )
    dcfg = DistillConfig(
        stage=args.stage,
        steps_stage1=s1_steps,
        steps_stage2=s2_steps,
        steps_stage3=s3_steps,
        lr_stage1=lr1,
        lr_stage2=lr2,
        lr_stage3=lr3,
        temperature=args.temperature,
        lambda_hid=args.lambda_hid,
        lambda_rad=args.lambda_rad,
        chunk_size=args.chunk_size,
        bpmax_shift_c=args.bpmax_shift_c,
        anchor_cadence=args.anchor_cadence,
        bf16=use_bf16,
        gradient_checkpointing=use_ckpt,
        grad_accum_steps=grad_accum,
        device=args.device,
    )

    t0 = time.time()
    student, reports, gguf_out, st_dir = run_distillation_pipeline(
        teacher_gguf=teacher_path,
        out_dir=out_dir,
        dcfg=dcfg,
        stream=stream,
        student_init_gguf=args.student_gguf,
    )
    elapsed = time.time() - t0
    if rank == 0:
        prompt = [1, 2, 3, 4]
        gen = greedy_generate(student, prompt, max_new_tokens=6)
        spec_match = True
        if student.mtp is not None:
            s_gen, _ = speculative_generate_mtp(student, prompt, max_new_tokens=6, draft_k=2)
            spec_match = s_gen == gen
        print(
            json.dumps(
                {
                    "elapsed_sec": round(elapsed, 3),
                    "exported_gguf": str(gguf_out),
                    "exported_safetensors": str(st_dir),
                    "greedy_tokens": gen,
                    "mtp_speculative_exact": spec_match,
                    "stages": [
                        {
                            "stage": r.stage,
                            "initial_loss": round(r.initial_loss, 6),
                            "final_loss": round(r.final_loss, 6),
                            "fold_max_abs_diff": r.fold_max_abs_diff,
                        }
                        for r in reports
                    ],
                },
                indent=2,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
