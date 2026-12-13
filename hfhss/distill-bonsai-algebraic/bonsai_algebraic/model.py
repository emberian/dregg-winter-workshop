"""3-Stage Co-Design PyTorch QAT Model for `Bonsai-2B-Algebraic3` (+ `blk.24` MTP speculative draft head).

Implements:
- Exact step-0 bit/float parity with `Ternary-Bonsai-2.5` (`PTQ1_0` + `H_512`/`H_1024` Walsh-Hadamard + GDN + GQA).
- Stage 1 (`tapernorm-bilinear`):
  * `TaperNorm` (`arXiv:2602.10408` Eq. 3-5) decaying `g: 1 -> 0` on 45/48 internal norms while keeping 3 periodic
    0-homogeneous RMSNorm scale-anchor barriers (`[7, 15, 23]` on 24L 2B) + radial anchor loss, with lossless export folding.
  * `Swish_beta` annealing (`beta: 1 -> 0`, `arXiv:2406.03947` / `2502.01032`) -> degree-2 `BilinearGLU` (`0.5` folded
    losslessly into `ffn_gate`'s FP16 group-128 scale) under Straight-Through Estimator (STE) ternary QAT.
- Stage 2 (`algebraic3`):
  * `Taylor-Calibrate` (`arXiv:2606.16429`) conversion of all GDN layers into division-free Chunked Power-Retention
    (`p = 2, W = 32`, `arXiv:2507.04239` Theorem 2.1: read-only chunk-boundary `SPOW_2` state `S_{nW}` + intra-chunk
    quadratic `(Q_i^T K_j)^2 V_j`, zero `l2norm_qk`, zero `SiLU` conv, zero per-token division).
  * Conversion of all Full-GQA layers into division-free `BPMax` (`p = 4`, `Powerformer` ACL'25: `(s_ij + c)^4 / R_d`
    with calibrated batch-max denominator `R_d`, folded linear Q/K scales, and degree-1 affine output gate).
- Stage 3 (`mtp-head`):
  * `blk.24` (`blk.{num_layers}`) 1-layer Multi-Token Prediction (`MTP`) draft head (`eh_proj: 2D -> D` + 1 full-attn block).
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import torch
import torch.distributed as dist
import torch.nn as nn
import torch.nn.functional as F
from torch.utils.checkpoint import checkpoint as grad_checkpoint

FP16_MIN_NORMAL: float = 2.0 ** -14  # 6.103515625e-5 (smallest positive normal IEEE-754 binary16)
FP16_MAX_SAFE: float = 3.0e4

from .config import (
    AlgebraicProfile,
    AttnMixerMode,
    BonsaiAlgebraicConfig,
    FfnMode,
    GdnMixerMode,
    MtpHeadConfig,
    NormMode,
    NormPolicyKind,
)
from .gguf_io import (
    PTQ1_0_BLOCK_ELEMS,
    BonsaiCheckpointData,
    TernaryTensorData,
    dequantize_ptq1_0_f32,
    quantize_fp32_to_ternary_g128,
)
from .hadamard import inverse_signed_fwht_torch, signed_fwht_torch


# ---------------------------------------------------------------------------
# Group-128 Ternary (`{-1, 0, +1}`) + FP16 Scale STE QAT Linear with FWHT
# ---------------------------------------------------------------------------


def ste_quantize_ternary_g128(weight: torch.Tensor, group_size: int = 128) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Differentiable Straight-Through Estimator for group-128 ternary `{-1, 0, +1}` + FP16 group scale.

    Any already-quantized `PTQ1_0` tensor `W = trits * fp16_scale` is an exact fixed point (`0.0` drift at step 0).
    Returns `(w_ste[N, K], trits[N, K], scale_q[N, K//128])` in `float32`.
    """
    n, k = weight.shape
    kb = k // group_size
    wg = weight.float().reshape(n, kb, group_size)
    with torch.no_grad():
        abs_mean = wg.abs().mean(dim=-1, keepdim=True)
        thresh = 0.5 * abs_mean
        trits = (wg > thresh).to(torch.float32) - (wg < -thresh).to(torch.float32)
    nnz = trits.abs().sum(dim=-1, keepdim=True).clamp(min=1.0)
    scale_fp32 = ((wg * trits).sum(dim=-1, keepdim=True) / nnz).clamp(min=0.0, max=65000.0)
    scale_f16_val = scale_fp32.to(torch.float16).to(torch.float32)
    scale_q = scale_fp32 + (scale_f16_val - scale_fp32).detach()
    wg_quant = trits * scale_q
    w_ste = wg + (wg_quant - wg).detach()
    return w_ste.reshape(n, k), trits.reshape(n, k), scale_f16_val.reshape(n, kb)


class HadamardTernaryLinear(nn.Module):
    """Hadamard-rotated group-128 ternary `PTQ1_0` linear projection (`y = W_ternary @ (H_B(signs * x) / sqrt(B))`)."""

    def __init__(
        self,
        in_features: int,
        out_features: int,
        hadamard_block: int,
        signs: Optional[Sequence[int]] = None,
        group_size: int = 128,
        rotated: bool = True,
        qat_enabled: bool = True,
    ) -> None:
        super().__init__()
        if in_features % group_size != 0:
            raise ValueError(f"in_features={in_features} must be divisible by group_size={group_size}")
        if rotated and in_features % hadamard_block != 0:
            raise ValueError(f"in_features={in_features} must be divisible by hadamard_block={hadamard_block}")
        self.in_features = in_features
        self.out_features = out_features
        self.hadamard_block = hadamard_block
        self.group_size = group_size
        self.rotated = rotated
        self.qat_enabled = qat_enabled

        self.weight = nn.Parameter(torch.empty(out_features, in_features, dtype=torch.float32))
        sign_arr = (
            torch.tensor([float(s) for s in signs], dtype=torch.float32)
            if signs is not None
            else torch.ones(in_features, dtype=torch.float32)
        )
        self.register_buffer("signs", sign_arr)
        nn.init.normal_(self.weight, mean=0.0, std=0.5 / math.sqrt(float(in_features)))

    def load_ptq1(self, td: TernaryTensorData) -> None:
        dense = td.dequantize_f32()
        if dense.shape != (self.out_features, self.in_features):
            raise ValueError(
                f"PTQ1 shape {dense.shape} != expected ({self.out_features}, {self.in_features})"
            )
        with torch.no_grad():
            self.weight.copy_(torch.from_numpy(dense))

    def export_ptq1(self) -> TernaryTensorData:
        with torch.no_grad():
            _, trits, scales = ste_quantize_ternary_g128(self.weight.detach(), self.group_size)
            return TernaryTensorData(
                trits=trits.cpu().numpy().astype(np.int8),
                scales=scales.cpu().numpy().astype("<f2").astype(np.float32),
            )

    def can_scale_exact_pow2_without_subnormal(
        self,
        factor: float,
        min_normal: float = FP16_MIN_NORMAL,
        max_safe: float = FP16_MAX_SAFE,
    ) -> bool:
        """Return True iff scaling all non-zero FP16 group scales by `factor` stays strictly inside normal FP16 range."""
        with torch.no_grad():
            _, _, sc = ste_quantize_ternary_g128(self.weight.detach(), self.group_size)
            nz = sc[sc > 0.0]
            if nz.numel() == 0:
                return True
            lo = float(nz.min().item()) * float(factor)
            hi = float(nz.max().item()) * float(factor)
            return lo >= min_normal and hi <= max_safe

    def scale_weights_exact_pow2(self, factor: float) -> None:
        """Multiply latent weights (and thus FP16 group-128 scales) by an exact power of 2 (e.g. `0.5` -> `0.0` FP16 error)."""
        with torch.no_grad():
            self.weight.mul_(float(factor))

    def effective_unrotated_weight(self) -> torch.Tensor:
        """Materialize dense `W_eff[N, K] = W_ternary @ (H_B / sqrt(B)) @ diag(signs)` (as in `layer.rs::IntProj::folded`)."""
        w_q, _, _ = ste_quantize_ternary_g128(self.weight, self.group_size) if self.qat_enabled else (self.weight.float(), None, None)
        if not self.rotated:
            return w_q
        # Since H_B is symmetric, W_q @ (H_B / sqrt(B)) @ diag(signs) == inverse_signed_fwht_rows(W_q, signs)
        return inverse_signed_fwht_torch(w_q, self.signs, self.hadamard_block)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        orig_dtype = x.dtype
        xr = signed_fwht_torch(x.float(), self.signs, self.hadamard_block) if self.rotated else x.float()
        if self.qat_enabled:
            w_q, _, _ = ste_quantize_ternary_g128(self.weight, self.group_size)
        else:
            w_q = self.weight.float()
        if not self.training and not torch.is_grad_enabled():
            out = F.linear(xr.double(), w_q.double()).to(torch.float32)
        else:
            out = F.linear(xr, w_q)
        return out.to(orig_dtype)


# ---------------------------------------------------------------------------
# TaperNorm (`arXiv:2602.10408` Eq. 3-5) & Folded `IdentityScale`
# ---------------------------------------------------------------------------


class TaperNorm(nn.Module):
    """Gated normalization transition `g * RMSNorm(h) * gamma + (1 - g) * c_star * h * gamma_tilde`."""

    def __init__(
        self,
        dim: int,
        eps: float = 1e-6,
        is_anchor: bool = False,
        mode: NormMode = NormMode.RMS_NORM,
    ) -> None:
        super().__init__()
        self.dim = dim
        self.eps = eps
        self.is_anchor = is_anchor
        self.mode = mode

        self.gamma = nn.Parameter(torch.ones(dim, dtype=torch.float32))
        self.gamma_tilde = nn.Parameter(torch.ones(dim, dtype=torch.float32))
        self.register_buffer("c_star", torch.tensor(1.0, dtype=torch.float32))
        self.register_buffer("gate_g", torch.tensor(1.0, dtype=torch.float32))

        # Accumulators for least-squares Eq. (4) calibration: c* = E[||h * gamma||^2 / r(h)] / E[||h * gamma||^2]
        self.calibrating: bool = False
        self._cal_num: float = 0.0
        self._cal_den: float = 0.0
        self._cal_count: int = 0
        self.sync_ddp_requires_grad(trainable=True)

    def sync_ddp_requires_grad(self, trainable: bool = True) -> None:
        """Ensure unused parameters (`gamma_tilde` on anchors/folded norms, both on `IDENTITY`) have `requires_grad=False` for DDP."""
        if not trainable or self.mode == NormMode.IDENTITY:
            self.gamma.requires_grad_(False)
            self.gamma_tilde.requires_grad_(False)
        elif self.mode == NormMode.IDENTITY_SCALE or self.is_anchor:
            self.gamma.requires_grad_(True)
            self.gamma_tilde.requires_grad_(False)
        else:
            self.gamma.requires_grad_(True)
            self.gamma_tilde.requires_grad_(True)

    def load_weight(self, w: np.ndarray, mode: NormMode = NormMode.RMS_NORM) -> None:
        t = torch.from_numpy(np.asarray(w, dtype=np.float32).reshape(self.dim))
        with torch.no_grad():
            self.gamma.copy_(t)
            self.gamma_tilde.copy_(t)
            self.c_star.fill_(1.0)
            self.gate_g.fill_(1.0)
        self.mode = mode
        self.sync_ddp_requires_grad(trainable=self.gamma.requires_grad)

    def begin_calibration(self) -> None:
        if self.mode == NormMode.RMS_NORM and not self.is_anchor:
            self.calibrating = True
            self._cal_num = 0.0
            self._cal_den = 0.0
            self._cal_count = 0

    def finalize_calibration(self) -> float:
        self.calibrating = False
        if self.is_anchor or self.mode != NormMode.RMS_NORM:
            return 1.0
        if self._cal_den > 1e-12 and self._cal_count > 0:
            c_val = float(self._cal_num / self._cal_den)
        else:
            c_val = 1.0
        with torch.no_grad():
            self.c_star.fill_(c_val)
            self.gamma_tilde.copy_(self.gamma)
        return c_val

    def set_gate(self, g: float) -> None:
        if self.is_anchor:
            with torch.no_grad():
                self.gate_g.fill_(1.0)
        else:
            with torch.no_grad():
                self.gate_g.fill_(float(max(0.0, min(1.0, g))))

    def effective_linear_scale(self) -> torch.Tensor:
        """At `g = 0`, returns the exact per-feature linear scale `(1 - g) * c_star * gamma_tilde`."""
        g = float(self.gate_g.item())
        return (1.0 - g) * self.c_star.float() * self.gamma_tilde.float()

    def fold_to_identity_scale(
        self,
        rotated_consumers: Sequence[HadamardTernaryLinear],
        dense_consumers: Sequence[nn.Parameter] = (),
        absorb_dyadic_into_ptq1: bool = True,
    ) -> float:
        """Fold `(1 - g) * c_star * gamma_tilde` at `g = 0`:
        - Absorbs the nearest safe dyadic power-of-two scalar `2^k` losslessly into downstream `PTQ1_0` FP16 scales
          (and dense unrotated consumers), avoiding any FP16 mantissa rounding drift!
        - Stores the remaining exact FP32 per-channel vector in `self.gamma` with `self.mode = NormMode.IDENTITY_SCALE`
          (zero `RMSNorm`, zero `rsqrt`, zero division, and foldable column-wise into `W_eff` on cryptographic workers).
        """
        if self.is_anchor or self.mode != NormMode.RMS_NORM:
            return 1.0
        g = float(self.gate_g.item())
        if g > 1e-7:
            raise ValueError(f"Cannot fold TaperNorm while gate_g={g} > 0 (must decay g -> 0 first)")

        with torch.no_grad():
            scale_vec = self.effective_linear_scale()
            mean_abs = float(scale_vec.abs().mean().item())
            pow2 = 1.0
            if absorb_dyadic_into_ptq1 and mean_abs > 1e-6 and len(rotated_consumers) > 0:
                k_exp = int(round(math.log2(mean_abs)))
                # Clamp exponent shift so FP16 group scales never underflow into FP16 subnormals (< 2^-14 ~= 6.1e-5)
                k_exp = max(-3, min(3, k_exp))
                candidate = 2.0 ** k_exp
                # Require post-shift scales >= 2 * FP16_MIN_NORMAL (~1.22e-4) so neither this fold nor a
                # subsequent exact 0.5 bilinear/GDN fold can ever push PTQ1_0 scales into FP16 subnormals (< 2^-14).
                min_safe = max(1.0e-4, 2.0 * FP16_MIN_NORMAL)
                safe = all(
                    proj.can_scale_exact_pow2_without_subnormal(candidate, min_normal=min_safe, max_safe=FP16_MAX_SAFE)
                    for proj in rotated_consumers
                )
                if safe:
                    pow2 = candidate
                    for proj in rotated_consumers:
                        proj.scale_weights_exact_pow2(pow2)
                    for dp in dense_consumers:
                        dp.mul_(pow2)

            residual_vec = scale_vec / pow2
            self.gamma.copy_(residual_vec)
            self.gamma_tilde.copy_(residual_vec)
            self.c_star.fill_(1.0)
            self.gate_g.fill_(0.0)
            self.mode = NormMode.IDENTITY_SCALE
            self.sync_ddp_requires_grad(trainable=self.gamma.requires_grad)
            return pow2

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        if self.mode == NormMode.IDENTITY:
            return x
        orig_dtype = x.dtype
        xf = x.float()
        if self.mode == NormMode.IDENTITY_SCALE:
            return (xf * self.gamma.float()).to(orig_dtype)

        r = torch.sqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        if self.calibrating and not self.is_anchor:
            with torch.no_grad():
                hg2 = (xf * self.gamma.float()).pow(2).sum(dim=-1)  # [...,]
                self._cal_num += float((hg2 / r.squeeze(-1)).sum().item())
                self._cal_den += float(hg2.sum().item())
                self._cal_count += int(hg2.numel())

        rms_out = (xf / r) * self.gamma.float()
        if self.is_anchor:
            return rms_out.to(orig_dtype)
        eff_gain = self.c_star.float() * self.gamma_tilde.float()
        lin_out = xf * eff_gain
        g_t = self.gate_g.float()
        if not torch.is_grad_enabled():
            g = float(g_t.item())
            if g >= 1.0 - 1e-9:
                return rms_out.to(orig_dtype)
            if g <= 1e-9:
                return lin_out.to(orig_dtype)
        # Under autograd / DDP, compute the weighted combination unconditionally even at g=1.0 or g=0.0
        # so neither `self.gamma` nor `self.gamma_tilde` ever finishes forward with `grad=None`.
        return (g_t * rms_out + (1.0 - g_t) * lin_out).to(orig_dtype)


# ---------------------------------------------------------------------------
# Partial NeoX RoPE & Symmetric Power `SPOW_2` (`arXiv:2507.04239` Lemma 4.2)
# ---------------------------------------------------------------------------


def compute_doc_ids_from_eos(token_ids: torch.Tensor, eos_token_id: int) -> torch.Tensor:
    """Assign monotonically increasing per-row document IDs that increment strictly *after* every `eos_token_id`."""
    is_eos = token_ids == int(eos_token_id)
    doc_starts = F.pad(is_eos[:, :-1].to(torch.long), (1, 0), value=0)
    return doc_starts.cumsum(dim=1)


def compute_positions_from_doc_ids(doc_ids: torch.Tensor) -> torch.Tensor:
    """Compute within-document 0-based positions `[B, T]` resetting to `0` at every document boundary."""
    b_sz, t_len = doc_ids.shape
    idx = torch.arange(t_len, device=doc_ids.device, dtype=torch.long).unsqueeze(0).expand(b_sz, t_len)
    starts = torch.ones_like(doc_ids, dtype=torch.bool)
    if t_len > 1:
        starts[:, 1:] = doc_ids[:, 1:] != doc_ids[:, :-1]
    start_idx = torch.where(starts, idx, torch.zeros_like(idx)).cummax(dim=1).values
    return idx - start_idx


def apply_partial_rope_torch(
    x: torch.Tensor,
    rotary_dim: int,
    rope_theta: float,
    pos0: int = 0,
    positions: Optional[torch.Tensor] = None,
) -> torch.Tensor:
    """Apply partial NeoX RoPE (`pairs (i, i + rot_dim//2)`) on `[B, T, H, D_head]` matching `bonsai_engine.rs`."""
    if rotary_dim <= 0:
        return x
    orig_dtype = x.dtype
    xf = x.float()
    _, t, _, _ = xf.shape
    half = rotary_dim // 2
    idx = torch.arange(half, device=xf.device, dtype=torch.float64)
    inv_freq = (float(rope_theta) ** (-2.0 * idx / float(rotary_dim))).to(torch.float32)
    if positions is not None:
        angles = positions.to(device=xf.device, dtype=torch.float32)[:, :, None] * inv_freq[None, None, :]  # [B, T, half]
        cos = torch.cos(angles)[:, :, None, :]
        sin = torch.sin(angles)[:, :, None, :]
    else:
        pos_1d = torch.arange(pos0, pos0 + t, device=xf.device, dtype=torch.float32)
        angles = pos_1d[:, None] * inv_freq[None, :]  # [T, half]
        cos = torch.cos(angles)[None, :, None, :]
        sin = torch.sin(angles)[None, :, None, :]

    x_rot = xf[..., :rotary_dim]
    x_tail = xf[..., rotary_dim:]
    x1 = x_rot[..., :half]
    x2 = x_rot[..., half:rotary_dim]
    r1 = x1 * cos - x2 * sin
    r2 = x2 * cos + x1 * sin
    return torch.cat([r1, r2, x_tail], dim=-1).to(orig_dtype)


def spow2_features_torch(x: torch.Tensor) -> torch.Tensor:
    """Symmetric power `SPOW_2(x)` (`[..., d] -> [..., d*(d+1)//2]`) s.t. `<SPOW_2(q), SPOW_2(k)> == (q^T k)^2`."""
    d = x.shape[-1]
    idx_i, idx_j = torch.triu_indices(d, d, device=x.device)
    prod = x[..., idx_i] * x[..., idx_j]
    off_diag = (idx_i != idx_j).to(x.dtype)
    mult = 1.0 + (math.sqrt(2.0) - 1.0) * off_diag
    return prod * mult


@dataclass
class ChunkedPowerRetentionState:
    """Read-only chunk-boundary `SPOW_2` state `S_{nW}` + append-only intra-chunk buffer (`W = 32`, Theorem 2.1)."""

    chunk_size: int
    s_boundary: torch.Tensor  # [B, NV, HD, D2] — read-only within each W-token chunk!
    k_buf: List[torch.Tensor]  # <= W-1 entries of [B, NK, HD]
    v_buf: List[torch.Tensor]  # <= W-1 entries of [B, NV, HD]
    tokens_seen: int = 0
    flushes: int = 0

    @classmethod
    def zeros(cls, batch_size: int, nk: int, nv: int, hd: int, chunk_size: int, device: torch.device) -> "ChunkedPowerRetentionState":
        d2 = (hd * (hd + 1)) // 2
        return cls(
            chunk_size=chunk_size,
            s_boundary=torch.zeros(batch_size, nv, hd, d2, dtype=torch.float32, device=device),
            k_buf=[],
            v_buf=[],
            tokens_seen=0,
            flushes=0,
        )

    def clone(self) -> "ChunkedPowerRetentionState":
        return ChunkedPowerRetentionState(
            chunk_size=self.chunk_size,
            s_boundary=self.s_boundary.clone(),
            k_buf=[k.clone() for k in self.k_buf],
            v_buf=[v.clone() for v in self.v_buf],
            tokens_seen=self.tokens_seen,
            flushes=self.flushes,
        )


@dataclass
class StockGdnStateTorch:
    """Stateful recurrent cache for stock Gated-DeltaNet (`conv_tail` + `[B, NV, HD, HD]` state)."""

    conv_tail: Optional[torch.Tensor]  # [B, qkv_dim, <= ck - 1]
    s: torch.Tensor  # [B, NV, HD, HD]

    @classmethod
    def zeros(cls, batch_size: int, nv: int, hd: int, device: torch.device) -> "StockGdnStateTorch":
        return cls(
            conv_tail=None,
            s=torch.zeros(batch_size, nv, hd, hd, dtype=torch.float32, device=device),
        )

    def clone(self) -> "StockGdnStateTorch":
        return StockGdnStateTorch(
            conv_tail=self.conv_tail.clone() if self.conv_tail is not None else None,
            s=self.s.clone(),
        )


@dataclass
class BonsaiModelState:
    """Incremental stateful execution cache mirroring Rust `bonsai_model::AlgebraicModelState`."""

    pos: int
    layer_states: List[Any]
    mtp_kv: Optional[Tuple[torch.Tensor, torch.Tensor]] = None

    def clone(self) -> "BonsaiModelState":
        cloned_layers: List[Any] = []
        for st in self.layer_states:
            if st is None:
                cloned_layers.append(None)
            elif isinstance(st, (ChunkedPowerRetentionState, StockGdnStateTorch)):
                cloned_layers.append(st.clone())
            else:
                k_c, v_c = st
                cloned_layers.append((k_c.clone(), v_c.clone()))
        mtp_c = (self.mtp_kv[0].clone(), self.mtp_kv[1].clone()) if self.mtp_kv is not None else None
        return BonsaiModelState(pos=self.pos, layer_states=cloned_layers, mtp_kv=mtp_c)


# ---------------------------------------------------------------------------
# Layer Mixers: GDN / ChunkedPowerRetentionP2 & Full-GQA / BPMax-P4
# ---------------------------------------------------------------------------


def reorder_gdn_v_torch(gated: torch.Tensor, nk: int, nv: int, hd: int, grouped: bool) -> torch.Tensor:
    """Reorder `[B, T, NV * HD]` from tiled `(r * nk + kh)` to grouped `(kh * ratio + r)` when `gdn_v_grouped`."""
    ratio = nv // max(1, nk)
    if not grouped or ratio <= 1:
        return gated
    b, t, _ = gated.shape
    v = gated.reshape(b, t, ratio, nk, hd).permute(0, 1, 3, 2, 4).contiguous()
    return v.reshape(b, t, nv * hd)


class GdnOrPowerRetentionMixer(nn.Module):
    """Hybrid linear-attention mixer supporting stock `GDN` (Stage 0/1) and `ChunkedPowerRetentionP2` (Stage 2/3)."""

    def __init__(self, cfg: BonsaiAlgebraicConfig, layer_idx: int) -> None:
        super().__init__()
        self.cfg = cfg
        self.layer_idx = layer_idx
        self.mode: GdnMixerMode = cfg.algebraic.gdn_mixer_mode
        self.chunk_size: int = cfg.algebraic.chunk_size

        d = cfg.hidden_size
        hb = cfg.hadamard_block
        signs_d = cfg.hadamard.signs_for_width(d)
        signs_v = cfg.hadamard.signs_for_width(cfg.val_dim)

        self.qkv_proj = HadamardTernaryLinear(d, cfg.qkv_dim, hb, signs=signs_d, group_size=cfg.group_size)
        self.gate_proj = HadamardTernaryLinear(d, cfg.val_dim, hb, signs=signs_d, group_size=cfg.group_size)
        self.ssm_out = HadamardTernaryLinear(cfg.val_dim, d, hb, signs=signs_v, group_size=cfg.group_size)

        self.ssm_conv1d = nn.Parameter(
            torch.zeros(cfg.qkv_dim, cfg.linear_conv_kernel_dim, dtype=torch.float32)
        )
        self.ssm_a = nn.Parameter(torch.full((cfg.linear_num_value_heads,), -0.5, dtype=torch.float32))
        self.ssm_dt_bias = nn.Parameter(torch.full((cfg.linear_num_value_heads,), -1.0, dtype=torch.float32))
        self.ssm_alpha = nn.Parameter(torch.zeros(cfg.linear_num_value_heads, d, dtype=torch.float32))
        self.ssm_beta = nn.Parameter(torch.zeros(cfg.linear_num_value_heads, d, dtype=torch.float32))
        self.ssm_norm = nn.Parameter(torch.ones(cfg.linear_head_dim, dtype=torch.float32))

        # Calibration statistics collected during Taylor-Calibrate (`arXiv:2606.16429`)
        self._cal_collecting: bool = False
        self._cal_alpha_sum: Optional[torch.Tensor] = None
        self._cal_beta_sum: Optional[torch.Tensor] = None
        self._cal_core_rms_num: float = 0.0
        self._cal_core_rms_den: float = 0.0
        self._cal_teacher_samples: List[Tuple[torch.Tensor, torch.Tensor]] = []
        self._cal_tokens: int = 0

    def begin_taylor_calibration(self) -> None:
        nv = self.cfg.linear_num_value_heads
        self._cal_collecting = True
        self._cal_alpha_sum = torch.zeros(nv, dtype=torch.float64)
        self._cal_beta_sum = torch.zeros(nv, dtype=torch.float64)
        self._cal_core_rms_num = 0.0
        self._cal_core_rms_den = 0.0
        self._cal_teacher_samples = []
        self._cal_tokens = 0

    def finalize_taylor_calibration(self, chunk_size: int = 32) -> Dict[str, float]:
        """Convert this GDN mixer into division-free `ChunkedPowerRetentionP2` via Taylor-Calibrate Eq. (8)-(10)."""
        self._cal_collecting = False
        nv = self.cfg.linear_num_value_heads
        nk = self.cfg.linear_num_key_heads
        hd = self.cfg.linear_head_dim

        with torch.no_grad():
            if self._cal_tokens > 0 and self._cal_alpha_sum is not None:
                mean_alpha = (self._cal_alpha_sum / float(self._cal_tokens)).clamp(0.25, 0.995)
                # Lookback half-life distance d_h -> exponential decay gamma_h = exp(log_gamma_h)
                log_gamma = torch.log(mean_alpha).to(dtype=torch.float32, device=self.ssm_a.device)
            else:
                # Fallback from static ssm_a * softplus(ssm_dt_bias)
                g0 = self.ssm_a.float() * F.softplus(self.ssm_dt_bias.float())
                log_gamma = g0.clamp(-2.0, -0.01)

            # Calibrate ssm_norm linear fold c_ssm = E[||core * w||^2 / r(core)] / E[||core * w||^2]
            c_ssm = (
                float(self._cal_core_rms_num / self._cal_core_rms_den)
                if self._cal_core_rms_den > 1e-12
                else 1.0
            )
            self.ssm_norm.mul_(c_ssm)

            # Fold 0.5 (from SiLU(z) -> 0.5 * z linear gate) losslessly into `gate_proj` FP16 scales
            # only if all non-zero group scales stay strictly above FP16_MIN_NORMAL; otherwise fold into FP32 `ssm_norm`.
            folded_half_into_gate = self.gate_proj.can_scale_exact_pow2_without_subnormal(0.5)
            if folded_half_into_gate:
                self.gate_proj.scale_weights_exact_pow2(0.5)

            # Calibrate per-head value write/amplitude scale `beta_star` (`ssm_dt_bias`) by least-squares matching
            # student quadratic retention output against teacher pre-gate normalized core on calibration samples!
            self.ssm_a.copy_(log_gamma.clamp(-3.0, -0.002))
            beta_init = torch.ones(nv, dtype=torch.float32, device=self.ssm_dt_bias.device)
            if self._cal_teacher_samples:
                num_acc = torch.zeros(nv, dtype=torch.float64, device=self.ssm_dt_bias.device)
                den_acc = torch.zeros(nv, dtype=torch.float64, device=self.ssm_dt_bias.device)
                gamma_vec = torch.exp(self.ssm_a.float())
                inv_sqrt_hd = 1.0 / math.sqrt(float(hd))
                for xn1_cpu, target_core_cpu in self._cal_teacher_samples:
                    xn1_s = xn1_cpu.to(self.ssm_a.device)
                    tgt = target_core_cpu.to(self.ssm_a.device)  # [B, T, NV, HD] (after teacher RMSNorm * ssm_norm)
                    qkv_s = self.qkv_proj(xn1_s).float()
                    kdim = nk * hd
                    q_s = qkv_s[..., :kdim].reshape(xn1_s.shape[0], xn1_s.shape[1], nk, hd) * inv_sqrt_hd
                    k_s = qkv_s[..., kdim : 2 * kdim].reshape(xn1_s.shape[0], xn1_s.shape[1], nk, hd) * inv_sqrt_hd
                    v_s = qkv_s[..., 2 * kdim :].reshape(xn1_s.shape[0], xn1_s.shape[1], nv, hd)
                    y_unit = self._power_retention_p2_parallel(q_s, k_s, v_s, gamma_vec)
                    y_scaled = y_unit * self.ssm_norm.float().view(1, 1, 1, hd)
                    num_acc += (y_scaled.double() * tgt.double()).sum(dim=(0, 1, 3))
                    den_acc += y_scaled.double().pow(2).sum(dim=(0, 1, 3))
                solved = (num_acc / den_acc.clamp(min=1e-8)).to(torch.float32)
                # Keep positive well-conditioned initial scale
                rms_ratio = torch.sqrt(
                    (
                        sum(t[1].double().pow(2).sum(dim=(0, 1, 3)) for t in self._cal_teacher_samples).to(self.ssm_a.device)
                        / den_acc.clamp(min=1e-8)
                    ).clamp(min=1e-4, max=100.0)
                ).to(torch.float32)
                beta_init = torch.where(solved > 1e-3, solved.clamp(0.02, 25.0), rms_ratio.clamp(0.05, 10.0))

            if not folded_half_into_gate:
                self.ssm_norm.mul_(0.5)
            self.ssm_dt_bias.copy_(beta_init)
            self._cal_teacher_samples = []
            self.mode = GdnMixerMode.CHUNKED_POWER_RETENTION_P2
            self.chunk_size = chunk_size
            # Freeze replaced stock-GDN parameters immediately so DDP never sees unused requires_grad=True params
            self.ssm_conv1d.requires_grad_(False)
            self.ssm_alpha.requires_grad_(False)
            self.ssm_beta.requires_grad_(False)
            return {
                "mean_gamma": float(torch.exp(self.ssm_a.detach()).mean().item()),
                "mean_beta_scale": float(self.ssm_dt_bias.detach().mean().item()),
                "c_ssm": c_ssm,
            }

    def _forward_stock_gdn(
        self,
        xn1: torch.Tensor,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        """Exact GGUF Gated-DeltaNet forward matching `bonsai_engine.rs` lines 8779-8878 to < 1e-6."""
        orig_dtype = xn1.dtype
        b_sz, t_len, _ = xn1.shape
        nk = self.cfg.linear_num_key_heads
        nv = self.cfg.linear_num_value_heads
        hd = self.cfg.linear_head_dim
        kdim = self.cfg.key_dim
        vdim = self.cfg.val_dim
        qkv_dim = self.cfg.qkv_dim
        ck = self.cfg.linear_conv_kernel_dim

        qkv = self.qkv_proj(xn1).float()  # [B, T, qkv_dim]
        z = self.gate_proj(xn1).float()  # [B, T, vdim]
        a_raw = F.linear(xn1.float(), self.ssm_alpha.float())  # [B, T, nv]
        b_raw = F.linear(xn1.float(), self.ssm_beta.float())  # [B, T, nv]

        # Causal depthwise conv1d (`tap j` multiplies `t - (ck - 1) + j`) + SiLU, resetting across doc boundaries!
        if doc_ids is None:
            qkv_ch = qkv.transpose(1, 2)  # [B, qkv_dim, T]
            qkv_pad = F.pad(qkv_ch, (ck - 1, 0))
            conv_w = self.ssm_conv1d.float().unsqueeze(1)  # [qkv_dim, 1, ck]
            conv_pre = F.conv1d(qkv_pad, conv_w, groups=qkv_dim)  # [B, qkv_dim, T]
            conv_act = F.silu(conv_pre).transpose(1, 2).contiguous()  # [B, T, qkv_dim]
        else:
            qkv_pad = F.pad(qkv, (0, 0, ck - 1, 0))  # [B, T + ck - 1, qkv_dim]
            doc_pad = F.pad(doc_ids, (ck - 1, 0), value=-1)  # [B, T + ck - 1]
            conv_w = self.ssm_conv1d.float()  # [qkv_dim, ck]
            conv_acc = torch.zeros_like(qkv)
            for j in range(ck):
                same = (doc_pad[:, j : j + t_len] == doc_ids).to(qkv.dtype).unsqueeze(-1)
                conv_acc = conv_acc + (qkv_pad[:, j : j + t_len, :] * same) * conv_w[:, j].view(1, 1, qkv_dim)
            conv_act = F.silu(conv_acc)

        q_slice = conv_act[..., :kdim].reshape(b_sz, t_len, nk, hd)
        k_slice = conv_act[..., kdim : 2 * kdim].reshape(b_sz, t_len, nk, hd)
        v_slice = conv_act[..., 2 * kdim :].reshape(b_sz, t_len, nv, hd)

        q_inv = torch.rsqrt(q_slice.pow(2).sum(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        k_inv = torch.rsqrt(k_slice.pow(2).sum(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        q_scaled = (q_slice * q_inv) * (1.0 / math.sqrt(float(hd)))
        k_unit = k_slice * k_inv

        beta = torch.sigmoid(b_raw)  # [B, T, nv]
        g = self.ssm_a.float().view(1, 1, nv) * F.softplus(
            a_raw + self.ssm_dt_bias.float().view(1, 1, nv)
        )
        alpha = torch.exp(g)  # [B, T, nv]

        # Tiled head pairing: value head `h` pairs with key head `kh = h % nk`
        kh_idx = torch.arange(nv, device=xn1.device) % nk
        q_v = q_scaled[:, :, kh_idx, :]  # [B, T, nv, hd]
        k_v = k_unit[:, :, kh_idx, :]  # [B, T, nv, hd]

        # Recurrent gated delta rule: S_t = alpha_t * S_{t-1} + k_t * ((v_t - S_{t-1}^T k_t) * beta_t)^T
        s = torch.zeros(b_sz, nv, hd, hd, dtype=torch.float32, device=xn1.device)
        outs: List[torch.Tensor] = []
        for r in range(t_len):
            a_r = alpha[:, r, :, None, None]
            if doc_ids is not None and r > 0:
                keep = (doc_ids[:, r] == doc_ids[:, r - 1]).to(s.dtype).view(b_sz, 1, 1, 1)
                a_r = a_r * keep
            b_r = beta[:, r, :, None]
            k_r = k_v[:, r, :, :]  # [B, nv, hd]
            q_r = q_v[:, r, :, :]
            v_r = v_slice[:, r, :, :]
            s = s * a_r
            u = torch.einsum("bnhj,bnh->bnj", s, k_r)
            delta = (v_r - u) * b_r
            s = s + k_r.unsqueeze(-1) * delta.unsqueeze(-2)
            o_r = torch.einsum("bnhj,bnh->bnj", s, q_r)
            outs.append(o_r)
        core = torch.stack(outs, dim=1)  # [B, T, nv, hd]

        core_r = torch.sqrt(core.pow(2).mean(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        normed = (core / core_r) * self.ssm_norm.float().view(1, 1, 1, hd)

        if self._cal_collecting:
            with torch.no_grad():
                if self._cal_alpha_sum is not None and self._cal_beta_sum is not None:
                    self._cal_alpha_sum += alpha.detach().double().sum(dim=(0, 1)).cpu()
                    self._cal_beta_sum += beta.detach().double().sum(dim=(0, 1)).cpu()
                    self._cal_tokens += int(b_sz * t_len)
                cw2 = (core.detach() * self.ssm_norm.detach().float().view(1, 1, 1, hd)).pow(2).sum(dim=-1)
                self._cal_core_rms_num += float((cw2 / core_r.detach().squeeze(-1)).sum().item())
                self._cal_core_rms_den += float(cw2.sum().item())
                if len(self._cal_teacher_samples) < 8:
                    self._cal_teacher_samples.append((xn1.detach().float().cpu(), normed.detach().float().cpu()))

        gated = (normed * F.silu(z.reshape(b_sz, t_len, nv, hd))).reshape(b_sz, t_len, vdim)
        gated = reorder_gdn_v_torch(gated, nk, nv, hd, self.cfg.gdn_v_grouped)
        return self.ssm_out(gated.to(orig_dtype))

    def forward_stock_gdn_stateful(
        self,
        xn1: torch.Tensor,
        state: Optional[StockGdnStateTorch] = None,
        save_step_snapshots: bool = False,
    ) -> Tuple[torch.Tensor, StockGdnStateTorch, Optional[List[StockGdnStateTorch]]]:
        """Stateful incremental execution for stock `GDN` matching Rust `StockGdnState`."""
        orig_dtype = xn1.dtype
        b_sz, t_len, _ = xn1.shape
        nk = self.cfg.linear_num_key_heads
        nv = self.cfg.linear_num_value_heads
        hd = self.cfg.linear_head_dim
        kdim = self.cfg.key_dim
        vdim = self.cfg.val_dim
        qkv_dim = self.cfg.qkv_dim
        ck = self.cfg.linear_conv_kernel_dim

        if state is None:
            state = StockGdnStateTorch.zeros(b_sz, nv, hd, xn1.device)

        qkv = self.qkv_proj(xn1).float()  # [B, T, qkv_dim]
        z = self.gate_proj(xn1).float()
        a_raw = F.linear(xn1.float(), self.ssm_alpha.float())
        b_raw = F.linear(xn1.float(), self.ssm_beta.float())

        qkv_ch = qkv.transpose(1, 2)  # [B, qkv_dim, T]
        if state.conv_tail is not None:
            hist = torch.cat([state.conv_tail, qkv_ch], dim=2)
            tail_len = state.conv_tail.shape[2]
        else:
            hist = qkv_ch
            tail_len = 0
        pad_left = max(0, (ck - 1) - tail_len)
        hist_padded = F.pad(hist, (pad_left, 0)) if pad_left > 0 else hist[:, :, -(t_len + ck - 1) :]
        conv_w = self.ssm_conv1d.float().unsqueeze(1)
        conv_pre = F.conv1d(hist_padded, conv_w, groups=qkv_dim)
        conv_act = F.silu(conv_pre).transpose(1, 2).contiguous()

        q_slice = conv_act[..., :kdim].reshape(b_sz, t_len, nk, hd)
        k_slice = conv_act[..., kdim : 2 * kdim].reshape(b_sz, t_len, nk, hd)
        v_slice = conv_act[..., 2 * kdim :].reshape(b_sz, t_len, nv, hd)

        q_inv = torch.rsqrt(q_slice.pow(2).sum(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        k_inv = torch.rsqrt(k_slice.pow(2).sum(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        q_scaled = (q_slice * q_inv) * (1.0 / math.sqrt(float(hd)))
        k_unit = k_slice * k_inv

        beta = torch.sigmoid(b_raw)
        g = self.ssm_a.float().view(1, 1, nv) * F.softplus(
            a_raw + self.ssm_dt_bias.float().view(1, 1, nv)
        )
        alpha = torch.exp(g)

        kh_idx = torch.arange(nv, device=xn1.device) % nk
        q_v = q_scaled[:, :, kh_idx, :]
        k_v = k_unit[:, :, kh_idx, :]

        s = state.s
        outs: List[torch.Tensor] = []
        snaps: Optional[List[StockGdnStateTorch]] = [] if save_step_snapshots else None
        keep_w = max(0, ck - 1)
        for r in range(t_len):
            a_r = alpha[:, r, :, None, None]
            b_r = beta[:, r, :, None]
            k_r = k_v[:, r, :, :]
            q_r = q_v[:, r, :, :]
            v_r = v_slice[:, r, :, :]
            s = s * a_r
            u = torch.einsum("bnhj,bnh->bnj", s, k_r)
            delta = (v_r - u) * b_r
            s = s + k_r.unsqueeze(-1) * delta.unsqueeze(-2)
            o_r = torch.einsum("bnhj,bnh->bnj", s, q_r)
            outs.append(o_r)
            if snaps is not None:
                hist_end = tail_len + r + 1
                sub_tail = hist[:, :, max(0, hist_end - keep_w) : hist_end].clone() if keep_w > 0 else None
                snaps.append(StockGdnStateTorch(conv_tail=sub_tail, s=s.clone()))

        new_tail = hist[:, :, -keep_w:].clone() if (keep_w > 0 and hist.shape[2] > 0) else None
        state.conv_tail = new_tail
        state.s = s

        core = torch.stack(outs, dim=1)
        core_r = torch.sqrt(core.pow(2).mean(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
        normed = (core / core_r) * self.ssm_norm.float().view(1, 1, 1, hd)
        gated = (normed * F.silu(z.reshape(b_sz, t_len, nv, hd))).reshape(b_sz, t_len, vdim)
        gated = reorder_gdn_v_torch(gated, nk, nv, hd, self.cfg.gdn_v_grouped)
        return self.ssm_out(gated.to(orig_dtype)), state, snaps

    def _power_retention_p2_parallel(
        self,
        q: torch.Tensor,
        k: torch.Tensor,
        v_scaled: torch.Tensor,
        gamma: torch.Tensor,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        """Exact parallel quadratic Power-Retention (`p = 2`):
        `Y_i^{(h)} = sum_{j <= i, doc(j)=doc(i)} gamma_h^{i - j} (q_{i, kh}^T k_{j, kh})^2 v_{j, h}`.
        Mathematically identical (`< 1e-6`) to chunked `W = 32` `SPOW_2` execution (Theorem 2.1).
        """
        _, t_len, nk, _ = q.shape
        nv = v_scaled.shape[2]
        # Pairwise inner products per key head: [B, NK, T, T]
        qk = torch.einsum("btkh,bskh->bkts", q, k)
        qk2 = qk * qk  # degree-2 symmetric power kernel (q_i^T k_j)^2

        kh_idx = torch.arange(nv, device=q.device) % nk
        qk2_v = qk2[:, kh_idx, :, :]  # [B, NV, T, T]

        # Exact causal exponential decay mask gamma_h^{i - j} for j <= i (masked across doc boundaries!)
        pos = torch.arange(t_len, device=q.device, dtype=torch.float32)
        diff = pos[:, None] - pos[None, :]  # [T, T]
        causal = diff >= 0.0
        if doc_ids is not None:
            same_doc = doc_ids[:, :, None] == doc_ids[:, None, :]  # [B, T, T]
            mask = causal.view(1, 1, t_len, t_len) & same_doc.unsqueeze(1)
        else:
            mask = causal.view(1, 1, t_len, t_len)
        diff_clamped = diff.clamp(min=0.0)
        log_g = torch.log(gamma.clamp(min=1e-6)).view(1, nv, 1, 1)
        decay = torch.exp(log_g * diff_clamped.view(1, 1, t_len, t_len)) * mask.to(torch.float32)
        weights = qk2_v * decay  # [B, NV, T, T]
        out = torch.einsum("bnts,bsnh->btnh", weights, v_scaled)
        return out

    def forward_chunked_stateful(
        self,
        xn1: torch.Tensor,
        state: Optional[ChunkedPowerRetentionState] = None,
        doc_ids: Optional[torch.Tensor] = None,
        save_step_snapshots: bool = False,
    ) -> Tuple[torch.Tensor, ChunkedPowerRetentionState]:
        """Theorem 2.1 stateful execution with read-only chunk-boundary `S_{nW}` (`W = chunk_size`) + intra-chunk quadratic."""
        out, st, _ = self._forward_chunked_stateful_impl(
            xn1, state=state, doc_ids=doc_ids, save_step_snapshots=save_step_snapshots
        )
        return out, st

    def _forward_chunked_stateful_impl(
        self,
        xn1: torch.Tensor,
        state: Optional[ChunkedPowerRetentionState] = None,
        doc_ids: Optional[torch.Tensor] = None,
        save_step_snapshots: bool = False,
    ) -> Tuple[torch.Tensor, ChunkedPowerRetentionState, Optional[Dict[str, Any]]]:
        if self.mode != GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
            raise RuntimeError("forward_chunked_stateful requires CHUNKED_POWER_RETENTION_P2 mode")
        orig_dtype = xn1.dtype
        b_sz, t_len, _ = xn1.shape
        nk = self.cfg.linear_num_key_heads
        nv = self.cfg.linear_num_value_heads
        hd = self.cfg.linear_head_dim
        kdim = self.cfg.key_dim
        vdim = self.cfg.val_dim
        w_chunk = self.chunk_size

        if state is None:
            state = ChunkedPowerRetentionState.zeros(b_sz, nk, nv, hd, w_chunk, xn1.device)

        # Lightweight rollback record: copies `s_boundary` ONLY if a chunk flush occurs during this verify batch!
        rollback_info: Optional[Dict[str, Any]] = None
        if save_step_snapshots:
            will_flush = (len(state.k_buf) + t_len) >= w_chunk
            rollback_info = {
                "kind": "power_retention",
                "had_flush": will_flush,
                "orig_k_len": len(state.k_buf),
                "orig_tokens_seen": state.tokens_seen,
                "orig_flushes": state.flushes,
                "pre_flush_state": state.clone() if will_flush else None,
                "step_states": [] if will_flush else None,
            }

        qkv = self.qkv_proj(xn1).float()
        z = self.gate_proj(xn1).float()
        inv_sqrt_hd = 1.0 / math.sqrt(float(hd))
        q_all = qkv[..., :kdim].reshape(b_sz, t_len, nk, hd) * inv_sqrt_hd
        k_all = qkv[..., kdim : 2 * kdim].reshape(b_sz, t_len, nk, hd) * inv_sqrt_hd
        log_gamma = self.ssm_a.float().clamp(min=-4.0, max=-1e-4)
        gamma = torch.exp(log_gamma)  # [NV]
        v_all = qkv[..., 2 * kdim :].reshape(b_sz, t_len, nv, hd) * self.ssm_dt_bias.float().view(1, 1, nv, 1)

        kh_idx = torch.arange(nv, device=xn1.device) % nk
        outs: List[torch.Tensor] = []

        for r in range(t_len):
            if doc_ids is not None and r > 0:
                keep_b = (doc_ids[:, r] == doc_ids[:, r - 1]).to(torch.float32)
                if not bool(keep_b.all().item()):
                    state.s_boundary = state.s_boundary * keep_b.view(b_sz, 1, 1, 1)
                    state.v_buf = [vb * keep_b.view(b_sz, 1, 1) for vb in state.v_buf]

            m = len(state.k_buf)  # intra-chunk offset 0 <= m < W
            q_step = q_all[:, r, :, :]  # [B, NK, HD]
            k_step = k_all[:, r, :, :]  # [B, NK, HD]
            v_step = v_all[:, r, :, :]  # [B, NV, HD]

            # 1. Read-only chunk-boundary contribution: gamma^{m+1} * S_{nW} * SPOW_2(q_step)
            phi_q = spow2_features_torch(q_step)[:, kh_idx, :]  # [B, NV, D2]
            g_pow_boundary = (gamma ** float(m + 1)).view(1, nv, 1)
            y_step = g_pow_boundary * torch.einsum("bnhd,bnd->bnh", state.s_boundary, phi_q)

            # 2. Append current (k_step, v_step) to intra-chunk buffer & evaluate intra-chunk quadratic sum
            state.k_buf.append(k_step)
            state.v_buf.append(v_step)
            cur_len = len(state.k_buf)  # m + 1
            k_stack = torch.stack(state.k_buf, dim=1)  # [B, m+1, NK, HD]
            v_stack = torch.stack(state.v_buf, dim=1)  # [B, m+1, NV, HD]

            dots = torch.einsum("bkh,bjkh->bjk", q_step, k_stack)  # [B, m+1, NK]
            dots2_v = (dots * dots)[:, :, kh_idx]  # [B, m+1, NV]
            exps = torch.arange(cur_len - 1, -1, -1, device=xn1.device, dtype=torch.float32)  # [m, m-1, ..., 0]
            g_intra = torch.exp(log_gamma.view(1, 1, nv) * exps.view(1, cur_len, 1))  # [1, m+1, NV]
            y_intra = torch.einsum("bjn,bjnh->bnh", dots2_v * g_intra, v_stack)
            outs.append(y_step + y_intra)
            state.tokens_seen += 1

            # 3. 1/W Amortized chunk-boundary rollover ONLY when buffer hits W!
            if len(state.k_buf) == w_chunk:
                phi_k_stack = spow2_features_torch(k_stack)[:, :, kh_idx, :]  # [B, W, NV, D2]
                exps_w = torch.arange(w_chunk - 1, -1, -1, device=xn1.device, dtype=torch.float32)
                g_roll = torch.exp(log_gamma.view(1, 1, nv, 1) * exps_w.view(1, w_chunk, 1, 1))
                delta_s = torch.einsum("bwnh,bwnd->bnhd", v_stack * g_roll, phi_k_stack)
                g_w = (gamma ** float(w_chunk)).view(1, nv, 1, 1)
                state.s_boundary = g_w * state.s_boundary + delta_s
                state.k_buf.clear()
                state.v_buf.clear()
                state.flushes += 1

            if rollback_info is not None and rollback_info["step_states"] is not None:
                rollback_info["step_states"].append(state.clone())

        core = torch.stack(outs, dim=1)  # [B, T, NV, HD]
        gated = (core * self.ssm_norm.float().view(1, 1, 1, hd)).reshape(b_sz, t_len, vdim) * z
        gated = reorder_gdn_v_torch(gated, nk, nv, hd, self.cfg.gdn_v_grouped)
        return self.ssm_out(gated.to(orig_dtype)), state, rollback_info

    def forward(
        self,
        xn1: torch.Tensor,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        if self.mode == GdnMixerMode.GDN:
            return self._forward_stock_gdn(xn1, doc_ids=doc_ids)

        orig_dtype = xn1.dtype
        b_sz, t_len, _ = xn1.shape
        nk = self.cfg.linear_num_key_heads
        nv = self.cfg.linear_num_value_heads
        hd = self.cfg.linear_head_dim
        kdim = self.cfg.key_dim
        vdim = self.cfg.val_dim

        qkv = self.qkv_proj(xn1).float()
        z = self.gate_proj(xn1).float()
        inv_sqrt_hd = 1.0 / math.sqrt(float(hd))
        q = qkv[..., :kdim].reshape(b_sz, t_len, nk, hd) * inv_sqrt_hd
        k = qkv[..., kdim : 2 * kdim].reshape(b_sz, t_len, nk, hd) * inv_sqrt_hd
        gamma = torch.exp(self.ssm_a.float().clamp(min=-4.0, max=-1e-4))
        v_scaled = qkv[..., 2 * kdim :].reshape(b_sz, t_len, nv, hd) * self.ssm_dt_bias.float().view(1, 1, nv, 1)

        core = self._power_retention_p2_parallel(q, k, v_scaled, gamma, doc_ids=doc_ids)
        gated = (core * self.ssm_norm.float().view(1, 1, 1, hd)).reshape(b_sz, t_len, vdim) * z
        gated = reorder_gdn_v_torch(gated, nk, nv, hd, self.cfg.gdn_v_grouped)
        return self.ssm_out(gated.to(orig_dtype))


class FullAttnOrBpMaxMixer(nn.Module):
    """Full-GQA mixer supporting stock `Softmax` (Stage 0/1) and division-free `BPMax` (`p = 4`, Stage 2/3)."""

    def __init__(
        self,
        cfg: BonsaiAlgebraicConfig,
        layer_idx: int,
        mode: Optional[AttnMixerMode] = None,
        bpmax_shift_c: Optional[float] = None,
    ) -> None:
        super().__init__()
        self.cfg = cfg
        self.layer_idx = layer_idx
        self.mode: AttnMixerMode = mode if mode is not None else cfg.algebraic.attn_mixer_mode
        self.bpmax_shift_c: float = (
            float(bpmax_shift_c) if bpmax_shift_c is not None else float(cfg.algebraic.bpmax_shift_c)
        )

        d = cfg.hidden_size
        hb = cfg.hadamard_block
        signs_d = cfg.hadamard.signs_for_width(d)
        signs_o = cfg.hadamard.signs_for_width(cfg.attn_o_dim)

        self.attn_q = HadamardTernaryLinear(d, cfg.attn_q_rows, hb, signs=signs_d, group_size=cfg.group_size)
        self.attn_k = HadamardTernaryLinear(d, cfg.attn_kv_dim, hb, signs=signs_d, group_size=cfg.group_size)
        self.attn_v = HadamardTernaryLinear(d, cfg.attn_kv_dim, hb, signs=signs_d, group_size=cfg.group_size)
        self.attn_output = HadamardTernaryLinear(
            cfg.attn_o_dim, d, hb, signs=signs_o, group_size=cfg.group_size
        )

        self.attn_q_norm = nn.Parameter(torch.ones(cfg.head_dim, dtype=torch.float32))
        self.attn_k_norm = nn.Parameter(torch.ones(cfg.head_dim, dtype=torch.float32))
        self.register_buffer(
            "bpmax_rd",
            torch.full((cfg.num_attention_heads,), 64.0, dtype=torch.float32),
        )
        self.update_bpmax_rd_running: bool = False

        # Calibration accumulators for Q/K norm folding + BPMax batch-max R_d
        self._cal_collecting: bool = False
        self._q_num: float = 0.0
        self._q_den: float = 0.0
        self._k_num: float = 0.0
        self._k_den: float = 0.0
        self._cal_q_samples: List[torch.Tensor] = []
        self._cal_k_samples: List[torch.Tensor] = []

    def begin_bpmax_calibration(self) -> None:
        self._cal_collecting = True
        self._q_num = 0.0
        self._q_den = 0.0
        self._k_num = 0.0
        self._k_den = 0.0
        self._cal_q_samples = []
        self._cal_k_samples = []

    def finalize_bpmax_calibration(self, shift_c: float = 4.0) -> List[float]:
        """Fold per-head Q/K RMSNorms into linear `IdentityScale` gains and calibrate `BPMax` (`p = 4`) `R_d`."""
        self._cal_collecting = False
        self.bpmax_shift_c = float(shift_c)
        nh = self.cfg.num_attention_heads
        nkv = self.cfg.num_key_value_heads
        ahd = self.cfg.head_dim
        gqa = self.cfg.attn_gqa_ratio

        with torch.no_grad():
            cq = float(self._q_num / self._q_den) if self._q_den > 1e-12 else 1.0
            ck = float(self._k_num / self._k_den) if self._k_den > 1e-12 else 1.0
            self.attn_q_norm.mul_(cq)
            self.attn_k_norm.mul_(ck)

            rd_max = torch.ones(nh, dtype=torch.float32, device=self.bpmax_rd.device)
            if self._cal_q_samples and self._cal_k_samples:
                scale = 1.0 / math.sqrt(float(ahd))
                kv_idx = torch.arange(nh, device=self.bpmax_rd.device) // gqa
                for q_raw_cpu, k_raw_cpu in zip(self._cal_q_samples, self._cal_k_samples):
                    qr = q_raw_cpu.to(self.bpmax_rd.device) * self.attn_q_norm.float().view(1, 1, 1, ahd)
                    kr = k_raw_cpu.to(self.bpmax_rd.device) * self.attn_k_norm.float().view(1, 1, 1, ahd)
                    q_rot = apply_partial_rope_torch(qr, self.cfg.rotary_dim, self.cfg.rope_theta, pos0=0)
                    k_rot = apply_partial_rope_torch(kr, self.cfg.rotary_dim, self.cfg.rope_theta, pos0=0)
                    k_exp = k_rot[:, :, kv_idx, :]  # [B, T, NH, AHD]
                    scores = torch.einsum("bthd,bshd->bhts", q_rot, k_exp) * scale
                    t_len = scores.shape[-1]
                    causal = torch.tril(torch.ones(t_len, t_len, device=scores.device, dtype=torch.bool))
                    sq = (scores + self.bpmax_shift_c).pow(2)
                    p4 = (sq * sq) * causal.to(torch.float32).view(1, 1, t_len, t_len)
                    row_sums = p4.sum(dim=-1).amax(dim=(0, 2))  # [NH]
                    rd_max = torch.maximum(rd_max, row_sums * 1.05)  # 5% headroom anchor per Powerformer §3.1
            else:
                rd_max.fill_(float((self.bpmax_shift_c ** 4) * 16.0))

            self.bpmax_rd.copy_(rd_max.clamp(min=1.0))
            self._cal_q_samples = []
            self._cal_k_samples = []
            self.mode = AttnMixerMode.BPMAX_P4
            return [float(x) for x in self.bpmax_rd.detach().cpu().tolist()]

    def forward(
        self,
        xn1: torch.Tensor,
        kv_cache: Optional[Tuple[torch.Tensor, torch.Tensor]] = None,
        pos0: int = 0,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> Tuple[torch.Tensor, Tuple[torch.Tensor, torch.Tensor]]:
        orig_dtype = xn1.dtype
        b_sz, t_len, _ = xn1.shape
        nh = self.cfg.num_attention_heads
        nkv = self.cfg.num_key_value_heads
        ahd = self.cfg.head_dim
        gqa = self.cfg.attn_gqa_ratio

        qg = self.attn_q(xn1).float().reshape(b_sz, t_len, nh, 2, ahd)
        q_raw = qg[:, :, :, 0, :]
        gate = qg[:, :, :, 1, :]
        k_raw = self.attn_k(xn1).float().reshape(b_sz, t_len, nkv, ahd)
        v_att = self.attn_v(xn1).float().reshape(b_sz, t_len, nkv, ahd)

        if self.mode == AttnMixerMode.SOFTMAX_GQA:
            qr = torch.sqrt(q_raw.pow(2).mean(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
            kr = torch.sqrt(k_raw.pow(2).mean(dim=-1, keepdim=True) + self.cfg.rms_norm_eps)
            if self._cal_collecting:
                with torch.no_grad():
                    qw2 = (q_raw * self.attn_q_norm.float().view(1, 1, 1, ahd)).pow(2).sum(dim=-1)
                    kw2 = (k_raw * self.attn_k_norm.float().view(1, 1, 1, ahd)).pow(2).sum(dim=-1)
                    self._q_num += float((qw2 / qr.squeeze(-1)).sum().item())
                    self._q_den += float(qw2.sum().item())
                    self._k_num += float((kw2 / kr.squeeze(-1)).sum().item())
                    self._k_den += float(kw2.sum().item())
                    if len(self._cal_q_samples) < 8:
                        self._cal_q_samples.append(q_raw.detach().cpu())
                        self._cal_k_samples.append(k_raw.detach().cpu())
            q = (q_raw / qr) * self.attn_q_norm.float().view(1, 1, 1, ahd)
            k = (k_raw / kr) * self.attn_k_norm.float().view(1, 1, 1, ahd)
        else:
            # Division-free folded linear Q/K scaling
            q = q_raw * self.attn_q_norm.float().view(1, 1, 1, ahd)
            k = k_raw * self.attn_k_norm.float().view(1, 1, 1, ahd)

        rope_positions = compute_positions_from_doc_ids(doc_ids) if (doc_ids is not None and kv_cache is None) else None
        q = apply_partial_rope_torch(q, self.cfg.rotary_dim, self.cfg.rope_theta, pos0=pos0, positions=rope_positions)
        k = apply_partial_rope_torch(k, self.cfg.rotary_dim, self.cfg.rope_theta, pos0=pos0, positions=rope_positions)

        if kv_cache is not None:
            k_full = torch.cat([kv_cache[0], k], dim=1)
            v_full = torch.cat([kv_cache[1], v_att], dim=1)
        else:
            k_full = k
            v_full = v_att
        new_cache = (k_full, v_full)

        s_len = k_full.shape[1]
        kv_idx = torch.arange(nh, device=xn1.device) // gqa
        k_exp = k_full[:, :, kv_idx, :]  # [B, S, NH, AHD]
        v_exp = v_full[:, :, kv_idx, :]  # [B, S, NH, AHD]

        scale = 1.0 / math.sqrt(float(ahd))
        scores = torch.einsum("bthd,bshd->bhts", q, k_exp) * scale  # [B, NH, T, S]

        q_pos = torch.arange(pos0, pos0 + t_len, device=xn1.device)[:, None]
        k_pos = torch.arange(0, s_len, device=xn1.device)[None, :]
        causal = q_pos >= k_pos  # [T, S]
        if doc_ids is not None and kv_cache is None:
            same_doc = doc_ids[:, :, None] == doc_ids[:, None, :]  # [B, T, T]
            attn_mask = causal.view(1, 1, t_len, s_len) & same_doc.unsqueeze(1)
        else:
            attn_mask = causal.view(1, 1, t_len, s_len)

        if self.mode == AttnMixerMode.SOFTMAX_GQA:
            masked_scores = scores.masked_fill(~attn_mask, float("-inf"))
            weights = torch.softmax(masked_scores, dim=-1)
            acc = torch.einsum("bhts,bshd->bthd", weights, v_exp)
            gated = acc * torch.sigmoid(gate)
        else:
            # Division-free BPMax (p = 4): ((s_ij + c)^2)^2 * (1 / R_d) + degree-1 affine gate (0.5 + 0.25 * gate)
            shifted_sq = (scores + self.bpmax_shift_c).pow(2)
            num = (shifted_sq * shifted_sq) * attn_mask.to(torch.float32)
            if self.update_bpmax_rd_running and self.training:
                with torch.no_grad():
                    batch_max = num.sum(dim=-1).amax(dim=(0, 2))
                    self.bpmax_rd.copy_(torch.maximum(self.bpmax_rd, batch_max * 1.02))
            inv_rd = (1.0 / self.bpmax_rd.float().clamp(min=1e-6)).view(1, nh, 1, 1)
            weights = num * inv_rd
            acc = torch.einsum("bhts,bshd->bthd", weights, v_exp)
            gated = acc * (0.5 + 0.25 * gate)

        merged = gated.reshape(b_sz, t_len, nh * ahd)
        return self.attn_output(merged.to(orig_dtype)), new_cache


# ---------------------------------------------------------------------------
# Feed-Forward Block (`Swish_beta` -> Degree-2 `BilinearGLU`) & Decoder Block
# ---------------------------------------------------------------------------


class BonsaiFfn(nn.Module):
    """SwiGLU FFN with `Swish_beta` annealing (`beta: 1.0 -> 0.0`) and exact folding into degree-2 `BilinearGLU`."""

    def __init__(self, cfg: BonsaiAlgebraicConfig, ffn_mode: Optional[FfnMode] = None) -> None:
        super().__init__()
        self.cfg = cfg
        self.ffn_mode: FfnMode = ffn_mode if ffn_mode is not None else cfg.algebraic.ffn_mode
        d = cfg.hidden_size
        inter = cfg.intermediate_size
        hb = cfg.hadamard_block
        signs_d = cfg.hadamard.signs_for_width(d)
        signs_i = cfg.hadamard.signs_for_width(inter)

        self.ffn_gate = HadamardTernaryLinear(d, inter, hb, signs=signs_d, group_size=cfg.group_size)
        self.ffn_up = HadamardTernaryLinear(d, inter, hb, signs=signs_d, group_size=cfg.group_size)
        self.ffn_down = HadamardTernaryLinear(inter, d, hb, signs=signs_i, group_size=cfg.group_size)
        self.register_buffer("swish_beta", torch.tensor(1.0, dtype=torch.float32))

    def set_swish_beta(self, beta: float) -> None:
        with torch.no_grad():
            self.swish_beta.fill_(float(max(0.0, min(1.0, beta))))

    def fold_swish_beta_to_bilinear(
        self,
        post_attention_norm: Optional[TaperNorm] = None,
    ) -> str:
        """At `swish_beta == 0`, `x * sigmoid(0 * x) == 0.5 * x`: fold `0.5` ONCE without pushing any
        `PTQ1_0` ternary group scale into IEEE-754 FP16 subnormals (`< 2^-14 ~= 6.1e-5`).

        Checks `(ffn_gate, ffn_up, ffn_down)` in order for exact subnormal-free `0.5` absorption; if all
        three ternary projections already sit near the FP16 normal floor, absorbs `sqrt(0.5)` into the
        upstream FP32 `post_attention_norm` scale vector (`(sqrt(0.5)*gate)*(sqrt(0.5)*up) == 0.5*gate*up`).
        """
        if self.ffn_mode == FfnMode.BILINEAR_GLU:
            return "already_folded"
        beta = float(self.swish_beta.item())
        if beta > 1e-7:
            raise ValueError(f"Cannot fold Swish_beta to BilinearGLU while beta={beta} > 0")
        target: str
        if self.ffn_gate.can_scale_exact_pow2_without_subnormal(0.5):
            self.ffn_gate.scale_weights_exact_pow2(0.5)
            target = "ffn_gate"
        elif self.ffn_up.can_scale_exact_pow2_without_subnormal(0.5):
            self.ffn_up.scale_weights_exact_pow2(0.5)
            target = "ffn_up"
        elif self.ffn_down.can_scale_exact_pow2_without_subnormal(0.5):
            self.ffn_down.scale_weights_exact_pow2(0.5)
            target = "ffn_down"
        elif post_attention_norm is not None and post_attention_norm.mode != NormMode.IDENTITY:
            inv_sqrt2 = math.sqrt(0.5)
            with torch.no_grad():
                post_attention_norm.gamma.mul_(inv_sqrt2)
                post_attention_norm.gamma_tilde.mul_(inv_sqrt2)
            target = "post_attention_norm"
        else:
            self.ffn_gate.scale_weights_exact_pow2(0.5)
            target = "ffn_gate_fallback"
        self.ffn_mode = FfnMode.BILINEAR_GLU
        return target

    def forward(self, xn2: torch.Tensor) -> torch.Tensor:
        orig_dtype = xn2.dtype
        gt = self.ffn_gate(xn2).float()
        up = self.ffn_up(xn2).float()
        if self.ffn_mode == FfnMode.BILINEAR_GLU:
            act = gt * up
        else:
            beta = self.swish_beta.float()
            act = (gt * torch.sigmoid(beta * gt)) * up
        return self.ffn_down(act.to(orig_dtype))


class BonsaiDecoderLayer(nn.Module):
    """One hybrid Bonsai trunk block (or `blk.{L}` MTP full-attention block)."""

    def __init__(
        self,
        cfg: BonsaiAlgebraicConfig,
        layer_idx: int,
        force_full_attention: bool = False,
        attn_mode_override: Optional[AttnMixerMode] = None,
        ffn_mode_override: Optional[FfnMode] = None,
        attn_norm_is_anchor: bool = False,
        post_norm_is_anchor: bool = False,
        attn_norm_mode: NormMode = NormMode.RMS_NORM,
        post_norm_mode: NormMode = NormMode.RMS_NORM,
    ) -> None:
        super().__init__()
        self.cfg = cfg
        self.layer_idx = layer_idx
        self.is_full_attn = force_full_attention or cfg.is_full_attention(layer_idx)

        self.attn_norm = TaperNorm(
            cfg.hidden_size,
            eps=cfg.rms_norm_eps,
            is_anchor=attn_norm_is_anchor,
            mode=attn_norm_mode,
        )
        if self.is_full_attn:
            self.attn_mixer: Optional[FullAttnOrBpMaxMixer] = FullAttnOrBpMaxMixer(
                cfg, layer_idx, mode=attn_mode_override
            )
            self.gdn_mixer: Optional[GdnOrPowerRetentionMixer] = None
        else:
            self.attn_mixer = None
            self.gdn_mixer = GdnOrPowerRetentionMixer(cfg, layer_idx)

        self.post_attention_norm = TaperNorm(
            cfg.hidden_size,
            eps=cfg.rms_norm_eps,
            is_anchor=post_norm_is_anchor,
            mode=post_norm_mode,
        )
        self.ffn = BonsaiFfn(cfg, ffn_mode=ffn_mode_override)

    def fold_tapernorms_and_bilinear(self, absorb_dyadic_into_ptq1: bool = True) -> None:
        if not self.attn_norm.is_anchor and self.attn_norm.mode == NormMode.RMS_NORM:
            if self.is_full_attn and self.attn_mixer is not None:
                self.attn_norm.fold_to_identity_scale(
                    [self.attn_mixer.attn_q, self.attn_mixer.attn_k, self.attn_mixer.attn_v],
                    absorb_dyadic_into_ptq1=absorb_dyadic_into_ptq1,
                )
            elif self.gdn_mixer is not None:
                dense_c = (
                    [self.gdn_mixer.ssm_alpha, self.gdn_mixer.ssm_beta]
                    if self.gdn_mixer.mode == GdnMixerMode.GDN
                    else []
                )
                self.attn_norm.fold_to_identity_scale(
                    [self.gdn_mixer.qkv_proj, self.gdn_mixer.gate_proj],
                    dense_consumers=dense_c,
                    absorb_dyadic_into_ptq1=absorb_dyadic_into_ptq1,
                )
        # Fold Swish_beta=0 -> BilinearGLU (single 0.5 absorption) BEFORE folding `post_attention_norm`
        # so `post_attention_norm.fold_to_identity_scale` inspects the post-0.5 FP16 group scales and
        # NEVER applies a second 0.5 shift that pushes FFN scales into FP16 subnormals (< 2^-14)!
        if float(self.ffn.swish_beta.item()) <= 1e-7:
            self.ffn.fold_swish_beta_to_bilinear(post_attention_norm=self.post_attention_norm)
        if not self.post_attention_norm.is_anchor and self.post_attention_norm.mode == NormMode.RMS_NORM:
            self.post_attention_norm.fold_to_identity_scale(
                [self.ffn.ffn_gate, self.ffn.ffn_up],
                absorb_dyadic_into_ptq1=absorb_dyadic_into_ptq1,
            )

    def forward(
        self,
        x: torch.Tensor,
        pos0: int = 0,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        xn1 = self.attn_norm(x)
        if self.is_full_attn and self.attn_mixer is not None:
            attn_out, _ = self.attn_mixer(xn1, kv_cache=None, pos0=pos0, doc_ids=doc_ids)
        elif self.gdn_mixer is not None:
            attn_out = self.gdn_mixer(xn1, doc_ids=doc_ids)
        else:
            raise RuntimeError("Invalid decoder layer mixer configuration")
        h1 = x + attn_out
        xn2 = self.post_attention_norm(h1)
        dn = self.ffn(xn2)
        return h1 + dn

    def forward_stateful(
        self,
        x: torch.Tensor,
        layer_state: Any,
        pos0: int = 0,
        save_step_snapshots: bool = False,
    ) -> Tuple[torch.Tensor, Any, Optional[Any]]:
        """Incremental stateful block execution maintaining KV / GDN / ChunkedPowerRetention caches."""
        xn1 = self.attn_norm(x)
        snap: Optional[Any] = None
        if self.is_full_attn and self.attn_mixer is not None:
            if save_step_snapshots:
                prev_len = layer_state[0].shape[1] if layer_state is not None else 0
                snap = {"kind": "attn", "orig_len": prev_len}
            attn_out, new_state = self.attn_mixer(xn1, kv_cache=layer_state, pos0=pos0)
        elif self.gdn_mixer is not None:
            if self.gdn_mixer.mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
                attn_out, new_state, snap = self.gdn_mixer._forward_chunked_stateful_impl(
                    xn1, state=layer_state, save_step_snapshots=save_step_snapshots
                )
            else:
                attn_out, new_state, gdn_snaps = self.gdn_mixer.forward_stock_gdn_stateful(
                    xn1, state=layer_state, save_step_snapshots=save_step_snapshots
                )
                if save_step_snapshots:
                    snap = {"kind": "stock_gdn", "step_states": gdn_snaps}
        else:
            raise RuntimeError("Invalid decoder layer mixer configuration")
        h1 = x + attn_out
        xn2 = self.post_attention_norm(h1)
        dn = self.ffn(xn2)
        return h1 + dn, new_state, snap


# ---------------------------------------------------------------------------
# `blk.{num_layers}` Multi-Token Prediction (MTP) Draft Head (`mtp.rs` mirror)
# ---------------------------------------------------------------------------


class BonsaiMtpHead(nn.Module):
    """1-layer Multi-Token Prediction speculative draft head (`eh_proj: 2D -> D` + `blk.{num_layers}`)."""

    def __init__(self, cfg: BonsaiAlgebraicConfig, mtp_cfg: MtpHeadConfig) -> None:
        super().__init__()
        self.cfg = cfg
        self.mtp_cfg = mtp_cfg
        d = cfg.hidden_size
        hb = mtp_cfg.hadamard_block
        signs_2d = cfg.hadamard.signs_for_width(2 * d)

        self.enorm = TaperNorm(d, eps=cfg.rms_norm_eps, is_anchor=True, mode=NormMode.RMS_NORM)
        self.hnorm = TaperNorm(d, eps=cfg.rms_norm_eps, is_anchor=True, mode=NormMode.RMS_NORM)
        self.eh_proj = HadamardTernaryLinear(2 * d, d, hb, signs=signs_2d, group_size=cfg.group_size)
        self.block = BonsaiDecoderLayer(
            cfg,
            layer_idx=mtp_cfg.layer_index,
            force_full_attention=True,
            attn_mode_override=mtp_cfg.attn_mode,
            ffn_mode_override=mtp_cfg.ffn_mode,
            attn_norm_is_anchor=True,
            post_norm_is_anchor=True,
            attn_norm_mode=NormMode.RMS_NORM,
            post_norm_mode=NormMode.RMS_NORM,
        )
        if mtp_cfg.bpmax_rd is not None and self.block.attn_mixer is not None:
            with torch.no_grad():
                self.block.attn_mixer.bpmax_rd.copy_(
                    torch.tensor(mtp_cfg.bpmax_rd, dtype=torch.float32)
                )
        self.shared_head_norm = TaperNorm(d, eps=cfg.rms_norm_eps, is_anchor=True, mode=NormMode.RMS_NORM)
        self.prepare_ddp_trainable_params(trainable=True)

    def prepare_ddp_trainable_params(self, trainable: bool = True) -> List[nn.Parameter]:
        """Configure exact active `requires_grad` flags for MTP head (freezes unused `gamma_tilde` on all 5 anchor TaperNorms)."""
        for p in self.parameters():
            p.requires_grad_(trainable)
        for nm in (
            self.enorm,
            self.hnorm,
            self.block.attn_norm,
            self.block.post_attention_norm,
            self.shared_head_norm,
        ):
            nm.sync_ddp_requires_grad(trainable=trainable)
        return [p for p in self.parameters() if p.requires_grad]

    def forward(
        self,
        embed_next: torch.Tensor,
        hidden_prev: torch.Tensor,
        lm_head_fn,
        pos0: int = 0,
        kv_cache: Optional[Tuple[torch.Tensor, torch.Tensor]] = None,
        return_kv: bool = False,
        doc_ids: Optional[torch.Tensor] = None,
    ):
        """Given `embed_next` (`e_{t+1}`, `[B, T', D]`) and `hidden_prev` (`h_t`, `[B, T', D]`), predict `logits_{t+2}`.

        When `kv_cache is not None` or `return_kv=True`, maintains stateful `mtp_kv` at exact `pos0` and returns
        `(mtp_hidden, logits, new_kv)` matching Rust `AlgebraicBonsaiModel::forward_mtp`.
        """
        en = self.enorm(embed_next)
        hn = self.hnorm(hidden_prev)
        eh_in = torch.cat([en, hn], dim=-1)
        fused = self.eh_proj(eh_in)
        if kv_cache is not None or return_kv:
            mtp_hidden, new_kv, _ = self.block.forward_stateful(fused, kv_cache, pos0=pos0)
            normed = self.shared_head_norm(mtp_hidden)
            logits = lm_head_fn(normed)
            return mtp_hidden, logits, new_kv
        mtp_hidden = self.block(fused, pos0=pos0, doc_ids=doc_ids)
        normed = self.shared_head_norm(mtp_hidden)
        logits = lm_head_fn(normed)
        return mtp_hidden, logits

    def forward_stateful(
        self,
        embed_next: torch.Tensor,
        hidden_prev: torch.Tensor,
        lm_head_fn,
        kv_cache: Optional[Tuple[torch.Tensor, torch.Tensor]] = None,
        pos0: int = 0,
    ) -> Tuple[torch.Tensor, torch.Tensor, Tuple[torch.Tensor, torch.Tensor]]:
        """Explicit stateful MTP forward matching Rust `AlgebraicBonsaiModel::forward_mtp(&mut mtp_kv, ...)`."""
        return self.forward(embed_next, hidden_prev, lm_head_fn, pos0=pos0, kv_cache=kv_cache, return_kv=True)


# ---------------------------------------------------------------------------
# Complete `BonsaiAlgebraicModel` (Trunk + Tied/Untied Embeddings + MTP Head)
# ---------------------------------------------------------------------------


@dataclass
class ForwardOutput:
    logits: torch.Tensor  # [B, T, V]
    hidden: torch.Tensor  # [B, T, D] (pre-output_norm final trunk residual)
    anchor_hiddens: Dict[int, torch.Tensor]  # layer_idx -> [B, T, D]
    radial_loss: torch.Tensor  # scalar radial scale-anchor loss


class BonsaiAlgebraicModel(nn.Module):
    """Full PyTorch QAT + inference model for Ternary-Bonsai-2.5 (`tiny_test`, `2B`, `27B`) across Stages 0-3."""

    def __init__(self, cfg: BonsaiAlgebraicConfig, qat_enabled: bool = True) -> None:
        super().__init__()
        cfg.validate()
        self.cfg = copy.deepcopy(cfg)
        self.qat_enabled = qat_enabled
        self.gradient_checkpointing: bool = False

        d = self.cfg.hidden_size
        v = self.cfg.vocab_size
        hb = self.cfg.hadamard_block
        signs_d = self.cfg.hadamard.signs_for_width(d)

        self.token_embd_inverse_rotated: bool = self.cfg.hadamard.is_inverse_rotated("token_embd.weight")
        # Embedding / tied LM head stored in GGUF domain (`[V, D]`)
        self.token_embd = HadamardTernaryLinear(
            d,
            v,
            hb,
            signs=signs_d,
            group_size=self.cfg.group_size,
            rotated=self.token_embd_inverse_rotated or self.cfg.tie_word_embeddings,
            qat_enabled=qat_enabled,
        )
        self.lm_head: Optional[HadamardTernaryLinear] = (
            None
            if self.cfg.tie_word_embeddings
            else HadamardTernaryLinear(
                d, v, hb, signs=signs_d, group_size=self.cfg.group_size, rotated=True, qat_enabled=qat_enabled
            )
        )

        alg = self.cfg.algebraic
        anchor_set = set(alg.anchor_barriers)
        self.layers = nn.ModuleList()
        for l in range(self.cfg.num_layers):
            a_mode = alg.attn_norm_modes[l] if l < len(alg.attn_norm_modes) else NormMode.RMS_NORM
            p_mode = alg.post_norm_modes[l] if l < len(alg.post_norm_modes) else NormMode.RMS_NORM
            is_post_anchor = (
                (alg.norm_policy == NormPolicyKind.PERIODIC_ANCHORS and l in anchor_set)
                or (alg.norm_policy == NormPolicyKind.ALL_RMSNORM and p_mode == NormMode.RMS_NORM)
            )
            is_attn_anchor = (
                alg.norm_policy == NormPolicyKind.ALL_RMSNORM and a_mode == NormMode.RMS_NORM
            )
            layer = BonsaiDecoderLayer(
                self.cfg,
                l,
                attn_norm_is_anchor=is_attn_anchor,
                post_norm_is_anchor=is_post_anchor,
                attn_norm_mode=a_mode,
                post_norm_mode=p_mode,
            )
            if layer.is_full_attn and layer.attn_mixer is not None:
                slot = self.cfg.full_attn_slot(l)
                nh = self.cfg.num_attention_heads
                if len(alg.bpmax_rd) >= (slot + 1) * nh:
                    with torch.no_grad():
                        layer.attn_mixer.bpmax_rd.copy_(
                            torch.tensor(alg.bpmax_rd[slot * nh : (slot + 1) * nh], dtype=torch.float32)
                        )
            self.layers.append(layer)

        self.output_norm = TaperNorm(d, eps=self.cfg.rms_norm_eps, is_anchor=True, mode=NormMode.RMS_NORM)
        self.mtp: Optional[BonsaiMtpHead] = (
            BonsaiMtpHead(self.cfg, self.cfg.mtp) if self.cfg.mtp is not None else None
        )

        # Radial scale-anchor target RMS buffers (`arXiv:2602.10408` Eq. 5) for anchor layers
        self.anchor_layers: List[int] = sorted(
            set(alg.anchor_barriers if alg.anchor_barriers else AlgebraicProfile.default_anchor_barriers(self.cfg.num_layers))
        )
        self.register_buffer(
            "radial_targets",
            torch.ones(len(self.anchor_layers), dtype=torch.float32),
        )
        self.radial_targets_calibrated: bool = False
        self.raw_tokenizer_kvs: List[Tuple[str, bytes]] = []

        self.set_qat_enabled(qat_enabled)

    def set_qat_enabled(self, enabled: bool) -> None:
        self.qat_enabled = enabled
        for mod in self.modules():
            if isinstance(mod, HadamardTernaryLinear):
                mod.qat_enabled = enabled

    def prepare_ddp_trainable_params(self, stage: str) -> List[nn.Parameter]:
        """Set exact `requires_grad` flags before wrapping in `DDP(..., find_unused_parameters=False)` so zero
        parameters with `requires_grad=True` ever complete `.backward()` with `grad=None` across Stages 1, 2, and 3!
        """
        if stage == "mtp-head":
            for p in self.parameters():
                p.requires_grad_(False)
            if self.mtp is None:
                raise RuntimeError("Stage 3 requires an attached MTP head")
            return self.mtp.prepare_ddp_trainable_params(trainable=True)

        # Stages 1 (`tapernorm-bilinear`) and 2 (`algebraic3`) train the trunk + embeddings + output_norm
        for p in self.parameters():
            p.requires_grad_(True)
        # Freeze MTP head (if already attached on checkpoint) during trunk stages
        if self.mtp is not None:
            self.mtp.prepare_ddp_trainable_params(trainable=False)
        # Anchor `output_norm` never uses `gamma_tilde`
        self.output_norm.sync_ddp_requires_grad(trainable=True)

        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            layer.attn_norm.sync_ddp_requires_grad(trainable=True)
            layer.post_attention_norm.sync_ddp_requires_grad(trainable=True)
            if layer.gdn_mixer is not None and layer.gdn_mixer.mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
                # Replaced stock-GDN parameters are unused in `CHUNKED_POWER_RETENTION_P2`
                layer.gdn_mixer.ssm_conv1d.requires_grad_(False)
                layer.gdn_mixer.ssm_alpha.requires_grad_(False)
                layer.gdn_mixer.ssm_beta.requires_grad_(False)

        return [p for p in self.parameters() if p.requires_grad]

    def configure_stage1_tapernorm_bilinear(
        self,
        anchor_barriers: Optional[Sequence[int]] = None,
        anchor_cadence: Optional[int] = None,
    ) -> Tuple[int, int]:
        """Configure Stage 1 (`--stage tapernorm-bilinear`):
        Tapers internal norms `g: 1 -> 0` while keeping periodic 0-homogeneous RMSNorm barriers
        (cadence 8 -> `[7, 15, 23]` 3-anchor / 45 of 48 folded, or cadence 4 -> `[3, 7, 11, 15, 19, 23]` 6-anchor / 42 of 48 folded on 24L 2B).
        Returns `(num_tapered_norms, num_kept_internal_barriers)`.
        """
        cad = anchor_cadence if anchor_cadence is not None else self.cfg.anchor_cadence
        anchors = sorted(
            set(
                anchor_barriers
                if anchor_barriers is not None
                else AlgebraicProfile.default_anchor_barriers(self.cfg.num_layers, anchor_cadence=cad)
            )
        )
        self.anchor_layers = anchors
        self.cfg.anchor_cadence = cad
        self.cfg.algebraic.anchor_cadence = cad
        self.cfg.algebraic.stage = "tapernorm-bilinear"
        self.cfg.algebraic.norm_policy = NormPolicyKind.PERIODIC_ANCHORS
        self.cfg.algebraic.anchor_barriers = list(anchors)
        self.radial_targets = torch.ones(
            len(self.anchor_layers), dtype=torch.float32, device=self.output_norm.gamma.device
        )

        anchor_set = set(anchors)
        tapered = 0
        kept = 0
        for l, layer in enumerate(self.layers):
            assert isinstance(layer, BonsaiDecoderLayer)
            layer.attn_norm.is_anchor = False
            layer.attn_norm.set_gate(1.0)
            layer.attn_norm.sync_ddp_requires_grad(trainable=True)
            tapered += 1
            if l in anchor_set:
                layer.post_attention_norm.is_anchor = True
                layer.post_attention_norm.set_gate(1.0)
                layer.post_attention_norm.sync_ddp_requires_grad(trainable=True)
                kept += 1
            else:
                layer.post_attention_norm.is_anchor = False
                layer.post_attention_norm.set_gate(1.0)
                layer.post_attention_norm.sync_ddp_requires_grad(trainable=True)
                tapered += 1
        return tapered, kept

    def calibrate_stage1(self, calib_token_batches: Sequence[torch.Tensor]) -> Dict[str, float]:
        """Calibrate `c_star` (Eq. 4) on all tapered `TaperNorm`s and `s_tgt` (Eq. 5) at periodic barrier layers."""
        was_training = self.training
        self.eval()
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            layer.attn_norm.begin_calibration()
            layer.post_attention_norm.begin_calibration()

        rad_sums = torch.zeros(len(self.anchor_layers), dtype=torch.float64)
        rad_counts = 0

        with torch.no_grad():
            for batch in calib_token_batches:
                ids = batch.input_ids if hasattr(batch, "input_ids") else batch
                d_ids = batch.doc_ids if hasattr(batch, "doc_ids") else None
                out = self.forward(ids, compute_radial_loss=False, doc_ids=d_ids)
                for idx, al in enumerate(self.anchor_layers):
                    if al in out.anchor_hiddens:
                        h = out.anchor_hiddens[al].float()
                        r = torch.sqrt(h.pow(2).mean(dim=-1) + self.cfg.rms_norm_eps)
                        rad_sums[idx] += float(r.double().mean().item())
                rad_counts += 1

        c_stars: List[float] = []
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            if not layer.attn_norm.is_anchor:
                c_stars.append(layer.attn_norm.finalize_calibration())
            else:
                layer.attn_norm.calibrating = False
            if not layer.post_attention_norm.is_anchor:
                c_stars.append(layer.post_attention_norm.finalize_calibration())
            else:
                layer.post_attention_norm.calibrating = False

        if rad_counts > 0:
            with torch.no_grad():
                self.radial_targets.copy_(
                    (rad_sums / float(rad_counts)).to(
                        dtype=torch.float32, device=self.radial_targets.device
                    )
                )
            self.radial_targets_calibrated = True

        if was_training:
            self.train()
        return {
            "mean_c_star": float(np.mean(c_stars)) if c_stars else 1.0,
            "mean_s_tgt": float(self.radial_targets.mean().item()),
            "tapered_norms": len(c_stars),
        }

    def set_stage1_schedule(self, taper_g: float, swish_beta: float) -> None:
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            layer.attn_norm.set_gate(taper_g)
            layer.post_attention_norm.set_gate(taper_g)
            layer.ffn.set_swish_beta(swish_beta)

    def fold_stage1_for_export(self, absorb_dyadic_into_ptq1: bool = True) -> None:
        """Fold all tapered `TaperNorm` (`g=0`) and `Swish_beta` (`beta=0`) layers in-place and update `cfg.algebraic`."""
        attn_modes: List[NormMode] = []
        post_modes: List[NormMode] = []
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            layer.fold_tapernorms_and_bilinear(absorb_dyadic_into_ptq1=absorb_dyadic_into_ptq1)
            attn_modes.append(layer.attn_norm.mode)
            post_modes.append(layer.post_attention_norm.mode)
        self.cfg.algebraic.attn_norm_modes = attn_modes
        self.cfg.algebraic.post_norm_modes = post_modes
        self.cfg.algebraic.ffn_mode = FfnMode.BILINEAR_GLU
        self.cfg.algebraic.norm_policy = NormPolicyKind.PERIODIC_ANCHORS
        self.cfg.algebraic.anchor_barriers = list(self.anchor_layers)

    def calibrate_and_convert_stage2_algebraic3(
        self,
        calib_token_batches: Sequence[torch.Tensor],
        chunk_size: int = 32,
        bpmax_shift_c: float = 4.0,
    ) -> Dict[str, float]:
        """Run `Taylor-Calibrate` + `BPMax` batch-max calibration and switch trunk to `Algebraic3`."""
        was_training = self.training
        self.eval()
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            if layer.gdn_mixer is not None and layer.gdn_mixer.mode == GdnMixerMode.GDN:
                layer.gdn_mixer.begin_taylor_calibration()
            if layer.attn_mixer is not None and layer.attn_mixer.mode == AttnMixerMode.SOFTMAX_GQA:
                layer.attn_mixer.begin_bpmax_calibration()

        with torch.no_grad():
            for batch in calib_token_batches:
                ids = batch.input_ids if hasattr(batch, "input_ids") else batch
                d_ids = batch.doc_ids if hasattr(batch, "doc_ids") else None
                _ = self.forward(ids, compute_radial_loss=False, doc_ids=d_ids)

        gammas: List[float] = []
        all_rd: List[float] = []
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            if layer.gdn_mixer is not None:
                if layer.gdn_mixer.mode == GdnMixerMode.GDN:
                    stats = layer.gdn_mixer.finalize_taylor_calibration(chunk_size=chunk_size)
                    gammas.append(stats["mean_gamma"])
                else:
                    gammas.append(float(torch.exp(layer.gdn_mixer.ssm_a.detach()).mean().item()))
            if layer.attn_mixer is not None:
                if layer.attn_mixer.mode == AttnMixerMode.SOFTMAX_GQA:
                    rds = layer.attn_mixer.finalize_bpmax_calibration(shift_c=bpmax_shift_c)
                    all_rd.extend(rds)
                else:
                    all_rd.extend(float(x) for x in layer.attn_mixer.bpmax_rd.detach().cpu().tolist())

        self.cfg.algebraic.stage = "algebraic3"
        self.cfg.algebraic.gdn_mixer_mode = GdnMixerMode.CHUNKED_POWER_RETENTION_P2
        self.cfg.algebraic.attn_mixer_mode = AttnMixerMode.BPMAX_P4
        self.cfg.algebraic.chunk_size = chunk_size
        self.cfg.algebraic.bpmax_shift_c = bpmax_shift_c
        self.cfg.algebraic.bpmax_rd = all_rd

        if was_training:
            self.train()
        return {
            "mean_gdn_gamma": float(np.mean(gammas)) if gammas else 0.0,
            "mean_bpmax_rd": float(np.mean(all_rd)) if all_rd else 0.0,
        }

    def all_reduce_bpmax_rd_max(self) -> None:
        """Synchronize running-max `bpmax_rd` buffers across DDP ranks via `ReduceOp.MAX`."""
        if not (dist.is_available() and dist.is_initialized()):
            return
        with torch.no_grad():
            for layer in self.layers:
                assert isinstance(layer, BonsaiDecoderLayer)
                if layer.attn_mixer is not None and layer.attn_mixer.mode == AttnMixerMode.BPMAX_P4:
                    dist.all_reduce(layer.attn_mixer.bpmax_rd, op=dist.ReduceOp.MAX)
            if (
                self.mtp is not None
                and self.mtp.block.attn_mixer is not None
                and self.mtp.block.attn_mixer.mode == AttnMixerMode.BPMAX_P4
            ):
                dist.all_reduce(self.mtp.block.attn_mixer.bpmax_rd, op=dist.ReduceOp.MAX)

    def sync_bpmax_rd_to_config(self) -> None:
        self.all_reduce_bpmax_rd_max()
        all_rd: List[float] = []
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            if layer.attn_mixer is not None:
                layer.attn_mixer.update_bpmax_rd_running = False
                all_rd.extend(float(x) for x in layer.attn_mixer.bpmax_rd.detach().cpu().tolist())
        self.cfg.algebraic.bpmax_rd = all_rd
        if self.mtp is not None and self.cfg.mtp is not None and self.mtp.block.attn_mixer is not None:
            self.mtp.block.attn_mixer.update_bpmax_rd_running = False
            self.cfg.mtp.attn_mode = self.mtp.block.attn_mixer.mode
            self.cfg.mtp.ffn_mode = self.mtp.block.ffn.ffn_mode
            if self.mtp.block.attn_mixer.mode == AttnMixerMode.BPMAX_P4:
                self.cfg.mtp.bpmax_rd = [
                    float(x) for x in self.mtp.block.attn_mixer.bpmax_rd.detach().cpu().tolist()
                ]

    def attach_or_init_stage3_mtp_head(self, algebraic_mtp: bool = True) -> BonsaiMtpHead:
        """Add & warm-initialize `blk.{num_layers}` (`blk.24` on 2B) 1-layer MTP draft head for Stage 3 training."""
        attn_mode = AttnMixerMode.BPMAX_P4 if algebraic_mtp else AttnMixerMode.SOFTMAX_GQA
        ffn_mode = FfnMode.BILINEAR_GLU if algebraic_mtp else FfnMode.SWIGLU
        if self.cfg.mtp is None:
            self.cfg.mtp = MtpHeadConfig(
                num_mtp_layers=1,
                layer_index=self.cfg.num_layers,
                eh_in_dim=2 * self.cfg.hidden_size,
                eh_out_dim=self.cfg.hidden_size,
                uses_full_attention=True,
                hadamard_block=self.cfg.hadamard_block,
                attn_mode=attn_mode,
                ffn_mode=ffn_mode,
            )
            # Ensure `2 * hidden_size` has explicit Hadamard signs registered
            two_d = 2 * self.cfg.hidden_size
            if two_d not in self.cfg.hadamard.sign_widths:
                s_d = self.cfg.hadamard.signs_for_width(self.cfg.hidden_size)
                self.cfg.hadamard.sign_widths.append(two_d)
                self.cfg.hadamard.sign_values.extend(s_d + s_d)

        if self.mtp is None:
            device = self.output_norm.gamma.device
            self.mtp = BonsaiMtpHead(self.cfg, self.cfg.mtp).to(device)
            # Warm-initialize from final full-attention trunk block + output_norm
            last_attn_idx = self.cfg.full_attention_layers[-1]
            src_layer = self.layers[last_attn_idx]
            assert isinstance(src_layer, BonsaiDecoderLayer)
            with torch.no_grad():
                self.mtp.shared_head_norm.gamma.copy_(self.output_norm.gamma)
                self.mtp.hnorm.gamma.copy_(self.output_norm.gamma)
                if src_layer.attn_mixer is not None and self.mtp.block.attn_mixer is not None:
                    self.mtp.block.attn_mixer.attn_q.weight.copy_(src_layer.attn_mixer.attn_q.weight)
                    self.mtp.block.attn_mixer.attn_k.weight.copy_(src_layer.attn_mixer.attn_k.weight)
                    self.mtp.block.attn_mixer.attn_v.weight.copy_(src_layer.attn_mixer.attn_v.weight)
                    self.mtp.block.attn_mixer.attn_output.weight.copy_(src_layer.attn_mixer.attn_output.weight)
                    self.mtp.block.attn_mixer.attn_q_norm.copy_(src_layer.attn_mixer.attn_q_norm)
                    self.mtp.block.attn_mixer.attn_k_norm.copy_(src_layer.attn_mixer.attn_k_norm)
                    self.mtp.block.attn_mixer.bpmax_rd.copy_(src_layer.attn_mixer.bpmax_rd)
                self.mtp.block.ffn.ffn_gate.weight.copy_(src_layer.ffn.ffn_gate.weight)
                self.mtp.block.ffn.ffn_up.weight.copy_(src_layer.ffn.ffn_up.weight)
                self.mtp.block.ffn.ffn_down.weight.copy_(src_layer.ffn.ffn_down.weight)
                if algebraic_mtp and self.cfg.mtp is not None and self.mtp.block.attn_mixer is not None:
                    self.cfg.mtp.bpmax_rd = [
                        float(x) for x in self.mtp.block.attn_mixer.bpmax_rd.detach().cpu().tolist()
                    ]

        self.cfg.algebraic.stage = "algebraic3-mtp"
        return self.mtp

    def embed_tokens(self, token_ids: torch.Tensor) -> torch.Tensor:
        """Look up token embeddings (using STE-quantized table when `qat_enabled`) and apply inverse FWHT if needed."""
        if self.qat_enabled:
            w_q, _, _ = ste_quantize_ternary_g128(self.token_embd.weight, self.cfg.group_size)
        else:
            w_q = self.token_embd.weight.float()
        rows = F.embedding(token_ids, w_q)
        if self.token_embd_inverse_rotated:
            rows = inverse_signed_fwht_torch(rows, self.token_embd.signs, self.cfg.hadamard_block)
        return rows

    def project_lm_head(self, normed_hidden: torch.Tensor) -> torch.Tensor:
        if self.lm_head is not None:
            return self.lm_head(normed_hidden)
        return self.token_embd(normed_hidden)

    def new_state(self, batch_size: int = 1, device: Optional[torch.device] = None) -> BonsaiModelState:
        """Allocate fresh incremental trunk + MTP KV caches matching Rust `AlgebraicBonsaiModel::new_state`."""
        dev = device if device is not None else self.output_norm.gamma.device
        layer_states: List[Any] = []
        for layer in self.layers:
            assert isinstance(layer, BonsaiDecoderLayer)
            if layer.is_full_attn:
                layer_states.append(None)
            elif layer.gdn_mixer is not None and layer.gdn_mixer.mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
                layer_states.append(
                    ChunkedPowerRetentionState.zeros(
                        batch_size,
                        self.cfg.linear_num_key_heads,
                        self.cfg.linear_num_value_heads,
                        self.cfg.linear_head_dim,
                        layer.gdn_mixer.chunk_size,
                        dev,
                    )
                )
            else:
                layer_states.append(
                    StockGdnStateTorch.zeros(
                        batch_size,
                        self.cfg.linear_num_value_heads,
                        self.cfg.linear_head_dim,
                        dev,
                    )
                )
        return BonsaiModelState(pos=0, layer_states=layer_states, mtp_kv=None)

    def forward_stateful(
        self,
        token_ids: torch.Tensor,
        state: BonsaiModelState,
        save_step_snapshots: bool = False,
    ) -> Tuple[ForwardOutput, Optional[List[Any]]]:
        """Incremental stateful forward updating `state` in-place (mirrors Rust `forward_tokens`)."""
        pos0 = state.pos
        t_len = token_ids.shape[1]
        x = self.embed_tokens(token_ids)
        anchor_set = set(self.anchor_layers)
        anchor_hiddens: Dict[int, torch.Tensor] = {}
        snaps: Optional[List[Any]] = [] if save_step_snapshots else None

        for l, layer in enumerate(self.layers):
            assert isinstance(layer, BonsaiDecoderLayer)
            x, new_st, snap = layer.forward_stateful(
                x, state.layer_states[l], pos0=pos0, save_step_snapshots=save_step_snapshots
            )
            state.layer_states[l] = new_st
            if snaps is not None:
                snaps.append(snap)
            if l in anchor_set:
                anchor_hiddens[l] = x

        state.pos += t_len
        normed = self.output_norm(x)
        logits = self.project_lm_head(normed)
        out = ForwardOutput(
            logits=logits,
            hidden=x,
            anchor_hiddens=anchor_hiddens,
            radial_loss=torch.zeros((), dtype=torch.float32, device=x.device),
        )
        return out, snaps

    @staticmethod
    def rollback_state_from_snapshots(
        state: BonsaiModelState,
        snaps: List[Any],
        pos_before: int,
        keep_count: int,
    ) -> None:
        """Roll back `state` after an `M`-token speculative verify pass to exactly `keep_count` (`1 <= keep_count <= M`) accepted tokens."""
        assert keep_count >= 1
        state.pos = pos_before + keep_count
        for l, snap in enumerate(snaps):
            kind = snap["kind"]
            if kind == "attn":
                k_c, v_c = state.layer_states[l]
                keep_len = snap["orig_len"] + keep_count
                state.layer_states[l] = (k_c[:, :keep_len].contiguous(), v_c[:, :keep_len].contiguous())
            elif kind == "power_retention":
                if snap["had_flush"]:
                    state.layer_states[l] = snap["step_states"][keep_count - 1].clone()
                else:
                    pr: ChunkedPowerRetentionState = state.layer_states[l]
                    target_buf = snap["orig_k_len"] + keep_count
                    del pr.k_buf[target_buf:]
                    del pr.v_buf[target_buf:]
                    pr.tokens_seen = snap["orig_tokens_seen"] + keep_count
                    pr.flushes = snap["orig_flushes"]
            elif kind == "stock_gdn":
                state.layer_states[l] = snap["step_states"][keep_count - 1].clone()
            else:
                raise ValueError(f"Unknown rollback snapshot kind: {kind!r}")

    def forward_mtp_stateful(
        self,
        next_token_ids: torch.Tensor,
        hidden_prev: torch.Tensor,
        mtp_kv: Optional[Tuple[torch.Tensor, torch.Tensor]],
        pos0: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, Tuple[torch.Tensor, torch.Tensor]]:
        """Stateful incremental MTP forward matching Rust `AlgebraicBonsaiModel::forward_mtp(&mut mtp_kv, ...)`."""
        if self.mtp is None:
            raise RuntimeError("Model has no MTP head attached")
        embed_next = self.embed_tokens(next_token_ids)
        return self.mtp.forward_stateful(embed_next, hidden_prev, self.project_lm_head, kv_cache=mtp_kv, pos0=pos0)

    def forward(
        self,
        token_ids: torch.Tensor,
        pos0: int = 0,
        compute_radial_loss: bool = True,
        doc_ids: Optional[torch.Tensor] = None,
        eos_token_id: Optional[int] = None,
    ) -> ForwardOutput:
        if doc_ids is None and eos_token_id is not None:
            doc_ids = compute_doc_ids_from_eos(token_ids, eos_token_id)
        x = self.embed_tokens(token_ids)
        anchor_set = set(self.anchor_layers)
        anchor_hiddens: Dict[int, torch.Tensor] = {}

        for l, layer in enumerate(self.layers):
            if self.gradient_checkpointing and self.training:
                x = grad_checkpoint(layer, x, pos0, doc_ids, use_reentrant=False)
            else:
                x = layer(x, pos0=pos0, doc_ids=doc_ids)
            if l in anchor_set:
                anchor_hiddens[l] = x

        rad_loss = torch.zeros((), dtype=torch.float32, device=x.device)
        if compute_radial_loss and anchor_hiddens:
            terms: List[torch.Tensor] = []
            for idx, al in enumerate(self.anchor_layers):
                if al in anchor_hiddens:
                    h = anchor_hiddens[al].float()
                    r = torch.sqrt(h.pow(2).mean(dim=-1) + self.cfg.rms_norm_eps)
                    tgt = self.radial_targets[idx]
                    terms.append((r - tgt).pow(2).mean())
            if terms:
                rad_loss = torch.stack(terms).mean()

        normed = self.output_norm(x)
        logits = self.project_lm_head(normed)
        return ForwardOutput(
            logits=logits,
            hidden=x,
            anchor_hiddens=anchor_hiddens,
            radial_loss=rad_loss,
        )

    def forward_mtp(
        self,
        token_ids: torch.Tensor,
        trunk_hidden: Optional[torch.Tensor] = None,
        doc_ids: Optional[torch.Tensor] = None,
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        """Evaluate `blk.{L}` MTP head predicting `token_{t+2}` from `trunk_hidden[:, :-1]` and `embed(token_ids[:, 1:])`."""
        if self.mtp is None:
            raise RuntimeError("Model has no MTP head attached")
        if trunk_hidden is None:
            with torch.no_grad():
                trunk_hidden = self.forward(token_ids, compute_radial_loss=False, doc_ids=doc_ids).hidden
        if token_ids.shape[1] < 2:
            raise ValueError("MTP forward requires sequence length >= 2")
        embed_next = self.embed_tokens(token_ids[:, 1:])
        hidden_prev = trunk_hidden[:, :-1, :]
        mtp_doc_ids = doc_ids[:, :-1] if doc_ids is not None else None
        return self.mtp(embed_next, hidden_prev, self.project_lm_head, pos0=0, doc_ids=mtp_doc_ids)

    @classmethod
    def from_checkpoint(cls, ckpt: BonsaiCheckpointData, qat_enabled: bool = True) -> "BonsaiAlgebraicModel":
        model = cls(ckpt.config, qat_enabled=qat_enabled)
        cfg = model.cfg

        with torch.no_grad():
            if ckpt.token_embd_ptq1 is not None:
                model.token_embd.load_ptq1(ckpt.token_embd_ptq1)
            elif ckpt.token_embd_float is not None:
                model.token_embd.weight.copy_(torch.from_numpy(ckpt.token_embd_float))

            model.output_norm.load_weight(ckpt.float_tensors["output_norm.weight"], mode=NormMode.RMS_NORM)
            if not cfg.tie_word_embeddings and model.lm_head is not None:
                if "output.weight" in ckpt.ptq1_tensors:
                    model.lm_head.load_ptq1(ckpt.ptq1_tensors["output.weight"])
                elif "output.weight" in ckpt.float_tensors:
                    model.lm_head.weight.copy_(torch.from_numpy(ckpt.float_tensors["output.weight"]))

            for l, layer in enumerate(model.layers):
                assert isinstance(layer, BonsaiDecoderLayer)
                a_mode = (
                    cfg.algebraic.attn_norm_modes[l]
                    if l < len(cfg.algebraic.attn_norm_modes)
                    else NormMode.RMS_NORM
                )
                p_mode = (
                    cfg.algebraic.post_norm_modes[l]
                    if l < len(cfg.algebraic.post_norm_modes)
                    else NormMode.RMS_NORM
                )
                layer.attn_norm.load_weight(ckpt.float_tensors[f"blk.{l}.attn_norm.weight"], mode=a_mode)
                layer.post_attention_norm.load_weight(
                    ckpt.float_tensors[f"blk.{l}.post_attention_norm.weight"], mode=p_mode
                )
                layer.ffn.ffn_gate.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.ffn_gate.weight"])
                layer.ffn.ffn_up.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.ffn_up.weight"])
                layer.ffn.ffn_down.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.ffn_down.weight"])

                if layer.is_full_attn and layer.attn_mixer is not None:
                    am = layer.attn_mixer
                    am.attn_q.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_q.weight"])
                    am.attn_k.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_k.weight"])
                    am.attn_v.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_v.weight"])
                    am.attn_output.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_output.weight"])
                    am.attn_q_norm.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.attn_q_norm.weight"]))
                    am.attn_k_norm.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.attn_k_norm.weight"]))
                elif layer.gdn_mixer is not None:
                    gm = layer.gdn_mixer
                    gm.qkv_proj.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_qkv.weight"])
                    gm.gate_proj.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.attn_gate.weight"])
                    gm.ssm_out.load_ptq1(ckpt.ptq1_tensors[f"blk.{l}.ssm_out.weight"])
                    gm.ssm_conv1d.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_conv1d.weight"]))
                    gm.ssm_a.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_a"]))
                    gm.ssm_dt_bias.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_dt.bias"]))
                    gm.ssm_alpha.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_alpha.weight"]))
                    gm.ssm_beta.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_beta.weight"]))
                    gm.ssm_norm.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{l}.ssm_norm.weight"]))

            if cfg.mtp is not None and model.mtp is not None:
                b = cfg.mtp.layer_index
                model.mtp.enorm.load_weight(ckpt.float_tensors["mtp.enorm.weight"], mode=NormMode.RMS_NORM)
                model.mtp.hnorm.load_weight(ckpt.float_tensors["mtp.hnorm.weight"], mode=NormMode.RMS_NORM)
                model.mtp.shared_head_norm.load_weight(
                    ckpt.float_tensors["mtp.shared_head_norm.weight"], mode=NormMode.RMS_NORM
                )
                model.mtp.eh_proj.load_ptq1(ckpt.ptq1_tensors["mtp.eh_proj.weight"])
                mb = model.mtp.block
                mb.attn_norm.load_weight(ckpt.float_tensors[f"blk.{b}.attn_norm.weight"], mode=NormMode.RMS_NORM)
                mb.post_attention_norm.load_weight(
                    ckpt.float_tensors[f"blk.{b}.post_attention_norm.weight"], mode=NormMode.RMS_NORM
                )
                assert mb.attn_mixer is not None
                mb.attn_mixer.attn_q.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.attn_q.weight"])
                mb.attn_mixer.attn_k.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.attn_k.weight"])
                mb.attn_mixer.attn_v.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.attn_v.weight"])
                mb.attn_mixer.attn_output.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.attn_output.weight"])
                mb.attn_mixer.attn_q_norm.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{b}.attn_q_norm.weight"]))
                mb.attn_mixer.attn_k_norm.copy_(torch.from_numpy(ckpt.float_tensors[f"blk.{b}.attn_k_norm.weight"]))
                mb.ffn.ffn_gate.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.ffn_gate.weight"])
                mb.ffn.ffn_up.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.ffn_up.weight"])
                mb.ffn.ffn_down.load_ptq1(ckpt.ptq1_tensors[f"blk.{b}.ffn_down.weight"])

        model.raw_tokenizer_kvs = list(ckpt.raw_tokenizer_kvs)
        return model

    def to_checkpoint(self) -> BonsaiCheckpointData:
        """Export current QAT model weights + `prism.algebraic.*` metadata into `BonsaiCheckpointData`."""
        self.sync_bpmax_rd_to_config()
        cfg = copy.deepcopy(self.cfg)
        ptq1_tensors: Dict[str, TernaryTensorData] = {}
        float_tensors: Dict[str, np.ndarray] = {}

        with torch.no_grad():
            token_embd_ptq1 = self.token_embd.export_ptq1()
            float_tensors["output_norm.weight"] = self.output_norm.gamma.detach().cpu().numpy().astype(np.float32)
            if not cfg.tie_word_embeddings and self.lm_head is not None:
                ptq1_tensors["output.weight"] = self.lm_head.export_ptq1()

            for l, layer in enumerate(self.layers):
                assert isinstance(layer, BonsaiDecoderLayer)
                float_tensors[f"blk.{l}.attn_norm.weight"] = (
                    layer.attn_norm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                float_tensors[f"blk.{l}.post_attention_norm.weight"] = (
                    layer.post_attention_norm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                ptq1_tensors[f"blk.{l}.ffn_gate.weight"] = layer.ffn.ffn_gate.export_ptq1()
                ptq1_tensors[f"blk.{l}.ffn_up.weight"] = layer.ffn.ffn_up.export_ptq1()
                ptq1_tensors[f"blk.{l}.ffn_down.weight"] = layer.ffn.ffn_down.export_ptq1()

                if layer.is_full_attn and layer.attn_mixer is not None:
                    am = layer.attn_mixer
                    ptq1_tensors[f"blk.{l}.attn_q.weight"] = am.attn_q.export_ptq1()
                    ptq1_tensors[f"blk.{l}.attn_k.weight"] = am.attn_k.export_ptq1()
                    ptq1_tensors[f"blk.{l}.attn_v.weight"] = am.attn_v.export_ptq1()
                    ptq1_tensors[f"blk.{l}.attn_output.weight"] = am.attn_output.export_ptq1()
                    float_tensors[f"blk.{l}.attn_q_norm.weight"] = (
                        am.attn_q_norm.detach().cpu().numpy().astype(np.float32)
                    )
                    float_tensors[f"blk.{l}.attn_k_norm.weight"] = (
                        am.attn_k_norm.detach().cpu().numpy().astype(np.float32)
                    )
                elif layer.gdn_mixer is not None:
                    gm = layer.gdn_mixer
                    ptq1_tensors[f"blk.{l}.attn_qkv.weight"] = gm.qkv_proj.export_ptq1()
                    ptq1_tensors[f"blk.{l}.attn_gate.weight"] = gm.gate_proj.export_ptq1()
                    ptq1_tensors[f"blk.{l}.ssm_out.weight"] = gm.ssm_out.export_ptq1()
                    float_tensors[f"blk.{l}.ssm_conv1d.weight"] = (
                        gm.ssm_conv1d.detach().cpu().numpy().astype(np.float32)
                    )
                    ssm_a_val = (
                        gm.ssm_a.detach().clamp(min=-4.0, max=-1e-4)
                        if gm.mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2
                        else gm.ssm_a.detach()
                    )
                    float_tensors[f"blk.{l}.ssm_a"] = ssm_a_val.cpu().numpy().astype(np.float32)
                    float_tensors[f"blk.{l}.ssm_dt.bias"] = (
                        gm.ssm_dt_bias.detach().cpu().numpy().astype(np.float32)
                    )
                    float_tensors[f"blk.{l}.ssm_alpha.weight"] = (
                        gm.ssm_alpha.detach().cpu().numpy().astype(np.float32)
                    )
                    float_tensors[f"blk.{l}.ssm_beta.weight"] = (
                        gm.ssm_beta.detach().cpu().numpy().astype(np.float32)
                    )
                    float_tensors[f"blk.{l}.ssm_norm.weight"] = (
                        gm.ssm_norm.detach().cpu().numpy().astype(np.float32)
                    )

            if cfg.mtp is not None and self.mtp is not None:
                b = cfg.mtp.layer_index
                float_tensors["mtp.enorm.weight"] = (
                    self.mtp.enorm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                float_tensors["mtp.hnorm.weight"] = (
                    self.mtp.hnorm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                float_tensors["mtp.shared_head_norm.weight"] = (
                    self.mtp.shared_head_norm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                ptq1_tensors["mtp.eh_proj.weight"] = self.mtp.eh_proj.export_ptq1()
                mb = self.mtp.block
                float_tensors[f"blk.{b}.attn_norm.weight"] = (
                    mb.attn_norm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                float_tensors[f"blk.{b}.post_attention_norm.weight"] = (
                    mb.post_attention_norm.gamma.detach().cpu().numpy().astype(np.float32)
                )
                assert mb.attn_mixer is not None
                ptq1_tensors[f"blk.{b}.attn_q.weight"] = mb.attn_mixer.attn_q.export_ptq1()
                ptq1_tensors[f"blk.{b}.attn_k.weight"] = mb.attn_mixer.attn_k.export_ptq1()
                ptq1_tensors[f"blk.{b}.attn_v.weight"] = mb.attn_mixer.attn_v.export_ptq1()
                ptq1_tensors[f"blk.{b}.attn_output.weight"] = mb.attn_mixer.attn_output.export_ptq1()
                float_tensors[f"blk.{b}.attn_q_norm.weight"] = (
                    mb.attn_mixer.attn_q_norm.detach().cpu().numpy().astype(np.float32)
                )
                float_tensors[f"blk.{b}.attn_k_norm.weight"] = (
                    mb.attn_mixer.attn_k_norm.detach().cpu().numpy().astype(np.float32)
                )
                ptq1_tensors[f"blk.{b}.ffn_gate.weight"] = mb.ffn.ffn_gate.export_ptq1()
                ptq1_tensors[f"blk.{b}.ffn_up.weight"] = mb.ffn.ffn_up.export_ptq1()
                ptq1_tensors[f"blk.{b}.ffn_down.weight"] = mb.ffn.ffn_down.export_ptq1()

        return BonsaiCheckpointData(
            config=cfg,
            ptq1_tensors=ptq1_tensors,
            float_tensors=float_tensors,
            token_embd_ptq1=token_embd_ptq1,
            raw_tokenizer_kvs=list(self.raw_tokenizer_kvs),
        )
