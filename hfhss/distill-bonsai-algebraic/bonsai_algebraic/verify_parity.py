"""Bit/float parity verifier (`< 1e-5` max abs diff) between PyTorch QAT `BonsaiAlgebraicModel`, independent
NumPy FP64 reference interpreter, and Rust `bonsai-model` (`AlgebraicBonsaiModel`).
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union

import numpy as np
import torch

from .config import AttnMixerMode, FfnMode, GdnMixerMode, NormMode
from .gguf_io import (
    BonsaiCheckpointData,
    BonsaiGgufReader,
    TernaryTensorData,
    generate_synthetic_gguf,
)
from .hadamard import inverse_signed_fwht_numpy, signed_fwht_numpy
from .model import BonsaiAlgebraicModel


# ---------------------------------------------------------------------------
# Independent NumPy / FP64 Reference Mirror of Rust `bonsai-model`
# ---------------------------------------------------------------------------


def _rmsnorm_np(x: np.ndarray, w: np.ndarray, eps: float) -> np.ndarray:
    xf = x.astype(np.float64)
    inv = 1.0 / np.sqrt(np.mean(xf * xf, axis=-1, keepdims=True) + float(eps))
    return (xf * inv * w.astype(np.float64)).astype(np.float32)


def _apply_norm_np(x: np.ndarray, w: np.ndarray, eps: float, mode: NormMode) -> np.ndarray:
    if mode == NormMode.IDENTITY:
        return x.astype(np.float32)
    if mode == NormMode.IDENTITY_SCALE:
        return (x.astype(np.float64) * w.astype(np.float64)).astype(np.float32)
    return _rmsnorm_np(x, w, eps)


def _silu_np(x: np.ndarray) -> np.ndarray:
    xf = x.astype(np.float64)
    return (xf / (1.0 + np.exp(-xf))).astype(np.float32)


def _sigmoid_np(x: np.ndarray) -> np.ndarray:
    xf = x.astype(np.float64)
    return (1.0 / (1.0 + np.exp(-xf))).astype(np.float32)


def _softplus_np(x: np.ndarray) -> np.ndarray:
    xf = x.astype(np.float64)
    return np.where(xf > 20.0, xf, np.log1p(np.exp(np.minimum(xf, 20.0)))).astype(np.float32)


def _ptq1_matmul_np(
    x: np.ndarray,
    td: TernaryTensorData,
    signs: Optional[Sequence[int]],
    hadamard_block: int,
    rotated: bool = True,
) -> np.ndarray:
    xr = (
        signed_fwht_numpy(x, np.asarray(signs, dtype=np.float32) if signs is not None else None, hadamard_block)
        if rotated
        else np.asarray(x, dtype=np.float32)
    )
    w = td.dequantize_f32().astype(np.float64)
    return (np.asarray(xr, dtype=np.float64) @ w.T).astype(np.float32)


def _partial_rope_np(x: np.ndarray, rotary_dim: int, rope_theta: float, pos0: int = 0) -> np.ndarray:
    # x: [T, H, D]
    if rotary_dim <= 0:
        return x
    out = x.astype(np.float64).copy()
    t_len = out.shape[0]
    half = rotary_dim // 2
    inv_freq = float(rope_theta) ** (-2.0 * np.arange(half, dtype=np.float64) / float(rotary_dim))
    for r in range(t_len):
        angles = float(pos0 + r) * inv_freq
        cs = np.cos(angles)[None, :]
        sn = np.sin(angles)[None, :]
        x1 = out[r, :, :half].copy()
        x2 = out[r, :, half:rotary_dim].copy()
        out[r, :, :half] = x1 * cs - x2 * sn
        out[r, :, half:rotary_dim] = x2 * cs + x1 * sn
    return out.astype(np.float32)


def _spow2_np(x: np.ndarray) -> np.ndarray:
    # x: [..., hd] -> [..., hd*(hd+1)//2]
    hd = x.shape[-1]
    ii, jj = np.triu_indices(hd)
    prod = x[..., ii] * x[..., jj]
    mult = np.where(ii != jj, math.sqrt(2.0), 1.0)
    return prod * mult


def reference_forward_numpy(
    ckpt: BonsaiCheckpointData,
    token_ids: Sequence[int],
) -> Dict[str, np.ndarray]:
    """Exact single-sequence NumPy/FP64 reference interpreter matching `bonsai-model` (`Stock` & `Algebraic3` + `MTP`)."""
    cfg = ckpt.config
    t_len = len(token_ids)
    d = cfg.hidden_size
    hb = cfg.hadamard_block
    signs_d = cfg.hadamard.signs_for_width(d)

    # 1. Embed
    if ckpt.token_embd_ptq1 is not None:
        emb_table = ckpt.token_embd_ptq1.dequantize_f32()
    else:
        assert ckpt.token_embd_float is not None
        emb_table = ckpt.token_embd_float
    x = emb_table[np.asarray(token_ids, dtype=np.int64)].copy()
    if cfg.hadamard.is_inverse_rotated("token_embd.weight"):
        x = inverse_signed_fwht_numpy(x, np.asarray(signs_d, dtype=np.float32), hb)

    def run_ffn(l_idx: int, xn2: np.ndarray, ffn_mode: FfnMode) -> np.ndarray:
        gt = _ptq1_matmul_np(xn2, ckpt.ptq1_tensors[f"blk.{l_idx}.ffn_gate.weight"], signs_d, hb)
        up = _ptq1_matmul_np(xn2, ckpt.ptq1_tensors[f"blk.{l_idx}.ffn_up.weight"], signs_d, hb)
        if ffn_mode == FfnMode.BILINEAR_GLU:
            act = (gt.astype(np.float64) * up.astype(np.float64)).astype(np.float32)
        else:
            act = (_silu_np(gt).astype(np.float64) * up.astype(np.float64)).astype(np.float32)
        signs_i = cfg.hadamard.signs_for_width(cfg.intermediate_size)
        return _ptq1_matmul_np(act, ckpt.ptq1_tensors[f"blk.{l_idx}.ffn_down.weight"], signs_i, hb)

    def run_attn_mixer(
        l_idx: int,
        xn1: np.ndarray,
        attn_mode: AttnMixerMode,
        bpmax_rd_heads: Sequence[float],
    ) -> np.ndarray:
        nh = cfg.num_attention_heads
        nkv = cfg.num_key_value_heads
        ahd = cfg.head_dim
        gqa = cfg.attn_gqa_ratio
        qg = _ptq1_matmul_np(xn1, ckpt.ptq1_tensors[f"blk.{l_idx}.attn_q.weight"], signs_d, hb).reshape(
            t_len, nh, 2, ahd
        )
        q_raw = qg[:, :, 0, :]
        gate = qg[:, :, 1, :]
        k_raw = _ptq1_matmul_np(xn1, ckpt.ptq1_tensors[f"blk.{l_idx}.attn_k.weight"], signs_d, hb).reshape(
            t_len, nkv, ahd
        )
        v_att = _ptq1_matmul_np(xn1, ckpt.ptq1_tensors[f"blk.{l_idx}.attn_v.weight"], signs_d, hb).reshape(
            t_len, nkv, ahd
        )
        wq = ckpt.float_tensors[f"blk.{l_idx}.attn_q_norm.weight"]
        wk = ckpt.float_tensors[f"blk.{l_idx}.attn_k_norm.weight"]
        if attn_mode == AttnMixerMode.SOFTMAX_GQA:
            q = _rmsnorm_np(q_raw, wq, cfg.rms_norm_eps)
            k = _rmsnorm_np(k_raw, wk, cfg.rms_norm_eps)
        else:
            q = (q_raw.astype(np.float64) * wq.astype(np.float64)).astype(np.float32)
            k = (k_raw.astype(np.float64) * wk.astype(np.float64)).astype(np.float32)

        q = _partial_rope_np(q, cfg.rotary_dim, cfg.rope_theta, pos0=0)
        k = _partial_rope_np(k, cfg.rotary_dim, cfg.rope_theta, pos0=0)

        scale = 1.0 / math.sqrt(float(ahd))
        gated = np.zeros((t_len, nh, ahd), dtype=np.float32)
        for r in range(t_len):
            for h in range(nh):
                kvh = h // gqa
                qv = q[r, h].astype(np.float64)
                ks = k[: r + 1, kvh].astype(np.float64)
                vs = v_att[: r + 1, kvh].astype(np.float64)
                sc = (ks @ qv) * scale
                if attn_mode == AttnMixerMode.SOFTMAX_GQA:
                    mx = np.max(sc)
                    ex = np.exp(sc - mx)
                    w = ex / np.sum(ex)
                    acc = w @ vs
                    g_act = 1.0 / (1.0 + np.exp(-gate[r, h].astype(np.float64)))
                else:
                    sq = (sc + float(cfg.algebraic.bpmax_shift_c)) ** 2
                    p4 = sq * sq
                    w = p4 * (1.0 / float(bpmax_rd_heads[h]))
                    acc = w @ vs
                    g_act = 0.5 + 0.25 * gate[r, h].astype(np.float64)
                gated[r, h] = (acc * g_act).astype(np.float32)

        signs_o = cfg.hadamard.signs_for_width(cfg.attn_o_dim)
        return _ptq1_matmul_np(
            gated.reshape(t_len, nh * ahd),
            ckpt.ptq1_tensors[f"blk.{l_idx}.attn_output.weight"],
            signs_o,
            hb,
        )

    # 2. Trunk layers
    for l in range(cfg.num_layers):
        a_mode = cfg.algebraic.attn_norm_modes[l] if l < len(cfg.algebraic.attn_norm_modes) else NormMode.RMS_NORM
        p_mode = cfg.algebraic.post_norm_modes[l] if l < len(cfg.algebraic.post_norm_modes) else NormMode.RMS_NORM
        xn1 = _apply_norm_np(x, ckpt.float_tensors[f"blk.{l}.attn_norm.weight"], cfg.rms_norm_eps, a_mode)

        if cfg.is_full_attention(l):
            slot = cfg.full_attn_slot(l)
            nh = cfg.num_attention_heads
            rds = (
                cfg.algebraic.bpmax_rd[slot * nh : (slot + 1) * nh]
                if len(cfg.algebraic.bpmax_rd) >= (slot + 1) * nh
                else [16.0] * nh
            )
            attn_out = run_attn_mixer(l, xn1, cfg.algebraic.attn_mixer_mode, rds)
        else:
            nk = cfg.linear_num_key_heads
            nv = cfg.linear_num_value_heads
            hd = cfg.linear_head_dim
            kdim = cfg.key_dim
            vdim = cfg.val_dim
            qkv = _ptq1_matmul_np(xn1, ckpt.ptq1_tensors[f"blk.{l}.attn_qkv.weight"], signs_d, hb)
            z = _ptq1_matmul_np(xn1, ckpt.ptq1_tensors[f"blk.{l}.attn_gate.weight"], signs_d, hb)
            ssm_a = ckpt.float_tensors[f"blk.{l}.ssm_a"].astype(np.float64)
            ssm_dt = ckpt.float_tensors[f"blk.{l}.ssm_dt.bias"].astype(np.float64)
            ssm_norm_w = ckpt.float_tensors[f"blk.{l}.ssm_norm.weight"]

            if cfg.algebraic.gdn_mixer_mode == GdnMixerMode.GDN:
                ck = cfg.linear_conv_kernel_dim
                conv_w = ckpt.float_tensors[f"blk.{l}.ssm_conv1d.weight"].astype(np.float64)
                conv_act = np.zeros_like(qkv, dtype=np.float32)
                for r in range(t_len):
                    acc = np.zeros((cfg.qkv_dim,), dtype=np.float64)
                    for j in range(ck):
                        src = r + j - (ck - 1)
                        if src >= 0:
                            acc += qkv[src].astype(np.float64) * conv_w[:, j]
                    conv_act[r] = (acc / (1.0 + np.exp(-acc))).astype(np.float32)

                a_raw = xn1.astype(np.float64) @ ckpt.float_tensors[f"blk.{l}.ssm_alpha.weight"].astype(np.float64).T
                b_raw = xn1.astype(np.float64) @ ckpt.float_tensors[f"blk.{l}.ssm_beta.weight"].astype(np.float64).T
                beta = _sigmoid_np(b_raw).astype(np.float64)
                alpha = np.exp(ssm_a[None, :] * _softplus_np(a_raw + ssm_dt[None, :]).astype(np.float64))

                q_sl = conv_act[:, :kdim].reshape(t_len, nk, hd).astype(np.float64)
                k_sl = conv_act[:, kdim : 2 * kdim].reshape(t_len, nk, hd).astype(np.float64)
                v_sl = conv_act[:, 2 * kdim :].reshape(t_len, nv, hd).astype(np.float64)
                q_unit = q_sl / np.sqrt(np.sum(q_sl * q_sl, axis=-1, keepdims=True) + cfg.rms_norm_eps)
                k_unit = k_sl / np.sqrt(np.sum(k_sl * k_sl, axis=-1, keepdims=True) + cfg.rms_norm_eps)
                q_sc = q_unit / math.sqrt(float(hd))

                core = np.zeros((t_len, nv, hd), dtype=np.float32)
                for h in range(nv):
                    kh = h % nk
                    st = np.zeros((hd, hd), dtype=np.float64)
                    for r in range(t_len):
                        st *= alpha[r, h]
                        u = st.T @ k_unit[r, kh]
                        delta = (v_sl[r, h] - u) * beta[r, h]
                        st += np.outer(k_unit[r, kh], delta)
                        core[r, h] = (st.T @ q_sc[r, kh]).astype(np.float32)

                normed = _rmsnorm_np(core, ssm_norm_w, cfg.rms_norm_eps).reshape(t_len, vdim)
                gated = (normed.astype(np.float64) * _silu_np(z).astype(np.float64)).astype(np.float32)
            else:
                # Theorem 2.1 Chunked Power-Retention (p=2, W=chunk_size) with read-only S_{nW}!
                w_chunk = cfg.algebraic.chunk_size
                inv_sqrt_hd = 1.0 / math.sqrt(float(hd))
                q_all = qkv[:, :kdim].reshape(t_len, nk, hd).astype(np.float64) * inv_sqrt_hd
                k_all = qkv[:, kdim : 2 * kdim].reshape(t_len, nk, hd).astype(np.float64) * inv_sqrt_hd
                v_all = qkv[:, 2 * kdim :].reshape(t_len, nv, hd).astype(np.float64) * ssm_dt[None, :, None]
                gamma = np.exp(np.clip(ssm_a, -4.0, -1e-4))
                d2 = (hd * (hd + 1)) // 2

                s_bound = np.zeros((nv, hd, d2), dtype=np.float64)
                k_buf: List[np.ndarray] = []
                v_buf: List[np.ndarray] = []
                core = np.zeros((t_len, nv, hd), dtype=np.float32)

                for r in range(t_len):
                    m = len(k_buf)
                    phi_q = _spow2_np(q_all[r])  # [NK, D2]
                    y_step = np.zeros((nv, hd), dtype=np.float64)
                    for h in range(nv):
                        kh = h % nk
                        y_step[h] = (gamma[h] ** (m + 1)) * (s_bound[h] @ phi_q[kh])

                    k_buf.append(k_all[r])
                    v_buf.append(v_all[r])
                    for j_idx in range(len(k_buf)):
                        exp_pow = len(k_buf) - 1 - j_idx
                        for h in range(nv):
                            kh = h % nk
                            dot = float(np.dot(q_all[r, kh], k_buf[j_idx][kh]))
                            y_step[h] += (gamma[h] ** exp_pow) * (dot * dot) * v_buf[j_idx][h]

                    core[r] = y_step.astype(np.float32)

                    if len(k_buf) == w_chunk:
                        for h in range(nv):
                            kh = h % nk
                            s_bound[h] *= gamma[h] ** w_chunk
                            for j_idx in range(w_chunk):
                                exp_pow = w_chunk - 1 - j_idx
                                phi_k = _spow2_np(k_buf[j_idx][kh])
                                s_bound[h] += (gamma[h] ** exp_pow) * np.outer(v_buf[j_idx][h], phi_k)
                        k_buf.clear()
                        v_buf.clear()

                scaled = (core.astype(np.float64) * ssm_norm_w.astype(np.float64)[None, None, :]).reshape(
                    t_len, vdim
                )
                gated = (scaled * z.astype(np.float64)).astype(np.float32)

            if cfg.gdn_v_grouped and cfg.gdn_gqa_ratio > 1:
                ratio = cfg.gdn_gqa_ratio
                gr = gated.reshape(t_len, ratio, nk, hd).transpose(0, 2, 1, 3).reshape(t_len, vdim)
                gated = gr
            signs_v = cfg.hadamard.signs_for_width(vdim)
            attn_out = _ptq1_matmul_np(gated, ckpt.ptq1_tensors[f"blk.{l}.ssm_out.weight"], signs_v, hb)

        h1 = (x + attn_out).astype(np.float32)
        xn2 = _apply_norm_np(
            h1, ckpt.float_tensors[f"blk.{l}.post_attention_norm.weight"], cfg.rms_norm_eps, p_mode
        )
        dn = run_ffn(l, xn2, cfg.algebraic.ffn_mode)
        x = (h1 + dn).astype(np.float32)

    normed = _rmsnorm_np(x, ckpt.float_tensors["output_norm.weight"], cfg.rms_norm_eps)
    lm_td = (
        ckpt.token_embd_ptq1
        if (cfg.tie_word_embeddings and ckpt.token_embd_ptq1 is not None)
        else ckpt.ptq1_tensors["output.weight"]
    )
    lm_rot = (
        cfg.hadamard.is_inverse_rotated("token_embd.weight") or cfg.tie_word_embeddings
        if cfg.tie_word_embeddings
        else True
    )
    logits = _ptq1_matmul_np(normed, lm_td, signs_d, hb, rotated=lm_rot)
    result: Dict[str, np.ndarray] = {
        "hidden": x,
        "logits": logits,
    }

    if cfg.mtp is not None and t_len >= 2:
        b = cfg.mtp.layer_index
        emb_next = x[:0]  # placeholder overwritten below
        if ckpt.token_embd_ptq1 is not None:
            e_next = ckpt.token_embd_ptq1.dequantize_f32()[np.asarray(token_ids[1:], dtype=np.int64)].copy()
        else:
            assert ckpt.token_embd_float is not None
            e_next = ckpt.token_embd_float[np.asarray(token_ids[1:], dtype=np.int64)].copy()
        if cfg.hadamard.is_inverse_rotated("token_embd.weight"):
            e_next = inverse_signed_fwht_numpy(e_next, np.asarray(signs_d, dtype=np.float32), hb)
        en = _rmsnorm_np(e_next, ckpt.float_tensors["mtp.enorm.weight"], cfg.rms_norm_eps)
        hn = _rmsnorm_np(x[:-1], ckpt.float_tensors["mtp.hnorm.weight"], cfg.rms_norm_eps)
        eh_in = np.concatenate([en, hn], axis=-1)
        signs_2d = cfg.hadamard.signs_for_width(2 * d)
        fused = _ptq1_matmul_np(eh_in, ckpt.ptq1_tensors["mtp.eh_proj.weight"], signs_2d, cfg.mtp.hadamard_block)

        # Run MTP block `b` over length `t_len - 1`
        sub_len = t_len - 1
        xn1_m = _rmsnorm_np(fused, ckpt.float_tensors[f"blk.{b}.attn_norm.weight"], cfg.rms_norm_eps)
        #Temporarily adjust `t_len` inside a small helper call
        nh = cfg.num_attention_heads
        nkv = cfg.num_key_value_heads
        ahd = cfg.head_dim
        gqa = cfg.attn_gqa_ratio
        qg_m = _ptq1_matmul_np(xn1_m, ckpt.ptq1_tensors[f"blk.{b}.attn_q.weight"], signs_d, hb).reshape(
            sub_len, nh, 2, ahd
        )
        qr_m = qg_m[:, :, 0, :]
        gt_m = qg_m[:, :, 1, :]
        kr_m = _ptq1_matmul_np(xn1_m, ckpt.ptq1_tensors[f"blk.{b}.attn_k.weight"], signs_d, hb).reshape(
            sub_len, nkv, ahd
        )
        v_m = _ptq1_matmul_np(xn1_m, ckpt.ptq1_tensors[f"blk.{b}.attn_v.weight"], signs_d, hb).reshape(
            sub_len, nkv, ahd
        )
        wq_m = ckpt.float_tensors[f"blk.{b}.attn_q_norm.weight"]
        wk_m = ckpt.float_tensors[f"blk.{b}.attn_k_norm.weight"]
        if cfg.mtp.attn_mode == AttnMixerMode.SOFTMAX_GQA:
            qm = _rmsnorm_np(qr_m, wq_m, cfg.rms_norm_eps)
            km = _rmsnorm_np(kr_m, wk_m, cfg.rms_norm_eps)
        else:
            qm = (qr_m.astype(np.float64) * wq_m.astype(np.float64)).astype(np.float32)
            km = (kr_m.astype(np.float64) * wk_m.astype(np.float64)).astype(np.float32)
        qm = _partial_rope_np(qm, cfg.rotary_dim, cfg.rope_theta, pos0=0)
        km = _partial_rope_np(km, cfg.rotary_dim, cfg.rope_theta, pos0=0)

        rds_m = cfg.mtp.bpmax_rd if cfg.mtp.bpmax_rd is not None else [64.0] * nh
        scale = 1.0 / math.sqrt(float(ahd))
        gated_m = np.zeros((sub_len, nh, ahd), dtype=np.float32)
        for r in range(sub_len):
            for h in range(nh):
                kvh = h // gqa
                sc = (km[: r + 1, kvh].astype(np.float64) @ qm[r, h].astype(np.float64)) * scale
                if cfg.mtp.attn_mode == AttnMixerMode.SOFTMAX_GQA:
                    mx = np.max(sc)
                    ex = np.exp(sc - mx)
                    w = ex / np.sum(ex)
                    acc = w @ v_m[: r + 1, kvh].astype(np.float64)
                    g_act = 1.0 / (1.0 + np.exp(-gt_m[r, h].astype(np.float64)))
                else:
                    sq = (sc + float(cfg.algebraic.bpmax_shift_c)) ** 2
                    w = (sq * sq) * (1.0 / float(rds_m[h]))
                    acc = w @ v_m[: r + 1, kvh].astype(np.float64)
                    g_act = 0.5 + 0.25 * gt_m[r, h].astype(np.float64)
                gated_m[r, h] = (acc * g_act).astype(np.float32)

        signs_o = cfg.hadamard.signs_for_width(cfg.attn_o_dim)
        ao_m = _ptq1_matmul_np(
            gated_m.reshape(sub_len, nh * ahd),
            ckpt.ptq1_tensors[f"blk.{b}.attn_output.weight"],
            signs_o,
            hb,
        )
        h1_m = (fused + ao_m).astype(np.float32)
        xn2_m = _rmsnorm_np(h1_m, ckpt.float_tensors[f"blk.{b}.post_attention_norm.weight"], cfg.rms_norm_eps)
        dn_m = run_ffn(b, xn2_m, cfg.mtp.ffn_mode)
        mtp_hid = (h1_m + dn_m).astype(np.float32)
        mtp_norm = _rmsnorm_np(mtp_hid, ckpt.float_tensors["mtp.shared_head_norm.weight"], cfg.rms_norm_eps)
        mtp_logits = _ptq1_matmul_np(mtp_norm, lm_td, signs_d, hb, rotated=lm_rot)
        result["mtp_hidden"] = mtp_hid
        result["mtp_logits"] = mtp_logits

    return result


# ---------------------------------------------------------------------------
# Public Parity Verifier & Cross-Language Golden Bundle Exporter
# ---------------------------------------------------------------------------


def verify_gguf_parity(
    gguf_path: Union[str, Path],
    token_ids: Sequence[int] = (1, 5, 11, 19, 23, 31, 7, 13),
    tol: float = 1e-5,
    golden_json_out: Optional[Union[str, Path]] = None,
) -> Dict[str, Any]:
    """Check `< tol` (`1e-5`) float parity between PyTorch QAT `BonsaiAlgebraicModel` and reference `bonsai-model` math."""
    ckpt = BonsaiGgufReader(gguf_path).load_checkpoint()
    model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True)
    model.eval()

    ids_t = torch.tensor([list(token_ids)], dtype=torch.long)
    with torch.no_grad():
        pt_out = model(ids_t, compute_radial_loss=False)
        pt_hidden = pt_out.hidden[0].float().cpu().numpy()
        pt_logits = pt_out.logits[0].float().cpu().numpy()
        pt_mtp_hidden = None
        pt_mtp_logits = None
        stateful_mtp_max_diff = 0.0
        stateful_mtp_logits_all: Optional[np.ndarray] = None
        stateful_mtp_chunks: Optional[List[int]] = None
        if model.mtp is not None and len(token_ids) >= 2:
            mh, ml = model.forward_mtp(ids_t, trunk_hidden=pt_out.hidden)
            pt_mtp_hidden = mh[0].float().cpu().numpy()
            pt_mtp_logits = ml[0].float().cpu().numpy()

            # Multi-step stateful `trunk_kv` + `mtp_kv` parity across advancing `pos0` (prefill + incremental decode!)
            t_len = len(token_ids)
            if t_len >= 4:
                # Split `t_len - 1` MTP pairs into 3 incremental chunks: prefill prefix, 1-token step, and tail!
                c0 = max(1, (t_len - 1) // 2)
                c1 = 1
                c2 = (t_len - 1) - c0 - c1
                chunks = [c for c in (c0, c1, c2) if c > 0]
                stateful_mtp_chunks = chunks

                # First verify stateful trunk matches batched trunk
                st = model.new_state(batch_size=1, device=ids_t.device)
                trunk_chunks = [c0, 1, t_len - c0 - 1]
                st_hids: List[torch.Tensor] = []
                off = 0
                for clen in trunk_chunks:
                    if clen <= 0:
                        continue
                    so, _ = model.forward_stateful(ids_t[:, off : off + clen], st)
                    st_hids.append(so.hidden)
                    off += clen
                st_hid_full = torch.cat(st_hids, dim=1)
                stateful_trunk_diff = float((st_hid_full - pt_out.hidden).abs().max().item())

                # Now step `mtp_kv` incrementally with exact advancing `pos0` and verified trunk hidden states!
                mtp_kv = None
                mtp_pos0 = 0
                st_mtp_logits_parts: List[torch.Tensor] = []
                for clen in chunks:
                    next_ids = ids_t[:, mtp_pos0 + 1 : mtp_pos0 + 1 + clen]
                    hid_prev = st_hid_full[:, mtp_pos0 : mtp_pos0 + clen, :]
                    _, step_ml, mtp_kv = model.forward_mtp_stateful(
                        next_ids, hid_prev, mtp_kv=mtp_kv, pos0=mtp_pos0
                    )
                    st_mtp_logits_parts.append(step_ml)
                    mtp_pos0 += clen
                st_mtp_logits = torch.cat(st_mtp_logits_parts, dim=1)[0].float().cpu().numpy()
                stateful_mtp_logits_all = st_mtp_logits
                stateful_mtp_max_diff = max(
                    stateful_trunk_diff,
                    float(np.max(np.abs(st_mtp_logits - pt_mtp_logits))),
                )

    ref = reference_forward_numpy(ckpt, token_ids)
    hidden_max_diff = float(np.max(np.abs(pt_hidden - ref["hidden"])))
    logits_max_diff = float(np.max(np.abs(pt_logits - ref["logits"])))
    mtp_logits_max_diff = (
        float(np.max(np.abs(pt_mtp_logits - ref["mtp_logits"])))
        if (pt_mtp_logits is not None and "mtp_logits" in ref)
        else 0.0
    )

    # Also verify Theorem 2.1 chunked stateful `ChunkedPowerRetentionP2` vs parallel PyTorch forward!
    chunked_pr_max_diff = 0.0
    if ckpt.config.algebraic.gdn_mixer_mode == GdnMixerMode.CHUNKED_POWER_RETENTION_P2:
        with torch.no_grad():
            x_emb = model.embed_tokens(ids_t)
            for layer in model.layers:
                if layer.gdn_mixer is not None:
                    xn1 = layer.attn_norm(x_emb)
                    par_y = layer.gdn_mixer(xn1)
                    st_y, _ = layer.gdn_mixer.forward_chunked_stateful(xn1)
                    diff = float((par_y - st_y).abs().max().item())
                    chunked_pr_max_diff = max(chunked_pr_max_diff, diff)
                    break

    max_diff = max(
        hidden_max_diff,
        logits_max_diff,
        mtp_logits_max_diff,
        stateful_mtp_max_diff,
        chunked_pr_max_diff,
    )
    passed = max_diff < tol

    report: Dict[str, Any] = {
        "gguf_path": str(Path(gguf_path).resolve()),
        "stage": ckpt.config.algebraic.stage,
        "token_ids": [int(t) for t in token_ids],
        "tolerance": tol,
        "hidden_max_abs_diff": hidden_max_diff,
        "logits_max_abs_diff": logits_max_diff,
        "mtp_logits_max_abs_diff": mtp_logits_max_diff,
        "stateful_mtp_max_abs_diff": stateful_mtp_max_diff,
        "chunked_pr_max_abs_diff": chunked_pr_max_diff,
        "max_abs_diff": max_diff,
        "passed": passed,
    }

    if golden_json_out is not None:
        golden = {
            "gguf_path": str(Path(gguf_path).resolve()),
            "stage": ckpt.config.algebraic.stage,
            "token_ids": [int(t) for t in token_ids],
            "expected_hidden_last": pt_hidden[-1].tolist(),
            "expected_logits_last": pt_logits[-1].tolist(),
            "expected_logits_all": pt_logits.tolist(),
            "expected_mtp_logits_last": pt_mtp_logits[-1].tolist() if pt_mtp_logits is not None else None,
            "stateful_mtp_chunks": stateful_mtp_chunks,
            "expected_stateful_mtp_logits_all": (
                stateful_mtp_logits_all.tolist() if stateful_mtp_logits_all is not None else None
            ),
        }
        Path(golden_json_out).write_text(json.dumps(golden, indent=2) + "\n", encoding="utf-8")
        report["golden_json"] = str(Path(golden_json_out).resolve())

    if not passed:
        raise AssertionError(
            f"Parity verification failed: max_abs_diff={max_diff:.3e} >= tol={tol:.3e} ({report})"
        )
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Verify < 1e-5 step-0 / post-distillation GGUF parity.")
    parser.add_argument("--gguf", default=None, help="Input PTQ1_0 GGUF file (or omit to test synthetic tiny_test)")
    parser.add_argument("--tol", type=float, default=1e-5)
    parser.add_argument("--golden-out", default=None, help="Optional JSON golden vector output path for Rust tests")
    args = parser.parse_args(argv)

    tmp_path: Optional[Path] = None
    if args.gguf is None:
        import tempfile

        fd, raw_tmp = tempfile.mkstemp(suffix=".gguf", prefix="bonsai_tiny_parity_")
        import os

        os.close(fd)
        tmp_path = Path(raw_tmp)
        generate_synthetic_gguf(tmp_path, preset="tiny_test", with_mtp=True, seed=42)
        gguf_target = tmp_path
    else:
        gguf_target = Path(args.gguf)

    try:
        rep = verify_gguf_parity(gguf_target, tol=args.tol, golden_json_out=args.golden_out)
        print(json.dumps(rep, indent=2))
    finally:
        if tmp_path is not None and tmp_path.exists() and args.golden_out is None:
            tmp_path.unlink(missing_ok=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
