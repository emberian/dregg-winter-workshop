"""Exact GGUF v3 (`PTQ1_0`, `Q4_0`, `F16`, `F32`) and Safetensors loader, synthetic generator, and exporter."""

from __future__ import annotations

import argparse
import json
import math
import os
import struct
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, BinaryIO, Dict, List, Optional, Sequence, Tuple, Union

import numpy as np
import torch
from safetensors.torch import load_file as load_safetensors_file
from safetensors.torch import save_file as save_safetensors_file

from .config import (
    AlgebraicProfile,
    AttnMixerMode,
    BonsaiAlgebraicConfig,
    FfnMode,
    GdnMixerMode,
    MtpHeadConfig,
    NormMode,
    NormPolicyKind,
    PrismHadamardConfig,
)

GGUF_MAGIC = b"GGUF"
GGUF_VERSION = 3
DEFAULT_ALIGNMENT = 32

# GGML tensor types
GGML_TYPE_F32 = 0
GGML_TYPE_F16 = 1
GGML_TYPE_Q4_0 = 2
GGML_TYPE_PTQ1_0 = 143

PTQ1_0_BLOCK_ELEMS = 128
PTQ1_0_BLOCK_BYTES = 28
Q4_0_BLOCK_ELEMS = 32
Q4_0_BLOCK_BYTES = 18

# GGUF metadata value types
GGUF_VAL_UINT8 = 0
GGUF_VAL_INT8 = 1
GGUF_VAL_UINT16 = 2
GGUF_VAL_INT16 = 3
GGUF_VAL_UINT32 = 4
GGUF_VAL_INT32 = 5
GGUF_VAL_FLOAT32 = 6
GGUF_VAL_BOOL = 7
GGUF_VAL_STRING = 8
GGUF_VAL_ARRAY = 9
GGUF_VAL_UINT64 = 10
GGUF_VAL_INT64 = 11
GGUF_VAL_FLOAT64 = 12


# ---------------------------------------------------------------------------
# Vectorized PTQ1_0 (28B / 128 trits) & Q4_0 (18B / 32 weights) Codecs
# ---------------------------------------------------------------------------


def decode_ptq1_0_blocks(raw_bytes: Union[bytes, bytearray, memoryview], k: int, n: int) -> Tuple[np.ndarray, np.ndarray]:
    """Decode raw GGUF `PTQ1_0` bytes (`[k, n]` in GGUF dims => `n` rows of `k` cols) into `(trits_i8[n, k], scales_f32[n, k//128])`."""
    if k <= 0 or k % PTQ1_0_BLOCK_ELEMS != 0 or n <= 0:
        raise ValueError(f"Invalid PTQ1_0 tensor shape k={k}, n={n}")
    kb = k // PTQ1_0_BLOCK_ELEMS
    num_blocks = n * kb
    expected_bytes = num_blocks * PTQ1_0_BLOCK_BYTES
    if len(raw_bytes) != expected_bytes:
        raise ValueError(f"PTQ1_0 byte length {len(raw_bytes)} != expected {expected_bytes} for ({n}, {k})")

    blocks = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(num_blocks, PTQ1_0_BLOCK_BYTES)
    scales_f16 = blocks[:, 26:28].copy().view("<f2").reshape(n, kb)
    scales_f32 = scales_f16.astype(np.float32)

    p5 = np.array([1, 3, 9, 27, 81], dtype=np.uint16).reshape(1, 5, 1)
    p4 = np.array([1, 3, 9, 27], dtype=np.uint16).reshape(1, 4, 1)

    b0 = blocks[:, 0:16].astype(np.uint16)[:, None, :]
    rem0 = (b0 * p5) & 0xFF
    t0 = (((rem0 * 3) >> 8).astype(np.int8) - 1).reshape(num_blocks, 80)

    b1 = blocks[:, 16:24].astype(np.uint16)[:, None, :]
    rem1 = (b1 * p5) & 0xFF
    t1 = (((rem1 * 3) >> 8).astype(np.int8) - 1).reshape(num_blocks, 40)

    b2 = blocks[:, 24:26].astype(np.uint16)[:, None, :]
    rem2 = (b2 * p4) & 0xFF
    t2 = (((rem2 * 3) >> 8).astype(np.int8) - 1).reshape(num_blocks, 8)

    trits = np.concatenate([t0, t1, t2], axis=1).reshape(n, k)
    return trits, scales_f32


def encode_ptq1_0_blocks(trits: np.ndarray, scales: np.ndarray) -> bytes:
    """Encode `(trits[n, k] in {-1, 0, +1}, scales[n, k//128] >= 0)` into canonical 28-byte `PTQ1_0` blocks."""
    trits_i8 = np.asarray(trits, dtype=np.int8)
    if trits_i8.ndim != 2:
        raise ValueError(f"trits must be 2-D [n, k], got shape {trits_i8.shape}")
    n, k = trits_i8.shape
    if k % PTQ1_0_BLOCK_ELEMS != 0:
        raise ValueError(f"k={k} must be divisible by 128")
    kb = k // PTQ1_0_BLOCK_ELEMS
    scales_arr = np.asarray(scales, dtype=np.float32).reshape(n, kb)
    if np.any(scales_arr < 0.0) or not np.all(np.isfinite(scales_arr)):
        raise ValueError("PTQ1_0 group scales must be finite and non-negative")
    if np.any((trits_i8 < -1) | (trits_i8 > 1)):
        raise ValueError("PTQ1_0 trits must be in {-1, 0, +1}")

    num_blocks = n * kb
    codes = (trits_i8.reshape(num_blocks, 128).astype(np.uint32) + 1)

    w5 = np.array([81, 27, 9, 3, 1], dtype=np.uint32).reshape(1, 5, 1)
    w4 = np.array([27, 9, 3, 1], dtype=np.uint32).reshape(1, 4, 1)

    acc0 = (codes[:, 0:80].reshape(num_blocks, 5, 16) * w5).sum(axis=1)
    bytes0 = ((acc0 * 256 + 242) // 243).astype(np.uint8)

    acc1 = (codes[:, 80:120].reshape(num_blocks, 5, 8) * w5).sum(axis=1)
    bytes1 = ((acc1 * 256 + 242) // 243).astype(np.uint8)

    acc2 = (codes[:, 120:128].reshape(num_blocks, 4, 2) * w4).sum(axis=1)
    bytes2 = ((acc2 * 256 + 80) // 81).astype(np.uint8)

    scales_f16 = scales_arr.astype("<f2").reshape(num_blocks, 1).view(np.uint8)
    packed = np.concatenate([bytes0, bytes1, bytes2, scales_f16], axis=1)
    return packed.tobytes()


def quantize_fp32_to_ternary_g128(weights: np.ndarray, group_size: int = 128) -> Tuple[np.ndarray, np.ndarray]:
    """Absmean ternary quantization (`{-1, 0, +1}` + FP16-rounded group scales) matching QAT STE."""
    w = np.asarray(weights, dtype=np.float32)
    n, k = w.shape
    if k % group_size != 0:
        raise ValueError(f"k={k} not divisible by group_size={group_size}")
    kb = k // group_size
    wg = w.reshape(n, kb, group_size)
    # Optimal L2 scale for thresholded absmean trits
    abs_mean = np.mean(np.abs(wg), axis=-1, keepdims=True)
    thresh = 0.5 * abs_mean
    trits = np.where(wg > thresh, 1, np.where(wg < -thresh, -1, 0)).astype(np.int8)
    nnz = np.maximum(np.sum(np.abs(trits), axis=-1), 1).astype(np.float32)
    num = np.sum(wg * trits.astype(np.float32), axis=-1)
    scales = np.maximum(num / nnz, 0.0).astype("<f2").astype(np.float32)
    return trits.reshape(n, k), scales.reshape(n, kb)


def dequantize_ptq1_0_f32(trits: np.ndarray, scales: np.ndarray) -> np.ndarray:
    """Expand `(trits[n, k], scales[n, k//128])` to dense `float32[n, k]` using exact FP16-rounded scales."""
    n, k = trits.shape
    kb = k // PTQ1_0_BLOCK_ELEMS
    s16 = np.asarray(scales, dtype="<f2").astype(np.float32).reshape(n, kb, 1)
    t = np.asarray(trits, dtype=np.float32).reshape(n, kb, PTQ1_0_BLOCK_ELEMS)
    return (t * s16).reshape(n, k)


def decode_q4_0_blocks(raw_bytes: Union[bytes, bytearray, memoryview], k: int, n: int) -> np.ndarray:
    """Decode GGUF `Q4_0` bytes (`[k, n]` => `n` rows of `k` cols) to `float32[n, k]` matching `gguf_import.rs`."""
    if k <= 0 or k % Q4_0_BLOCK_ELEMS != 0 or n <= 0:
        raise ValueError(f"Invalid Q4_0 shape k={k}, n={n}")
    kb = k // Q4_0_BLOCK_ELEMS
    num_blocks = n * kb
    expected = num_blocks * Q4_0_BLOCK_BYTES
    if len(raw_bytes) != expected:
        raise ValueError(f"Q4_0 byte len {len(raw_bytes)} != expected {expected}")
    blocks = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(num_blocks, Q4_0_BLOCK_BYTES)
    d = blocks[:, 0:2].copy().view("<f2").astype(np.float32)  # [B, 1]
    qs = blocks[:, 2:18]
    lo = (qs & 0x0F).astype(np.int8) - 8
    hi = (qs >> 4).astype(np.int8) - 8
    nibbles = np.concatenate([lo, hi], axis=1).astype(np.float32)  # [B, 32]
    return (nibbles * d).reshape(n, k)


def encode_q4_0_blocks(weights: np.ndarray) -> bytes:
    """Encode `float32[n, k]` into GGUF `Q4_0` 18-byte blocks."""
    w = np.asarray(weights, dtype=np.float32)
    n, k = w.shape
    if k % Q4_0_BLOCK_ELEMS != 0:
        raise ValueError(f"Q4_0 requires k={k} divisible by 32")
    kb = k // Q4_0_BLOCK_ELEMS
    num_blocks = n * kb
    wg = w.reshape(num_blocks, Q4_0_BLOCK_ELEMS)
    amax = np.max(np.abs(wg), axis=1, keepdims=True)
    d = (amax / 8.0).astype("<f2")
    d_f32 = d.astype(np.float32)
    inv_d = np.where(d_f32 > 0.0, 1.0 / np.maximum(d_f32, 1e-30), 0.0)
    q = np.clip(np.round(wg * inv_d) + 8.0, 0, 15).astype(np.uint8)
    qs = (q[:, 0:16] & 0x0F) | ((q[:, 16:32] & 0x0F) << 4)
    d_bytes = d.view(np.uint8).reshape(num_blocks, 2)
    return np.concatenate([d_bytes, qs], axis=1).tobytes()


# ---------------------------------------------------------------------------
# GGUF v3 Binary Reader & Writer
# ---------------------------------------------------------------------------


@dataclass
class GgufTensorInfo:
    name: str
    dims: Tuple[int, ...]
    ggml_type: int
    offset: int


@dataclass
class TernaryTensorData:
    """In-memory representation of a `PTQ1_0` ternary projection (`[rows, cols]` = `[N, K]`)."""

    trits: np.ndarray  # int8 [N, K]
    scales: np.ndarray  # float32 [N, K // 128] (FP16-quantized values)

    @property
    def rows(self) -> int:
        return int(self.trits.shape[0])

    @property
    def cols(self) -> int:
        return int(self.trits.shape[1])

    def dequantize_f32(self) -> np.ndarray:
        return dequantize_ptq1_0_f32(self.trits, self.scales)


@dataclass
class BonsaiCheckpointData:
    """Unified checkpoint bundle loaded from or exported to `PTQ1_0` GGUF and Safetensors."""

    config: BonsaiAlgebraicConfig
    ptq1_tensors: Dict[str, TernaryTensorData] = field(default_factory=dict)
    float_tensors: Dict[str, np.ndarray] = field(default_factory=dict)
    token_embd_ptq1: Optional[TernaryTensorData] = None
    token_embd_float: Optional[np.ndarray] = None
    extra_metadata: Dict[str, Any] = field(default_factory=dict)
    raw_tokenizer_kvs: List[Tuple[str, bytes]] = field(default_factory=list)


def _rd_exact(f: BinaryIO, n: int) -> bytes:
    buf = f.read(n)
    if len(buf) != n:
        raise EOFError(f"Unexpected EOF reading {n} bytes from GGUF")
    return buf


def _rd_u32(f: BinaryIO) -> int:
    return struct.unpack("<I", _rd_exact(f, 4))[0]


def _rd_u64(f: BinaryIO) -> int:
    return struct.unpack("<Q", _rd_exact(f, 8))[0]


def _rd_str(f: BinaryIO) -> str:
    n = _rd_u64(f)
    return _rd_exact(f, n).decode("utf-8")


def _rd_val(f: BinaryIO, ty: int) -> Any:
    if ty == GGUF_VAL_UINT8:
        return struct.unpack("<B", _rd_exact(f, 1))[0]
    if ty == GGUF_VAL_INT8:
        return struct.unpack("<b", _rd_exact(f, 1))[0]
    if ty == GGUF_VAL_UINT16:
        return struct.unpack("<H", _rd_exact(f, 2))[0]
    if ty == GGUF_VAL_INT16:
        return struct.unpack("<h", _rd_exact(f, 2))[0]
    if ty == GGUF_VAL_UINT32:
        return struct.unpack("<I", _rd_exact(f, 4))[0]
    if ty == GGUF_VAL_INT32:
        return struct.unpack("<i", _rd_exact(f, 4))[0]
    if ty == GGUF_VAL_FLOAT32:
        return struct.unpack("<f", _rd_exact(f, 4))[0]
    if ty == GGUF_VAL_BOOL:
        return struct.unpack("<B", _rd_exact(f, 1))[0] != 0
    if ty == GGUF_VAL_STRING:
        return _rd_str(f)
    if ty == GGUF_VAL_UINT64:
        return struct.unpack("<Q", _rd_exact(f, 8))[0]
    if ty == GGUF_VAL_INT64:
        return struct.unpack("<q", _rd_exact(f, 8))[0]
    if ty == GGUF_VAL_FLOAT64:
        return struct.unpack("<d", _rd_exact(f, 8))[0]
    if ty == GGUF_VAL_ARRAY:
        elem_ty = _rd_u32(f)
        count = _rd_u64(f)
        scalar_dt = {
            GGUF_VAL_UINT8: "<u1",
            GGUF_VAL_INT8: "<i1",
            GGUF_VAL_UINT16: "<u2",
            GGUF_VAL_INT16: "<i2",
            GGUF_VAL_UINT32: "<u4",
            GGUF_VAL_INT32: "<i4",
            GGUF_VAL_FLOAT32: "<f4",
            GGUF_VAL_UINT64: "<u8",
            GGUF_VAL_INT64: "<i8",
            GGUF_VAL_FLOAT64: "<f8",
        }
        if elem_ty in scalar_dt:
            dt = np.dtype(scalar_dt[elem_ty])
            raw = _rd_exact(f, count * dt.itemsize)
            return np.frombuffer(raw, dtype=dt).tolist()
        return [_rd_val(f, elem_ty) for _ in range(count)]
    raise ValueError(f"Unsupported GGUF metadata value type {ty}")


class BonsaiGgufReader:
    """Streaming GGUF v3 reader matching `GgufHeader` in `dreggference-node/src/gguf_import.rs`."""

    def __init__(self, path: Union[str, Path], load_tokenizer_arrays: bool = False) -> None:
        self.path = Path(path)
        self.load_tokenizer_arrays = load_tokenizer_arrays
        self.metadata: Dict[str, Any] = {}
        self.raw_tokenizer_kvs: List[Tuple[str, bytes]] = []
        self.tensors: Dict[str, GgufTensorInfo] = {}
        self.tensor_order: List[str] = []
        self.alignment: int = DEFAULT_ALIGNMENT
        self.data_start: int = 0
        self._parse_header()

    def _parse_header(self) -> None:
        with self.path.open("rb") as f:
            magic = _rd_exact(f, 4)
            if magic != GGUF_MAGIC:
                raise ValueError(f"{self.path}: invalid GGUF magic {magic!r}")
            version = _rd_u32(f)
            if version != GGUF_VERSION:
                raise ValueError(f"{self.path}: unsupported GGUF version {version} (expected 3)")
            n_tensors = _rd_u64(f)
            n_kv = _rd_u64(f)
            for _ in range(n_kv):
                kv_start = f.tell()
                key = _rd_str(f)
                ty = _rd_u32(f)
                skipped_large_tok_arr = False
                # Fast-skip decoding giant tokenizer string arrays into Python lists unless explicitly requested,
                # while ALWAYS capturing the exact raw KV bytes for lossless GGUF re-export!
                if key.startswith("tokenizer.ggml.") and ty == GGUF_VAL_ARRAY and not self.load_tokenizer_arrays:
                    elem_ty = _rd_u32(f)
                    count = _rd_u64(f)
                    if elem_ty == GGUF_VAL_STRING and count > 4096:
                        for _ in range(count):
                            slen = _rd_u64(f)
                            f.seek(slen, os.SEEK_CUR)
                        skipped_large_tok_arr = True
                    else:
                        f.seek(-12, os.SEEK_CUR)
                if not skipped_large_tok_arr:
                    val = _rd_val(f, ty)
                    self.metadata[key] = val
                    if key == "general.alignment":
                        self.alignment = int(val)
                if key.startswith("tokenizer."):
                    kv_end = f.tell()
                    f.seek(kv_start)
                    self.raw_tokenizer_kvs.append((key, _rd_exact(f, kv_end - kv_start)))
            for _ in range(n_tensors):
                name = _rd_str(f)
                n_dims = _rd_u32(f)
                dims = tuple(_rd_u64(f) for _ in range(n_dims))
                ggml_type = _rd_u32(f)
                offset = _rd_u64(f)
                self.tensors[name] = GgufTensorInfo(name=name, dims=dims, ggml_type=ggml_type, offset=offset)
                self.tensor_order.append(name)
            pos = f.tell()
            self.data_start = ((pos + self.alignment - 1) // self.alignment) * self.alignment

    def _arch_get(self, suffix: str, default: Any = None) -> Any:
        arch = self.metadata.get("general.architecture", "qwen35")
        if f"{arch}.{suffix}" in self.metadata:
            return self.metadata[f"{arch}.{suffix}"]
        for k, v in self.metadata.items():
            if k.endswith(f".{suffix}") and not k.startswith("prism."):
                return v
        return default

    def to_config(self) -> BonsaiAlgebraicConfig:
        d = int(
            self._arch_get("embedding_length")
            or (self.tensors["output_norm.weight"].dims[0] if "output_norm.weight" in self.tensors else 2048)
        )
        raw_bc = self._arch_get("block_count")
        nextn = int(self._arch_get("nextn_predict_layers", 0) or 0)
        mtp_bc = int(self._arch_get("mtp_block_count", 0) or self._arch_get("mtp_num_hidden_layers", 0) or 0)
        if raw_bc is not None:
            bc = int(raw_bc)
            num_layers = bc - nextn if (0 < nextn < bc) else bc
        else:
            blk_ids = sorted(
                {int(n.split(".")[1]) for n in self.tensors if n.startswith("blk.") and n.split(".")[1].isdigit()}
            )
            has_mtp_t = "mtp.eh_proj.weight" in self.tensors or any(".nextn." in n for n in self.tensors)
            num_layers = (len(blk_ids) - 1) if (has_mtp_t and len(blk_ids) > 1) else len(blk_ids)

        inter = int(
            self._arch_get("feed_forward_length")
            or (self.tensors["blk.0.ffn_gate.weight"].dims[1] if "blk.0.ffn_gate.weight" in self.tensors else 3 * d)
        )
        vocab = int(
            self._arch_get("vocab_size")
            or (self.tensors["token_embd.weight"].dims[1] if "token_embd.weight" in self.tensors else 248_320)
        )
        hb = int(self.metadata.get("prism.hadamard.block_size", 512 if d <= 2048 else 1024))
        tied = bool(self.metadata.get("prism.hadamard.tied_output", "output.weight" not in self.tensors))
        gdn_v_grouped = bool(self.metadata.get("prism.hadamard.gdn_v_grouped", False))

        hd = int(self._arch_get("ssm.state_size", 128))
        nk = int(self._arch_get("ssm.group_count", 16 if d >= 2048 else max(1, d // hd)))
        if self._arch_get("ssm.time_step_rank") is not None:
            nv = int(self._arch_get("ssm.time_step_rank"))
        elif self._arch_get("ssm.inner_size") is not None:
            nv = int(self._arch_get("ssm.inner_size")) // hd
        else:
            nv = 16 if d <= 2048 else 48
        ck = int(self._arch_get("ssm.conv_kernel", 4))
        interval = int(self._arch_get("full_attention_interval", 4))
        ahd = int(self._arch_get("attention.key_length", 256 if d >= 2048 else 128))
        nh = int(self._arch_get("attention.head_count", 8 if d <= 2048 else 24))
        nkv = int(self._arch_get("attention.head_count_kv", 2 if d <= 2048 else 4))
        rot_dim = int(self._arch_get("rope.dimension_count", 64 if ahd >= 256 else ahd // 4))
        rope_theta = float(self._arch_get("rope.freq_base", 1e7))
        eps = float(self._arch_get("attention.layer_norm_rms_epsilon", 1e-6))

        has_mtp = (
            mtp_bc > 0
            or nextn > 0
            or "mtp.eh_proj.weight" in self.tensors
            or f"blk.{num_layers}.nextn.eh_proj.weight" in self.tensors
            or f"blk.{num_layers}.attn_q.weight" in self.tensors
        )
        mtp_cfg: Optional[MtpHeadConfig] = None
        if has_mtp:
            mtp_attn = AttnMixerMode(
                str(self.metadata.get("prism.algebraic.mtp_attn_mode", AttnMixerMode.SOFTMAX_GQA.value))
            )
            mtp_ffn = FfnMode(str(self.metadata.get("prism.algebraic.mtp_ffn_mode", FfnMode.SWIGLU.value)))
            mtp_rd_raw = self.metadata.get("prism.algebraic.mtp_bpmax_rd")
            mtp_cfg = MtpHeadConfig(
                num_mtp_layers=max(1, mtp_bc or nextn or 1),
                layer_index=num_layers,
                eh_in_dim=2 * d,
                eh_out_dim=d,
                uses_full_attention=True,
                hadamard_block=hb,
                attn_mode=mtp_attn,
                ffn_mode=mtp_ffn,
                bpmax_rd=[float(x) for x in mtp_rd_raw] if mtp_rd_raw is not None else None,
            )

        hadamard_cfg = PrismHadamardConfig(
            version=int(self.metadata.get("prism.hadamard.version", 2 if "prism.hadamard.sign_values" in self.metadata else 1)),
            block_size=hb,
            transform=str(self.metadata.get("prism.hadamard.transform", "normalized-sylvester-walsh-hadamard")),
            axis=str(self.metadata.get("prism.hadamard.axis", "input-last-dimension")),
            sign_mode=self.metadata.get("prism.hadamard.sign_mode"),
            tied_output=tied,
            gdn_v_grouped=gdn_v_grouped,
            weight_names=[str(x) for x in self.metadata.get("prism.hadamard.weight_names", [])],
            inverse_weight_names=[str(x) for x in self.metadata.get("prism.hadamard.inverse_weight_names", [])],
            sign_widths=[int(x) for x in self.metadata.get("prism.hadamard.sign_widths", [])],
            sign_values=[int(x) for x in self.metadata.get("prism.hadamard.sign_values", [])],
        )

        num_full_attn = sum(1 for i in range(num_layers) if interval > 0 and i % interval == interval - 1)
        alg = AlgebraicProfile.stock(num_layers, num_full_attn, nh)
        if "prism.algebraic.version" in self.metadata or "prism.algebraic.stage" in self.metadata:
            alg.version = int(self.metadata.get("prism.algebraic.version", 1))
            alg.stage = str(self.metadata.get("prism.algebraic.stage", "stock"))
            alg.gdn_mixer_mode = GdnMixerMode(
                str(self.metadata.get("prism.algebraic.gdn_mixer_mode", GdnMixerMode.GDN.value))
            )
            alg.attn_mixer_mode = AttnMixerMode(
                str(self.metadata.get("prism.algebraic.attn_mixer_mode", AttnMixerMode.SOFTMAX_GQA.value))
            )
            alg.ffn_mode = FfnMode(str(self.metadata.get("prism.algebraic.ffn_mode", FfnMode.SWIGLU.value)))
            alg.norm_policy = NormPolicyKind(
                str(self.metadata.get("prism.algebraic.norm_policy", NormPolicyKind.ALL_RMSNORM.value))
            )
            alg.chunk_size = int(self.metadata.get("prism.algebraic.chunk_size", 32))
            if "prism.algebraic.anchor_cadence" in self.metadata:
                alg.anchor_cadence = int(self.metadata["prism.algebraic.anchor_cadence"])
            if "prism.algebraic.anchor_barriers" in self.metadata:
                alg.anchor_barriers = [int(x) for x in self.metadata["prism.algebraic.anchor_barriers"]]
            if "prism.algebraic.attn_norm_modes" in self.metadata:
                alg.attn_norm_modes = [NormMode(int(x)) for x in self.metadata["prism.algebraic.attn_norm_modes"]]
            if "prism.algebraic.post_norm_modes" in self.metadata:
                alg.post_norm_modes = [NormMode(int(x)) for x in self.metadata["prism.algebraic.post_norm_modes"]]
            alg.bpmax_shift_c = float(self.metadata.get("prism.algebraic.bpmax_shift_c", 4.0))
            if "prism.algebraic.bpmax_rd" in self.metadata:
                alg.bpmax_rd = [float(x) for x in self.metadata["prism.algebraic.bpmax_rd"]]

        cfg = BonsaiAlgebraicConfig(
            name=str(self.metadata.get("general.name", self.metadata.get("general.architecture", "bonsai"))),
            num_layers=num_layers,
            full_attention_interval=interval,
            hidden_size=d,
            intermediate_size=inter,
            vocab_size=vocab,
            tie_word_embeddings=tied,
            rms_norm_eps=eps,
            hadamard_block=hb,
            group_size=PTQ1_0_BLOCK_ELEMS,
            linear_num_key_heads=nk,
            linear_num_value_heads=nv,
            linear_head_dim=hd,
            linear_conv_kernel_dim=ck,
            gdn_v_grouped=gdn_v_grouped,
            num_attention_heads=nh,
            num_key_value_heads=nkv,
            head_dim=ahd,
            rotary_dim=rot_dim,
            rope_theta=rope_theta,
            mtp=mtp_cfg,
            hadamard=hadamard_cfg,
            algebraic=alg,
        )
        cfg.validate()
        return cfg

    def _tensor_byte_len(self, info: GgufTensorInfo) -> int:
        nelem = 1
        for d in info.dims:
            nelem *= int(d)
        if info.ggml_type == GGML_TYPE_F32:
            return nelem * 4
        if info.ggml_type == GGML_TYPE_F16:
            return nelem * 2
        if info.ggml_type == GGML_TYPE_Q4_0:
            return (nelem // Q4_0_BLOCK_ELEMS) * Q4_0_BLOCK_BYTES
        if info.ggml_type == GGML_TYPE_PTQ1_0:
            return (nelem // PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES
        raise ValueError(f"Unsupported ggml_type={info.ggml_type} for tensor {info.name}")

    def read_raw_tensor(self, f: BinaryIO, name: str) -> Tuple[GgufTensorInfo, bytes]:
        info = self.tensors[name]
        nbytes = self._tensor_byte_len(info)
        f.seek(self.data_start + info.offset)
        return info, _rd_exact(f, nbytes)

    def read_float_tensor(self, f: BinaryIO, name: str) -> np.ndarray:
        info, raw = self.read_raw_tensor(f, name)
        # GGUF dims are `[ne0, ne1, ...]`, where `ne0` is contiguous inner dim => row-major shape is `reversed(dims)`
        shape = tuple(int(d) for d in reversed(info.dims))
        if info.ggml_type == GGML_TYPE_F32:
            return np.frombuffer(raw, dtype="<f4").copy().reshape(shape)
        if info.ggml_type == GGML_TYPE_F16:
            return np.frombuffer(raw, dtype="<f2").astype(np.float32).reshape(shape)
        if info.ggml_type == GGML_TYPE_Q4_0:
            if len(info.dims) != 2:
                raise ValueError(f"Q4_0 tensor {name} expected 2D dims, got {info.dims}")
            return decode_q4_0_blocks(raw, int(info.dims[0]), int(info.dims[1]))
        if info.ggml_type == GGML_TYPE_PTQ1_0:
            trits, scales = decode_ptq1_0_blocks(raw, int(info.dims[0]), int(info.dims[1]))
            return dequantize_ptq1_0_f32(trits, scales)
        raise ValueError(f"Tensor {name} has unsupported ggml_type {info.ggml_type}")

    def read_ptq1_tensor(self, f: BinaryIO, name: str) -> TernaryTensorData:
        info, raw = self.read_raw_tensor(f, name)
        if len(info.dims) != 2:
            raise ValueError(f"Expected 2-D projection tensor {name}, got dims={info.dims}")
        k, n = int(info.dims[0]), int(info.dims[1])
        if info.ggml_type == GGML_TYPE_PTQ1_0:
            trits, scales = decode_ptq1_0_blocks(raw, k, n)
            return TernaryTensorData(trits=trits, scales=scales)
        # Fallback if a projection/MTP weight in GGUF is Q4_0/F16/F32: quantize cleanly to group-128 ternary
        dense = self.read_float_tensor(f, name)
        trits, scales = quantize_fp32_to_ternary_g128(dense)
        return TernaryTensorData(trits=trits, scales=scales)

    def load_checkpoint(self) -> BonsaiCheckpointData:
        cfg = self.to_config()
        ptq1_tensors: Dict[str, TernaryTensorData] = {}
        float_tensors: Dict[str, np.ndarray] = {}
        token_embd_ptq1: Optional[TernaryTensorData] = None
        token_embd_float: Optional[np.ndarray] = None

        with self.path.open("rb") as f:
            emb_info = self.tensors["token_embd.weight"]
            if emb_info.ggml_type == GGML_TYPE_PTQ1_0:
                token_embd_ptq1 = self.read_ptq1_tensor(f, "token_embd.weight")
            else:
                token_embd_float = self.read_float_tensor(f, "token_embd.weight")

            float_tensors["output_norm.weight"] = self.read_float_tensor(f, "output_norm.weight").reshape(-1)
            if "output.weight" in self.tensors:
                out_info = self.tensors["output.weight"]
                if out_info.ggml_type == GGML_TYPE_PTQ1_0:
                    ptq1_tensors["output.weight"] = self.read_ptq1_tensor(f, "output.weight")
                else:
                    float_tensors["output.weight"] = self.read_float_tensor(f, "output.weight")

            for l in range(cfg.num_layers):
                self._load_block_tensors(f, cfg, l, ptq1_tensors, float_tensors)

            if cfg.mtp is not None:
                b = cfg.mtp.layer_index
                for part in ("enorm", "hnorm", "shared_head_norm"):
                    in_blk = f"blk.{b}.nextn.{part}.weight"
                    key = in_blk if in_blk in self.tensors else f"mtp.{part}.weight"
                    if key in self.tensors:
                        float_tensors[f"mtp.{part}.weight"] = self.read_float_tensor(f, key).reshape(-1)
                    elif part == "shared_head_norm":
                        float_tensors["mtp.shared_head_norm.weight"] = float_tensors["output_norm.weight"].copy()
                eh_in_blk = f"blk.{b}.nextn.eh_proj.weight"
                eh_key = eh_in_blk if eh_in_blk in self.tensors else "mtp.eh_proj.weight"
                ptq1_tensors["mtp.eh_proj.weight"] = self.read_ptq1_tensor(f, eh_key)
                self._load_attn_block_tensors(f, b, ptq1_tensors, float_tensors)

        return BonsaiCheckpointData(
            config=cfg,
            ptq1_tensors=ptq1_tensors,
            float_tensors=float_tensors,
            token_embd_ptq1=token_embd_ptq1,
            token_embd_float=token_embd_float,
            extra_metadata={"architecture": self.metadata.get("general.architecture", "qwen35")},
            raw_tokenizer_kvs=list(self.raw_tokenizer_kvs),
        )

    def _load_attn_block_tensors(
        self,
        f: BinaryIO,
        l: int,
        ptq1_tensors: Dict[str, TernaryTensorData],
        float_tensors: Dict[str, np.ndarray],
    ) -> None:
        for fn in ("attn_norm.weight", "attn_q_norm.weight", "attn_k_norm.weight", "post_attention_norm.weight"):
            k = f"blk.{l}.{fn}"
            float_tensors[k] = self.read_float_tensor(f, k).reshape(-1)
        for pn in (
            "attn_q.weight",
            "attn_k.weight",
            "attn_v.weight",
            "attn_output.weight",
            "ffn_gate.weight",
            "ffn_up.weight",
            "ffn_down.weight",
        ):
            k = f"blk.{l}.{pn}"
            ptq1_tensors[k] = self.read_ptq1_tensor(f, k)

    def _load_block_tensors(
        self,
        f: BinaryIO,
        cfg: BonsaiAlgebraicConfig,
        l: int,
        ptq1_tensors: Dict[str, TernaryTensorData],
        float_tensors: Dict[str, np.ndarray],
    ) -> None:
        if cfg.is_full_attention(l):
            self._load_attn_block_tensors(f, l, ptq1_tensors, float_tensors)
            return
        for fn in (
            "attn_norm.weight",
            "post_attention_norm.weight",
            "ssm_a",
            "ssm_dt.bias",
            "ssm_norm.weight",
        ):
            k = f"blk.{l}.{fn}"
            float_tensors[k] = self.read_float_tensor(f, k).reshape(-1)
        for fn2, shape in (
            ("ssm_conv1d.weight", (cfg.qkv_dim, cfg.linear_conv_kernel_dim)),
            ("ssm_alpha.weight", (cfg.linear_num_value_heads, cfg.hidden_size)),
            ("ssm_beta.weight", (cfg.linear_num_value_heads, cfg.hidden_size)),
        ):
            k = f"blk.{l}.{fn2}"
            if k in self.tensors:
                float_tensors[k] = self.read_float_tensor(f, k).reshape(shape)
            else:
                float_tensors[k] = np.zeros(shape, dtype=np.float32)
        for pn in (
            "attn_qkv.weight",
            "attn_gate.weight",
            "ssm_out.weight",
            "ffn_gate.weight",
            "ffn_up.weight",
            "ffn_down.weight",
        ):
            k = f"blk.{l}.{pn}"
            ptq1_tensors[k] = self.read_ptq1_tensor(f, k)


# ---------------------------------------------------------------------------
# GGUF v3 Binary Writer (with `prism.hadamard.*` and `prism.algebraic.*`)
# ---------------------------------------------------------------------------


def _pack_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack("<Q", len(b)) + b


def _pack_kv(key: str, val_type: int, payload: bytes) -> bytes:
    return _pack_str(key) + struct.pack("<I", val_type) + payload


def _kv_u32(key: str, val: int) -> bytes:
    return _pack_kv(key, GGUF_VAL_UINT32, struct.pack("<I", int(val)))


def _kv_i32(key: str, val: int) -> bytes:
    return _pack_kv(key, GGUF_VAL_INT32, struct.pack("<i", int(val)))


def _kv_f32(key: str, val: float) -> bytes:
    return _pack_kv(key, GGUF_VAL_FLOAT32, struct.pack("<f", float(val)))


def _kv_bool(key: str, val: bool) -> bytes:
    return _pack_kv(key, GGUF_VAL_BOOL, struct.pack("<B", 1 if val else 0))


def _kv_str(key: str, val: str) -> bytes:
    return _pack_kv(key, GGUF_VAL_STRING, _pack_str(val))


def _kv_str_arr(key: str, vals: Sequence[str]) -> bytes:
    body = struct.pack("<IQ", GGUF_VAL_STRING, len(vals)) + b"".join(_pack_str(v) for v in vals)
    return _pack_kv(key, GGUF_VAL_ARRAY, body)


def _kv_u32_arr(key: str, vals: Sequence[int]) -> bytes:
    arr = np.asarray(list(vals), dtype="<u4")
    body = struct.pack("<IQ", GGUF_VAL_UINT32, len(arr)) + arr.tobytes()
    return _pack_kv(key, GGUF_VAL_ARRAY, body)


def _kv_i32_arr(key: str, vals: Sequence[int]) -> bytes:
    arr = np.asarray(list(vals), dtype="<i4")
    body = struct.pack("<IQ", GGUF_VAL_INT32, len(arr)) + arr.tobytes()
    return _pack_kv(key, GGUF_VAL_ARRAY, body)


def _kv_i8_arr(key: str, vals: Sequence[int]) -> bytes:
    arr = np.asarray(list(vals), dtype="<i1")
    body = struct.pack("<IQ", GGUF_VAL_INT8, len(arr)) + arr.tobytes()
    return _pack_kv(key, GGUF_VAL_ARRAY, body)


def _kv_f32_arr(key: str, vals: Sequence[float]) -> bytes:
    arr = np.asarray(list(vals), dtype="<f4")
    body = struct.pack("<IQ", GGUF_VAL_FLOAT32, len(arr)) + arr.tobytes()
    return _pack_kv(key, GGUF_VAL_ARRAY, body)


def build_tokenizer_ggml_kvs(
    tokens: Sequence[str],
    merges: Sequence[str] = (),
    model: str = "gpt2",
    pre: str = "qwen35",
    eos_token_id: Optional[int] = None,
    bos_token_id: Optional[int] = None,
    pad_token_id: Optional[int] = None,
    token_type: Optional[Sequence[int]] = None,
    chat_template: Optional[str] = None,
) -> List[Tuple[str, bytes]]:
    """Build serialized `tokenizer.ggml.*` GGUF KV tuples for synthetic checkpoints or custom vocab export."""
    out: List[Tuple[str, bytes]] = [
        ("tokenizer.ggml.model", _kv_str("tokenizer.ggml.model", model)),
        ("tokenizer.ggml.pre", _kv_str("tokenizer.ggml.pre", pre)),
        ("tokenizer.ggml.tokens", _kv_str_arr("tokenizer.ggml.tokens", tokens)),
    ]
    if token_type is not None:
        out.append(("tokenizer.ggml.token_type", _kv_i32_arr("tokenizer.ggml.token_type", token_type)))
    if merges:
        out.append(("tokenizer.ggml.merges", _kv_str_arr("tokenizer.ggml.merges", merges)))
    if eos_token_id is not None:
        out.append(("tokenizer.ggml.eos_token_id", _kv_u32("tokenizer.ggml.eos_token_id", eos_token_id)))
    if bos_token_id is not None:
        out.append(("tokenizer.ggml.bos_token_id", _kv_u32("tokenizer.ggml.bos_token_id", bos_token_id)))
    if pad_token_id is not None:
        out.append(("tokenizer.ggml.padding_token_id", _kv_u32("tokenizer.ggml.padding_token_id", pad_token_id)))
    if chat_template is not None:
        out.append(("tokenizer.chat_template", _kv_str("tokenizer.chat_template", chat_template)))
    return out


def export_ptq1_gguf(ckpt: BonsaiCheckpointData, out_path: Union[str, Path]) -> Path:
    """Write a complete GGUF v3 (`PTQ1_0`) file loadable by `bonsai-model` and `dreggference-node`."""
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    cfg = ckpt.config
    cfg.validate()
    arch = str(ckpt.extra_metadata.get("architecture", "qwen35"))

    kvs: List[bytes] = [
        _kv_str("general.architecture", arch),
        _kv_str("general.name", cfg.name),
        _kv_u32("general.alignment", DEFAULT_ALIGNMENT),
        _kv_u32(f"{arch}.block_count", cfg.num_layers),
        _kv_u32(f"{arch}.embedding_length", cfg.hidden_size),
        _kv_u32(f"{arch}.feed_forward_length", cfg.intermediate_size),
        _kv_u32(f"{arch}.vocab_size", cfg.vocab_size),
        _kv_u32(f"{arch}.full_attention_interval", cfg.full_attention_interval),
        _kv_u32(f"{arch}.attention.head_count", cfg.num_attention_heads),
        _kv_u32(f"{arch}.attention.head_count_kv", cfg.num_key_value_heads),
        _kv_u32(f"{arch}.attention.key_length", cfg.head_dim),
        _kv_u32(f"{arch}.attention.value_length", cfg.head_dim),
        _kv_f32(f"{arch}.attention.layer_norm_rms_epsilon", cfg.rms_norm_eps),
        _kv_f32(f"{arch}.rope.freq_base", cfg.rope_theta),
        _kv_u32(f"{arch}.rope.dimension_count", cfg.rotary_dim),
        _kv_u32(f"{arch}.ssm.conv_kernel", cfg.linear_conv_kernel_dim),
        _kv_u32(f"{arch}.ssm.state_size", cfg.linear_head_dim),
        _kv_u32(f"{arch}.ssm.group_count", cfg.linear_num_key_heads),
        _kv_u32(f"{arch}.ssm.time_step_rank", cfg.linear_num_value_heads),
        _kv_u32(f"{arch}.ssm.inner_size", cfg.val_dim),
    ]
    if cfg.mtp is not None:
        kvs.append(_kv_u32(f"{arch}.mtp_block_count", cfg.mtp.num_mtp_layers))

    # Prism Hadamard metadata
    hm = cfg.hadamard
    kvs.extend(
        [
            _kv_u32("prism.hadamard.version", hm.version),
            _kv_u32("prism.hadamard.block_size", cfg.hadamard_block),
            _kv_str("prism.hadamard.transform", hm.transform),
            _kv_str("prism.hadamard.axis", hm.axis),
            _kv_bool("prism.hadamard.tied_output", cfg.tie_word_embeddings),
            _kv_bool("prism.hadamard.gdn_v_grouped", cfg.gdn_v_grouped),
        ]
    )
    if hm.sign_mode:
        kvs.append(_kv_str("prism.hadamard.sign_mode", hm.sign_mode))
    if hm.weight_names:
        kvs.append(_kv_str_arr("prism.hadamard.weight_names", hm.weight_names))
    if hm.inverse_weight_names:
        kvs.append(_kv_str_arr("prism.hadamard.inverse_weight_names", hm.inverse_weight_names))
    if hm.sign_widths and hm.sign_values:
        kvs.append(_kv_u32_arr("prism.hadamard.sign_widths", hm.sign_widths))
        kvs.append(_kv_i8_arr("prism.hadamard.sign_values", hm.sign_values))

    # Prism Algebraic co-design metadata
    alg = cfg.algebraic
    kvs.extend(
        [
            _kv_u32("prism.algebraic.version", alg.version),
            _kv_str("prism.algebraic.stage", alg.stage),
            _kv_str("prism.algebraic.gdn_mixer_mode", alg.gdn_mixer_mode.value),
            _kv_str("prism.algebraic.attn_mixer_mode", alg.attn_mixer_mode.value),
            _kv_str("prism.algebraic.ffn_mode", alg.ffn_mode.value),
            _kv_str("prism.algebraic.norm_policy", alg.norm_policy.value),
            _kv_u32("prism.algebraic.chunk_size", alg.chunk_size),
            _kv_u32_arr("prism.algebraic.anchor_barriers", alg.anchor_barriers),
            _kv_u32_arr("prism.algebraic.attn_norm_modes", [int(m.value) for m in alg.attn_norm_modes]),
            _kv_u32_arr("prism.algebraic.post_norm_modes", [int(m.value) for m in alg.post_norm_modes]),
            _kv_f32("prism.algebraic.bpmax_shift_c", alg.bpmax_shift_c),
            _kv_f32_arr("prism.algebraic.bpmax_rd", alg.bpmax_rd),
        ]
    )
    if alg.anchor_cadence is not None:
        kvs.append(_kv_u32("prism.algebraic.anchor_cadence", alg.anchor_cadence))
    if cfg.mtp is not None:
        kvs.append(_kv_str("prism.algebraic.mtp_attn_mode", cfg.mtp.attn_mode.value))
        kvs.append(_kv_str("prism.algebraic.mtp_ffn_mode", cfg.mtp.ffn_mode.value))
        if cfg.mtp.bpmax_rd is not None:
            kvs.append(_kv_f32_arr("prism.algebraic.mtp_bpmax_rd", cfg.mtp.bpmax_rd))

    # Preserve verbatim `tokenizer.ggml.*` and `tokenizer.chat_template` KVs from the teacher GGUF
    seen_tok_keys = set()
    for tok_key, raw_kv in ckpt.raw_tokenizer_kvs:
        if tok_key not in seen_tok_keys:
            seen_tok_keys.add(tok_key)
            kvs.append(raw_kv)

    # Assemble ordered tensor payloads
    tensor_entries: List[Tuple[str, Tuple[int, ...], int, bytes]] = []

    def add_ptq1(name: str, td: TernaryTensorData) -> None:
        raw = encode_ptq1_0_blocks(td.trits, td.scales)
        tensor_entries.append((name, (td.cols, td.rows), GGML_TYPE_PTQ1_0, raw))

    def add_f32(name: str, arr: np.ndarray) -> None:
        a = np.asarray(arr, dtype="<f4")
        dims = tuple(int(d) for d in reversed(a.shape))
        tensor_entries.append((name, dims, GGML_TYPE_F32, a.tobytes()))

    if ckpt.token_embd_ptq1 is not None:
        add_ptq1("token_embd.weight", ckpt.token_embd_ptq1)
    elif ckpt.token_embd_float is not None:
        trits, scales = quantize_fp32_to_ternary_g128(ckpt.token_embd_float)
        add_ptq1("token_embd.weight", TernaryTensorData(trits=trits, scales=scales))
    else:
        raise ValueError("Checkpoint missing token_embd")

    add_f32("output_norm.weight", ckpt.float_tensors["output_norm.weight"])
    if not cfg.tie_word_embeddings:
        if "output.weight" in ckpt.ptq1_tensors:
            add_ptq1("output.weight", ckpt.ptq1_tensors["output.weight"])
        elif "output.weight" in ckpt.float_tensors:
            trits, scales = quantize_fp32_to_ternary_g128(ckpt.float_tensors["output.weight"])
            add_ptq1("output.weight", TernaryTensorData(trits=trits, scales=scales))
        else:
            raise ValueError("Untied checkpoint missing output.weight")

    for l in range(cfg.num_layers):
        if cfg.is_full_attention(l):
            for fn in ("attn_norm.weight", "attn_q_norm.weight", "attn_k_norm.weight", "post_attention_norm.weight"):
                add_f32(f"blk.{l}.{fn}", ckpt.float_tensors[f"blk.{l}.{fn}"])
            for pn in (
                "attn_q.weight",
                "attn_k.weight",
                "attn_v.weight",
                "attn_output.weight",
                "ffn_gate.weight",
                "ffn_up.weight",
                "ffn_down.weight",
            ):
                add_ptq1(f"blk.{l}.{pn}", ckpt.ptq1_tensors[f"blk.{l}.{pn}"])
        else:
            for fn in (
                "attn_norm.weight",
                "post_attention_norm.weight",
                "ssm_conv1d.weight",
                "ssm_a",
                "ssm_dt.bias",
                "ssm_alpha.weight",
                "ssm_beta.weight",
                "ssm_norm.weight",
            ):
                add_f32(f"blk.{l}.{fn}", ckpt.float_tensors[f"blk.{l}.{fn}"])
            for pn in (
                "attn_qkv.weight",
                "attn_gate.weight",
                "ssm_out.weight",
                "ffn_gate.weight",
                "ffn_up.weight",
                "ffn_down.weight",
            ):
                add_ptq1(f"blk.{l}.{pn}", ckpt.ptq1_tensors[f"blk.{l}.{pn}"])

    if cfg.mtp is not None:
        b = cfg.mtp.layer_index
        for part in ("enorm", "hnorm", "shared_head_norm"):
            add_f32(f"mtp.{part}.weight", ckpt.float_tensors[f"mtp.{part}.weight"])
        add_ptq1("mtp.eh_proj.weight", ckpt.ptq1_tensors["mtp.eh_proj.weight"])
        for fn in ("attn_norm.weight", "attn_q_norm.weight", "attn_k_norm.weight", "post_attention_norm.weight"):
            add_f32(f"blk.{b}.{fn}", ckpt.float_tensors[f"blk.{b}.{fn}"])
        for pn in (
            "attn_q.weight",
            "attn_k.weight",
            "attn_v.weight",
            "attn_output.weight",
            "ffn_gate.weight",
            "ffn_up.weight",
            "ffn_down.weight",
        ):
            add_ptq1(f"blk.{b}.{pn}", ckpt.ptq1_tensors[f"blk.{b}.{pn}"])

    # Compute aligned offsets
    offsets: List[int] = []
    cur = 0
    for _, _, _, raw in tensor_entries:
        cur = ((cur + DEFAULT_ALIGNMENT - 1) // DEFAULT_ALIGNMENT) * DEFAULT_ALIGNMENT
        offsets.append(cur)
        cur += len(raw)

    with out_path.open("wb") as f:
        f.write(GGUF_MAGIC)
        f.write(struct.pack("<IQQ", GGUF_VERSION, len(tensor_entries), len(kvs)))
        for kv in kvs:
            f.write(kv)
        for (name, dims, gtype, _), off in zip(tensor_entries, offsets):
            f.write(_pack_str(name))
            f.write(struct.pack("<I", len(dims)))
            for d in dims:
                f.write(struct.pack("<Q", d))
            f.write(struct.pack("<IQ", gtype, off))
        pos = f.tell()
        data_start = ((pos + DEFAULT_ALIGNMENT - 1) // DEFAULT_ALIGNMENT) * DEFAULT_ALIGNMENT
        if data_start > pos:
            f.write(b"\x00" * (data_start - pos))
        for (_, _, _, raw), off in zip(tensor_entries, offsets):
            cur_rel = f.tell() - data_start
            if off > cur_rel:
                f.write(b"\x00" * (off - cur_rel))
            f.write(raw)

    return out_path


# ---------------------------------------------------------------------------
# Safetensors + `config.json` Exporter & Loader
# ---------------------------------------------------------------------------


def export_safetensors_bundle(ckpt: BonsaiCheckpointData, out_dir: Union[str, Path]) -> Tuple[Path, Path]:
    """Export `model.safetensors` + `config.json` preserving exact `trits`, FP16 `scales`, and `prism.algebraic.*`."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg = ckpt.config

    st_tensors: Dict[str, torch.Tensor] = {}
    if ckpt.token_embd_ptq1 is not None:
        st_tensors["token_embd.trits"] = torch.from_numpy(ckpt.token_embd_ptq1.trits.copy())
        st_tensors["token_embd.scales"] = torch.from_numpy(ckpt.token_embd_ptq1.scales.astype(np.float16))
    elif ckpt.token_embd_float is not None:
        st_tensors["token_embd.weight"] = torch.from_numpy(ckpt.token_embd_float.astype(np.float32))

    for name, td in ckpt.ptq1_tensors.items():
        stem = name[:-7] if name.endswith(".weight") else name
        st_tensors[f"{stem}.trits"] = torch.from_numpy(td.trits.copy())
        st_tensors[f"{stem}.scales"] = torch.from_numpy(td.scales.astype(np.float16))

    for name, arr in ckpt.float_tensors.items():
        st_tensors[name] = torch.from_numpy(np.asarray(arr, dtype=np.float32).copy())

    config_dict: Dict[str, Any] = {
        "model_type": "bonsai_algebraic",
        "name": cfg.name,
        "tie_word_embeddings": cfg.tie_word_embeddings,
        "gdn_v_grouped": cfg.gdn_v_grouped,
        "quantization": {
            "format": "PTQ1_0",
            "group_size": cfg.group_size,
            "hadamard_block": cfg.hadamard_block,
        },
        "text_config": {
            "hidden_size": cfg.hidden_size,
            "intermediate_size": cfg.intermediate_size,
            "num_hidden_layers": cfg.num_layers,
            "full_attention_interval": cfg.full_attention_interval,
            "vocab_size": cfg.vocab_size,
            "tie_word_embeddings": cfg.tie_word_embeddings,
            "rms_norm_eps": cfg.rms_norm_eps,
            "head_dim": cfg.head_dim,
            "num_attention_heads": cfg.num_attention_heads,
            "num_key_value_heads": cfg.num_key_value_heads,
            "linear_num_key_heads": cfg.linear_num_key_heads,
            "linear_num_value_heads": cfg.linear_num_value_heads,
            "linear_key_head_dim": cfg.linear_head_dim,
            "linear_conv_kernel_dim": cfg.linear_conv_kernel_dim,
            "mtp_num_hidden_layers": cfg.mtp.num_mtp_layers if cfg.mtp is not None else 0,
            "rope_parameters": {
                "partial_rotary_factor": cfg.rotary_dim / float(cfg.head_dim),
                "rope_theta": cfg.rope_theta,
            },
        },
        "prism_hadamard": {
            "version": cfg.hadamard.version,
            "block_size": cfg.hadamard_block,
            "transform": cfg.hadamard.transform,
            "axis": cfg.hadamard.axis,
            "sign_mode": cfg.hadamard.sign_mode,
            "tied_output": cfg.tie_word_embeddings,
            "gdn_v_grouped": cfg.gdn_v_grouped,
            "weight_names": cfg.hadamard.weight_names,
            "inverse_weight_names": cfg.hadamard.inverse_weight_names,
            "sign_widths": cfg.hadamard.sign_widths,
            "sign_values": cfg.hadamard.sign_values,
        },
        "prism_algebraic": {
            "version": cfg.algebraic.version,
            "stage": cfg.algebraic.stage,
            "gdn_mixer_mode": cfg.algebraic.gdn_mixer_mode.value,
            "attn_mixer_mode": cfg.algebraic.attn_mixer_mode.value,
            "ffn_mode": cfg.algebraic.ffn_mode.value,
            "norm_policy": cfg.algebraic.norm_policy.value,
            "chunk_size": cfg.algebraic.chunk_size,
            "anchor_cadence": cfg.algebraic.anchor_cadence,
            "anchor_barriers": cfg.algebraic.anchor_barriers,
            "attn_norm_modes": [int(m.value) for m in cfg.algebraic.attn_norm_modes],
            "post_norm_modes": [int(m.value) for m in cfg.algebraic.post_norm_modes],
            "bpmax_shift_c": cfg.algebraic.bpmax_shift_c,
            "bpmax_rd": cfg.algebraic.bpmax_rd,
            "mtp_attn_mode": cfg.mtp.attn_mode.value if cfg.mtp is not None else None,
            "mtp_ffn_mode": cfg.mtp.ffn_mode.value if cfg.mtp is not None else None,
            "mtp_bpmax_rd": cfg.mtp.bpmax_rd if cfg.mtp is not None else None,
        },
    }

    st_meta = {
        "prism.algebraic.stage": cfg.algebraic.stage,
        "prism.algebraic.gdn_mixer_mode": cfg.algebraic.gdn_mixer_mode.value,
        "prism.algebraic.attn_mixer_mode": cfg.algebraic.attn_mixer_mode.value,
        "prism.algebraic.ffn_mode": cfg.algebraic.ffn_mode.value,
        "prism.algebraic.norm_policy": cfg.algebraic.norm_policy.value,
    }
    st_path = out_dir / "model.safetensors"
    cfg_path = out_dir / "config.json"
    save_safetensors_file(st_tensors, str(st_path), metadata=st_meta)
    cfg_path.write_text(json.dumps(config_dict, indent=2) + "\n", encoding="utf-8")
    return st_path, cfg_path


def load_safetensors_bundle(bundle_dir: Union[str, Path]) -> BonsaiCheckpointData:
    """Reload a `BonsaiCheckpointData` from a directory produced by `export_safetensors_bundle`."""
    bundle_dir = Path(bundle_dir)
    raw_cfg = json.loads((bundle_dir / "config.json").read_text(encoding="utf-8"))
    tc = raw_cfg["text_config"]
    q = raw_cfg.get("quantization", {})
    ph = raw_cfg.get("prism_hadamard", {})
    pa = raw_cfg.get("prism_algebraic", {})

    d = int(tc["hidden_size"])
    num_layers = int(tc["num_hidden_layers"])
    ahd = int(tc["head_dim"])
    rot_dim = int(round(ahd * float(tc["rope_parameters"]["partial_rotary_factor"])))
    hb = int(q.get("hadamard_block", ph.get("block_size", 512)))
    mtp_layers = int(tc.get("mtp_num_hidden_layers", 0))
    mtp_cfg = None
    if mtp_layers > 0:
        mtp_cfg = MtpHeadConfig(
            num_mtp_layers=mtp_layers,
            layer_index=num_layers,
            eh_in_dim=2 * d,
            eh_out_dim=d,
            uses_full_attention=True,
            hadamard_block=hb,
            attn_mode=AttnMixerMode(pa.get("mtp_attn_mode") or AttnMixerMode.SOFTMAX_GQA.value),
            ffn_mode=FfnMode(pa.get("mtp_ffn_mode") or FfnMode.SWIGLU.value),
            bpmax_rd=pa.get("mtp_bpmax_rd"),
        )

    hadamard = PrismHadamardConfig(
        version=int(ph.get("version", 2)),
        block_size=hb,
        transform=str(ph.get("transform", "normalized-sylvester-walsh-hadamard")),
        axis=str(ph.get("axis", "input-last-dimension")),
        sign_mode=ph.get("sign_mode"),
        tied_output=bool(ph.get("tied_output", tc.get("tie_word_embeddings", True))),
        gdn_v_grouped=bool(ph.get("gdn_v_grouped", False)),
        weight_names=list(ph.get("weight_names", [])),
        inverse_weight_names=list(ph.get("inverse_weight_names", [])),
        sign_widths=[int(x) for x in ph.get("sign_widths", [])],
        sign_values=[int(x) for x in ph.get("sign_values", [])],
    )
    alg = AlgebraicProfile(
        version=int(pa.get("version", 1)),
        stage=str(pa.get("stage", "stock")),
        gdn_mixer_mode=GdnMixerMode(pa.get("gdn_mixer_mode", GdnMixerMode.GDN.value)),
        attn_mixer_mode=AttnMixerMode(pa.get("attn_mixer_mode", AttnMixerMode.SOFTMAX_GQA.value)),
        ffn_mode=FfnMode(pa.get("ffn_mode", FfnMode.SWIGLU.value)),
        norm_policy=NormPolicyKind(pa.get("norm_policy", NormPolicyKind.ALL_RMSNORM.value)),
        chunk_size=int(pa.get("chunk_size", 32)),
        anchor_cadence=int(pa["anchor_cadence"]) if pa.get("anchor_cadence") is not None else None,
        anchor_barriers=[int(x) for x in pa.get("anchor_barriers", [])],
        attn_norm_modes=[NormMode(int(x)) for x in pa.get("attn_norm_modes", [])],
        post_norm_modes=[NormMode(int(x)) for x in pa.get("post_norm_modes", [])],
        bpmax_shift_c=float(pa.get("bpmax_shift_c", 4.0)),
        bpmax_rd=[float(x) for x in pa.get("bpmax_rd", [])],
    )
    cfg = BonsaiAlgebraicConfig(
        name=str(raw_cfg.get("name", "bonsai")),
        num_layers=num_layers,
        full_attention_interval=int(tc["full_attention_interval"]),
        hidden_size=d,
        intermediate_size=int(tc["intermediate_size"]),
        vocab_size=int(tc["vocab_size"]),
        tie_word_embeddings=bool(tc["tie_word_embeddings"]),
        rms_norm_eps=float(tc["rms_norm_eps"]),
        hadamard_block=hb,
        group_size=int(q.get("group_size", 128)),
        linear_num_key_heads=int(tc["linear_num_key_heads"]),
        linear_num_value_heads=int(tc["linear_num_value_heads"]),
        linear_head_dim=int(tc["linear_key_head_dim"]),
        linear_conv_kernel_dim=int(tc["linear_conv_kernel_dim"]),
        gdn_v_grouped=bool(raw_cfg.get("gdn_v_grouped", False)),
        num_attention_heads=int(tc["num_attention_heads"]),
        num_key_value_heads=int(tc["num_key_value_heads"]),
        head_dim=ahd,
        rotary_dim=rot_dim,
        rope_theta=float(tc["rope_parameters"]["rope_theta"]),
        mtp=mtp_cfg,
        hadamard=hadamard,
        algebraic=alg,
    )

    st = load_safetensors_file(str(bundle_dir / "model.safetensors"))
    ptq1_tensors: Dict[str, TernaryTensorData] = {}
    float_tensors: Dict[str, np.ndarray] = {}
    token_embd_ptq1: Optional[TernaryTensorData] = None
    token_embd_float: Optional[np.ndarray] = None

    if "token_embd.trits" in st:
        token_embd_ptq1 = TernaryTensorData(
            trits=st["token_embd.trits"].cpu().numpy().astype(np.int8),
            scales=st["token_embd.scales"].cpu().numpy().astype(np.float32),
        )
    elif "token_embd.weight" in st:
        token_embd_float = st["token_embd.weight"].cpu().numpy().astype(np.float32)

    for k, v in st.items():
        if k.startswith("token_embd."):
            continue
        if k.endswith(".trits"):
            stem = k[:-6]
            ptq1_tensors[f"{stem}.weight"] = TernaryTensorData(
                trits=v.cpu().numpy().astype(np.int8),
                scales=st[f"{stem}.scales"].cpu().numpy().astype(np.float32),
            )
        elif k.endswith(".scales"):
            continue
        else:
            float_tensors[k] = v.cpu().numpy().astype(np.float32)

    return BonsaiCheckpointData(
        config=cfg,
        ptq1_tensors=ptq1_tensors,
        float_tensors=float_tensors,
        token_embd_ptq1=token_embd_ptq1,
        token_embd_float=token_embd_float,
    )


# ---------------------------------------------------------------------------
# Deterministic Synthetic `tiny_test` (4L, D=256) & `2B`-Shaped GGUF Generator
# ---------------------------------------------------------------------------


def build_synthetic_checkpoint(
    preset: str = "tiny_test",
    with_mtp: bool = False,
    seed: int = 42,
    num_layers_override: Optional[int] = None,
    vocab_size_override: Optional[int] = None,
) -> BonsaiCheckpointData:
    """Create a deterministic, numerically well-conditioned synthetic Bonsai `PTQ1_0` checkpoint."""
    rng = np.random.default_rng(seed)
    if preset == "tiny_test":
        cfg = BonsaiAlgebraicConfig.tiny_test(with_mtp=with_mtp)
    elif preset in ("2b", "bonsai_2b"):
        cfg = BonsaiAlgebraicConfig.bonsai_2b(with_mtp=with_mtp)
    elif preset in ("27b", "bonsai_27b"):
        cfg = BonsaiAlgebraicConfig.bonsai_27b()
    else:
        raise ValueError(f"Unknown preset {preset!r} (expected 'tiny_test', '2b', or '27b')")

    if num_layers_override is not None:
        cfg.num_layers = int(num_layers_override)
        if cfg.mtp is not None:
            cfg.mtp.layer_index = cfg.num_layers
    if vocab_size_override is not None:
        cfg.vocab_size = int(vocab_size_override)
    cfg.algebraic = AlgebraicProfile.stock(
        cfg.num_layers,
        cfg.num_full_attention_layers,
        cfg.num_attention_heads,
    )
    cfg.validate()

    # Deterministic explicit Hadamard signs for every distinct input width
    widths = cfg.distinct_projection_input_widths()
    sign_values: List[int] = []
    for w in widths:
        s = rng.choice(np.array([-1, 1], dtype=np.int8), size=w)
        sign_values.extend(int(v) for v in s)
    cfg.hadamard.sign_widths = widths
    cfg.hadamard.sign_values = sign_values

    def rand_ptq1(rows: int, cols: int, std: Optional[float] = None) -> TernaryTensorData:
        s = std if std is not None else (0.8 / math.sqrt(float(cols)))
        trits = rng.choice(np.array([-1, 0, 1], dtype=np.int8), size=(rows, cols), p=[0.3, 0.4, 0.3])
        kb = cols // PTQ1_0_BLOCK_ELEMS
        scales = (rng.uniform(0.65, 1.35, size=(rows, kb)) * s).astype("<f2").astype(np.float32)
        return TernaryTensorData(trits=trits, scales=scales)

    d = cfg.hidden_size
    inter = cfg.intermediate_size
    ptq1_tensors: Dict[str, TernaryTensorData] = {}
    float_tensors: Dict[str, np.ndarray] = {}

    token_embd_ptq1 = rand_ptq1(cfg.vocab_size, d, std=1.0 / math.sqrt(float(d)))
    float_tensors["output_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
    if not cfg.tie_word_embeddings:
        ptq1_tensors["output.weight"] = rand_ptq1(cfg.vocab_size, d)

    def populate_attn_block(l: int) -> None:
        float_tensors[f"blk.{l}.attn_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
        float_tensors[f"blk.{l}.attn_q_norm.weight"] = rng.uniform(0.85, 1.15, size=(cfg.head_dim,)).astype(np.float32)
        float_tensors[f"blk.{l}.attn_k_norm.weight"] = rng.uniform(0.85, 1.15, size=(cfg.head_dim,)).astype(np.float32)
        float_tensors[f"blk.{l}.post_attention_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
        ptq1_tensors[f"blk.{l}.attn_q.weight"] = rand_ptq1(cfg.attn_q_rows, d)
        ptq1_tensors[f"blk.{l}.attn_k.weight"] = rand_ptq1(cfg.attn_kv_dim, d)
        ptq1_tensors[f"blk.{l}.attn_v.weight"] = rand_ptq1(cfg.attn_kv_dim, d)
        ptq1_tensors[f"blk.{l}.attn_output.weight"] = rand_ptq1(d, cfg.attn_o_dim)
        ptq1_tensors[f"blk.{l}.ffn_gate.weight"] = rand_ptq1(inter, d)
        ptq1_tensors[f"blk.{l}.ffn_up.weight"] = rand_ptq1(inter, d)
        ptq1_tensors[f"blk.{l}.ffn_down.weight"] = rand_ptq1(d, inter)

    for l in range(cfg.num_layers):
        if cfg.is_full_attention(l):
            populate_attn_block(l)
        else:
            nv = cfg.linear_num_value_heads
            hd = cfg.linear_head_dim
            ck = cfg.linear_conv_kernel_dim
            qkv_d = cfg.qkv_dim
            float_tensors[f"blk.{l}.attn_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
            float_tensors[f"blk.{l}.post_attention_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
            conv = rng.normal(0.0, 0.15, size=(qkv_d, ck)).astype(np.float32)
            conv[:, -1] += 0.65
            float_tensors[f"blk.{l}.ssm_conv1d.weight"] = conv
            # In GGUF, `ssm_a` is negative decay factor `-exp(A_log)`!
            float_tensors[f"blk.{l}.ssm_a"] = (-rng.uniform(0.15, 0.85, size=(nv,))).astype(np.float32)
            float_tensors[f"blk.{l}.ssm_dt.bias"] = rng.uniform(-1.5, -0.3, size=(nv,)).astype(np.float32)
            float_tensors[f"blk.{l}.ssm_alpha.weight"] = rng.normal(
                0.0, 0.5 / math.sqrt(float(d)), size=(nv, d)
            ).astype(np.float32)
            float_tensors[f"blk.{l}.ssm_beta.weight"] = rng.normal(
                0.0, 0.5 / math.sqrt(float(d)), size=(nv, d)
            ).astype(np.float32)
            float_tensors[f"blk.{l}.ssm_norm.weight"] = rng.uniform(0.85, 1.15, size=(hd,)).astype(np.float32)
            ptq1_tensors[f"blk.{l}.attn_qkv.weight"] = rand_ptq1(qkv_d, d)
            ptq1_tensors[f"blk.{l}.attn_gate.weight"] = rand_ptq1(cfg.val_dim, d)
            ptq1_tensors[f"blk.{l}.ssm_out.weight"] = rand_ptq1(d, cfg.val_dim)
            ptq1_tensors[f"blk.{l}.ffn_gate.weight"] = rand_ptq1(inter, d)
            ptq1_tensors[f"blk.{l}.ffn_up.weight"] = rand_ptq1(inter, d)
            ptq1_tensors[f"blk.{l}.ffn_down.weight"] = rand_ptq1(d, inter)

    if cfg.mtp is not None:
        b = cfg.mtp.layer_index
        float_tensors["mtp.enorm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
        float_tensors["mtp.hnorm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
        float_tensors["mtp.shared_head_norm.weight"] = rng.uniform(0.85, 1.15, size=(d,)).astype(np.float32)
        ptq1_tensors["mtp.eh_proj.weight"] = rand_ptq1(d, 2 * d)
        populate_attn_block(b)

    return BonsaiCheckpointData(
        config=cfg,
        ptq1_tensors=ptq1_tensors,
        float_tensors=float_tensors,
        token_embd_ptq1=token_embd_ptq1,
    )


def generate_synthetic_gguf(
    out_path: Union[str, Path],
    preset: str = "tiny_test",
    with_mtp: bool = False,
    seed: int = 42,
    num_layers_override: Optional[int] = None,
    vocab_size_override: Optional[int] = None,
) -> Path:
    ckpt = build_synthetic_checkpoint(
        preset=preset,
        with_mtp=with_mtp,
        seed=seed,
        num_layers_override=num_layers_override,
        vocab_size_override=vocab_size_override,
    )
    return export_ptq1_gguf(ckpt, out_path)


def main_synth(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Generate deterministic synthetic Bonsai PTQ1_0 GGUF test files.")
    parser.add_argument("--out", required=True, help="Output GGUF file path")
    parser.add_argument("--preset", default="tiny_test", choices=["tiny_test", "2b", "27b"])
    parser.add_argument("--with-mtp", action="store_true", help="Include blk.{L} MTP head")
    parser.add_argument("--num-layers", type=int, default=None, help="Optional layer count override (e.g. 4 for fast 2B-shaped smoke)")
    parser.add_argument("--vocab-size", type=int, default=None, help="Optional vocab size override")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args(argv)
    p = generate_synthetic_gguf(
        args.out,
        preset=args.preset,
        with_mtp=args.with_mtp,
        seed=args.seed,
        num_layers_override=args.num_layers,
        vocab_size_override=args.vocab_size,
    )
    print(f"Wrote synthetic {args.preset} PTQ1_0 GGUF to {p} ({p.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main_synth())
