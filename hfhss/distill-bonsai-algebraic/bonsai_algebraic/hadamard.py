"""Exact radix-4/radix-2 Sylvester Walsh-Hadamard transforms matching `bonsai_model::hadamard` bit-for-bit."""

from __future__ import annotations

import math
from typing import Optional

import numpy as np
import torch


def _check_block(last_dim: int, block_size: int) -> None:
    if block_size < 2 or (block_size & (block_size - 1)) != 0:
        raise ValueError(f"Hadamard block_size {block_size} must be a power of 2 >= 2")
    if last_dim % block_size != 0:
        raise ValueError(f"last_dim {last_dim} is not divisible by block_size {block_size}")


def fwht_butterflies_torch(x: torch.Tensor, block_size: int) -> torch.Tensor:
    """Unnormalized blockwise Sylvester Walsh-Hadamard transform using the exact radix-4 stage grouping of `hadamard.rs`."""
    k = x.shape[-1]
    _check_block(k, block_size)
    orig_shape = x.shape
    v = x.reshape(-1, k // block_size, block_size)
    h = 1
    while 4 * h <= block_size:
        quad = v.reshape(v.shape[0], v.shape[1], block_size // (4 * h), 4, h)
        q0 = quad[:, :, :, 0, :]
        q1 = quad[:, :, :, 1, :]
        q2 = quad[:, :, :, 2, :]
        q3 = quad[:, :, :, 3, :]
        s0 = q0 + q1
        d0 = q0 - q1
        s1 = q2 + q3
        d1 = q2 - q3
        v = torch.cat([s0 + s1, d0 + d1, s0 - s1, d0 - d1], dim=-1).reshape(
            v.shape[0], v.shape[1], block_size
        )
        h <<= 2
    if h < block_size:
        pair = v.reshape(v.shape[0], v.shape[1], block_size // (2 * h), 2, h)
        a = pair[:, :, :, 0, :]
        b = pair[:, :, :, 1, :]
        v = torch.cat([a + b, a - b], dim=-1).reshape(v.shape[0], v.shape[1], block_size)
    return v.reshape(orig_shape)


def signed_fwht_torch(
    x: torch.Tensor,
    signs: Optional[torch.Tensor],
    block_size: int,
) -> torch.Tensor:
    """Forward orthonormal signed FWHT: `H_B(signs * x) / sqrt(B)`, differentiable w.r.t. `x`."""
    orig_dtype = x.dtype
    work_dtype = torch.float32 if orig_dtype in (torch.float16, torch.bfloat16) else orig_dtype
    v = x.to(work_dtype)
    if signs is not None:
        v = v * signs.to(device=v.device, dtype=work_dtype)
    v = fwht_butterflies_torch(v, block_size)
    scale_f32 = float(np.float32(1.0) / np.float32(np.sqrt(np.float32(block_size))))
    scale = scale_f32 if work_dtype == torch.float32 else (1.0 / math.sqrt(float(block_size)))
    v = v * torch.tensor(scale, dtype=work_dtype, device=v.device)
    return v.to(orig_dtype)


def inverse_signed_fwht_torch(
    x: torch.Tensor,
    signs: Optional[torch.Tensor],
    block_size: int,
) -> torch.Tensor:
    """Inverse orthonormal signed FWHT: `signs * (H_B(x) / sqrt(B))`."""
    orig_dtype = x.dtype
    work_dtype = torch.float32 if orig_dtype in (torch.float16, torch.bfloat16) else orig_dtype
    v = x.to(work_dtype)
    v = fwht_butterflies_torch(v, block_size)
    scale_f32 = float(np.float32(1.0) / np.float32(np.sqrt(np.float32(block_size))))
    scale = scale_f32 if work_dtype == torch.float32 else (1.0 / math.sqrt(float(block_size)))
    v = v * torch.tensor(scale, dtype=work_dtype, device=v.device)
    if signs is not None:
        v = v * signs.to(device=v.device, dtype=work_dtype)
    return v.to(orig_dtype)


def signed_fwht_numpy(
    x: np.ndarray,
    signs: Optional[np.ndarray],
    block_size: int,
) -> np.ndarray:
    """NumPy float32 forward orthonormal signed FWHT matching `signed_fwht_f32` in `hadamard.rs`."""
    arr = np.asarray(x, dtype=np.float32).copy()
    k = arr.shape[-1]
    _check_block(k, block_size)
    if signs is not None:
        arr *= np.asarray(signs, dtype=np.float32)
    orig_shape = arr.shape
    v = arr.reshape(-1, k // block_size, block_size)
    h = 1
    while 4 * h <= block_size:
        quad = v.reshape(v.shape[0], v.shape[1], block_size // (4 * h), 4, h)
        q0 = quad[:, :, :, 0, :]
        q1 = quad[:, :, :, 1, :]
        q2 = quad[:, :, :, 2, :]
        q3 = quad[:, :, :, 3, :]
        s0 = q0 + q1
        d0 = q0 - q1
        s1 = q2 + q3
        d1 = q2 - q3
        v = np.concatenate([s0 + s1, d0 + d1, s0 - s1, d0 - d1], axis=-1).reshape(
            v.shape[0], v.shape[1], block_size
        )
        h <<= 2
    if h < block_size:
        pair = v.reshape(v.shape[0], v.shape[1], block_size // (2 * h), 2, h)
        a = pair[:, :, :, 0, :]
        b = pair[:, :, :, 1, :]
        v = np.concatenate([a + b, a - b], axis=-1).reshape(v.shape[0], v.shape[1], block_size)
    scale = np.float32(1.0 / np.float32(np.sqrt(np.float32(block_size))))
    v *= scale
    return v.reshape(orig_shape)


def inverse_signed_fwht_numpy(
    x: np.ndarray,
    signs: Optional[np.ndarray],
    block_size: int,
) -> np.ndarray:
    """NumPy float32 inverse orthonormal signed FWHT: `signs * (H_B(x) / sqrt(B))`."""
    v = signed_fwht_numpy(x, None, block_size)
    if signs is not None:
        v *= np.asarray(signs, dtype=np.float32)
    return v
