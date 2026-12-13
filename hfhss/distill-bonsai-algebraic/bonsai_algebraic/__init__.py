"""`bonsai_algebraic`: 3-Stage Co-Design PyTorch QAT Distillation & `PTQ1_0` GGUF Suite for `Bonsai-2B-Algebraic3`."""

from __future__ import annotations

from typing import Any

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
from .hadamard import (
    inverse_signed_fwht_numpy,
    inverse_signed_fwht_torch,
    signed_fwht_numpy,
    signed_fwht_torch,
)
from .model import (
    BonsaiAlgebraicModel,
    BonsaiDecoderLayer,
    BonsaiFfn,
    BonsaiMtpHead,
    ChunkedPowerRetentionState,
    FullAttnOrBpMaxMixer,
    GdnOrPowerRetentionMixer,
    HadamardTernaryLinear,
    TaperNorm,
    spow2_features_torch,
    ste_quantize_ternary_g128,
)

_LAZY_EXPORTS = {
    # gguf_io
    "BonsaiCheckpointData": ".gguf_io",
    "BonsaiGgufReader": ".gguf_io",
    "TernaryTensorData": ".gguf_io",
    "build_synthetic_checkpoint": ".gguf_io",
    "decode_ptq1_0_blocks": ".gguf_io",
    "decode_q4_0_blocks": ".gguf_io",
    "encode_ptq1_0_blocks": ".gguf_io",
    "encode_q4_0_blocks": ".gguf_io",
    "export_ptq1_gguf": ".gguf_io",
    "export_safetensors_bundle": ".gguf_io",
    "generate_synthetic_gguf": ".gguf_io",
    "load_safetensors_bundle": ".gguf_io",
    # distill
    "DistillConfig": ".distill",
    "StageReport": ".distill",
    "TokenBatchStream": ".distill",
    "run_distillation_pipeline": ".distill",
    "run_stage1_tapernorm_bilinear": ".distill",
    "run_stage2_algebraic3": ".distill",
    "run_stage3_mtp_head": ".distill",
    # eval_suite
    "EvalMetrics": ".eval_suite",
    "audit_algebraic_operators": ".eval_suite",
    "evaluate_model": ".eval_suite",
    "greedy_generate": ".eval_suite",
    "speculative_generate_mtp": ".eval_suite",
    # verify_parity
    "reference_forward_numpy": ".verify_parity",
    "verify_gguf_parity": ".verify_parity",
}


def __getattr__(name: str) -> Any:
    if name in _LAZY_EXPORTS:
        import importlib

        mod = importlib.import_module(_LAZY_EXPORTS[name], __name__)
        return getattr(mod, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "AlgebraicProfile",
    "AttnMixerMode",
    "BonsaiAlgebraicConfig",
    "BonsaiAlgebraicModel",
    "BonsaiCheckpointData",
    "BonsaiDecoderLayer",
    "BonsaiFfn",
    "BonsaiGgufReader",
    "BonsaiMtpHead",
    "ChunkedPowerRetentionState",
    "DistillConfig",
    "EvalMetrics",
    "FfnMode",
    "FullAttnOrBpMaxMixer",
    "GdnMixerMode",
    "GdnOrPowerRetentionMixer",
    "HadamardTernaryLinear",
    "MtpHeadConfig",
    "NormMode",
    "NormPolicyKind",
    "PrismHadamardConfig",
    "StageReport",
    "TaperNorm",
    "TernaryTensorData",
    "TokenBatchStream",
    "audit_algebraic_operators",
    "build_synthetic_checkpoint",
    "decode_ptq1_0_blocks",
    "decode_q4_0_blocks",
    "encode_ptq1_0_blocks",
    "encode_q4_0_blocks",
    "evaluate_model",
    "export_ptq1_gguf",
    "export_safetensors_bundle",
    "generate_synthetic_gguf",
    "greedy_generate",
    "inverse_signed_fwht_numpy",
    "inverse_signed_fwht_torch",
    "load_safetensors_bundle",
    "reference_forward_numpy",
    "run_distillation_pipeline",
    "run_stage1_tapernorm_bilinear",
    "run_stage2_algebraic3",
    "run_stage3_mtp_head",
    "signed_fwht_numpy",
    "signed_fwht_torch",
    "speculative_generate_mtp",
    "spow2_features_torch",
    "ste_quantize_ternary_g128",
    "verify_gguf_parity",
]
