"""Architectural and 3-stage algebraic co-design configurations for Ternary Bonsai 2.5 (2B, 27B, and TinyTest)."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Dict, List, Optional, Sequence


class GdnMixerMode(str, Enum):
    """Mixer operator for linear-attention (`i % full_attention_interval != interval - 1`) layers."""

    GDN = "gdn"
    CHUNKED_POWER_RETENTION_P2 = "chunked_power_retention_p2"


class AttnMixerMode(str, Enum):
    """Mixer operator for full-GQA (`i % full_attention_interval == interval - 1`) layers."""

    SOFTMAX_GQA = "softmax_gqa"
    BPMAX_P4 = "bpmax_p4"


class FfnMode(str, Enum):
    """Feed-forward activation operator across trunk and MTP blocks."""

    SWIGLU = "swiglu"
    BILINEAR_GLU = "bilinear_glu"


class NormMode(int, Enum):
    """Per-site normalization mode (`0` = 0-homogeneous RMSNorm, `1` = folded linear diagonal `x * w`, `2` = pure identity)."""

    RMS_NORM = 0
    IDENTITY_SCALE = 1
    IDENTITY = 2


class NormPolicyKind(str, Enum):
    """High-level normalization policy across trunk blocks."""

    ALL_RMSNORM = "all_rmsnorm"
    PERIODIC_ANCHORS = "periodic_anchors"


@dataclass
class MtpHeadConfig:
    """Multi-Token Prediction (`blk.{num_layers}`) 1-layer speculative draft head configuration."""

    num_mtp_layers: int = 1
    layer_index: int = 24
    eh_in_dim: int = 4096
    eh_out_dim: int = 2048
    uses_full_attention: bool = True
    hadamard_block: int = 512
    attn_mode: AttnMixerMode = AttnMixerMode.SOFTMAX_GQA
    ffn_mode: FfnMode = FfnMode.SWIGLU
    bpmax_rd: Optional[List[float]] = None

    @classmethod
    def bonsai_2b(
        cls,
        attn_mode: AttnMixerMode = AttnMixerMode.SOFTMAX_GQA,
        ffn_mode: FfnMode = FfnMode.SWIGLU,
    ) -> "MtpHeadConfig":
        return cls(
            num_mtp_layers=1,
            layer_index=24,
            eh_in_dim=4096,
            eh_out_dim=2048,
            uses_full_attention=True,
            hadamard_block=512,
            attn_mode=attn_mode,
            ffn_mode=ffn_mode,
        )

    @classmethod
    def bonsai_27b(
        cls,
        attn_mode: AttnMixerMode = AttnMixerMode.SOFTMAX_GQA,
        ffn_mode: FfnMode = FfnMode.SWIGLU,
    ) -> "MtpHeadConfig":
        return cls(
            num_mtp_layers=1,
            layer_index=64,
            eh_in_dim=10240,
            eh_out_dim=5120,
            uses_full_attention=True,
            hadamard_block=1024,
            attn_mode=attn_mode,
            ffn_mode=ffn_mode,
        )

    @classmethod
    def tiny_test(
        cls,
        attn_mode: AttnMixerMode = AttnMixerMode.SOFTMAX_GQA,
        ffn_mode: FfnMode = FfnMode.SWIGLU,
    ) -> "MtpHeadConfig":
        return cls(
            num_mtp_layers=1,
            layer_index=4,
            eh_in_dim=512,
            eh_out_dim=256,
            uses_full_attention=True,
            hadamard_block=128,
            attn_mode=attn_mode,
            ffn_mode=ffn_mode,
        )

    def gguf_tensor_names(self) -> List[str]:
        b = self.layer_index
        return [
            "mtp.enorm.weight",
            "mtp.hnorm.weight",
            "mtp.eh_proj.weight",
            "mtp.shared_head_norm.weight",
            f"blk.{b}.attn_norm.weight",
            f"blk.{b}.attn_q.weight",
            f"blk.{b}.attn_k.weight",
            f"blk.{b}.attn_v.weight",
            f"blk.{b}.attn_output.weight",
            f"blk.{b}.attn_q_norm.weight",
            f"blk.{b}.attn_k_norm.weight",
            f"blk.{b}.post_attention_norm.weight",
            f"blk.{b}.ffn_gate.weight",
            f"blk.{b}.ffn_up.weight",
            f"blk.{b}.ffn_down.weight",
        ]


@dataclass
class PrismHadamardConfig:
    """Exact mirror of `PrismHadamardMeta` in `dreggference-node/src/gguf_import.rs`."""

    version: int = 2
    block_size: int = 512
    transform: str = "normalized-sylvester-walsh-hadamard"
    axis: str = "input-last-dimension"
    sign_mode: Optional[str] = "explicit"
    tied_output: bool = True
    gdn_v_grouped: bool = False
    weight_names: List[str] = field(default_factory=list)
    inverse_weight_names: List[str] = field(default_factory=lambda: ["token_embd.weight"])
    sign_widths: List[int] = field(default_factory=list)
    sign_values: List[int] = field(default_factory=list)

    def signs_by_width(self) -> Dict[int, List[int]]:
        out: Dict[int, List[int]] = {}
        off = 0
        for w in self.sign_widths:
            end = off + w
            if end <= len(self.sign_values):
                out[int(w)] = [int(v) for v in self.sign_values[off:end]]
            off = end
        return out

    def signs_for_width(self, width: int) -> List[int]:
        table = self.signs_by_width()
        if width in table:
            return table[width]
        return [1] * width

    def is_rotated(self, tensor_name: str) -> bool:
        if not self.weight_names:
            return tensor_name.startswith("blk.") or tensor_name.startswith("mtp.")
        return tensor_name in self.weight_names

    def is_inverse_rotated(self, tensor_name: str) -> bool:
        return tensor_name in self.inverse_weight_names


@dataclass
class AlgebraicProfile:
    """Serialization-ready `prism.algebraic.*` co-design descriptor shared by Python and Rust `bonsai-model`."""

    version: int = 1
    stage: str = "stock"
    gdn_mixer_mode: GdnMixerMode = GdnMixerMode.GDN
    attn_mixer_mode: AttnMixerMode = AttnMixerMode.SOFTMAX_GQA
    ffn_mode: FfnMode = FfnMode.SWIGLU
    norm_policy: NormPolicyKind = NormPolicyKind.ALL_RMSNORM
    chunk_size: int = 32
    anchor_cadence: Optional[int] = None
    anchor_barriers: List[int] = field(default_factory=list)
    attn_norm_modes: List[NormMode] = field(default_factory=list)
    post_norm_modes: List[NormMode] = field(default_factory=list)
    bpmax_shift_c: float = 4.0
    bpmax_rd: List[float] = field(default_factory=list)

    @classmethod
    def stock(cls, num_layers: int, num_full_attn_layers: int, num_attn_heads: int) -> "AlgebraicProfile":
        return cls(
            version=1,
            stage="stock",
            gdn_mixer_mode=GdnMixerMode.GDN,
            attn_mixer_mode=AttnMixerMode.SOFTMAX_GQA,
            ffn_mode=FfnMode.SWIGLU,
            norm_policy=NormPolicyKind.ALL_RMSNORM,
            chunk_size=32,
            anchor_barriers=list(range(num_layers)),
            attn_norm_modes=[NormMode.RMS_NORM] * num_layers,
            post_norm_modes=[NormMode.RMS_NORM] * num_layers,
            bpmax_shift_c=4.0,
            bpmax_rd=[16.0] * (num_full_attn_layers * num_attn_heads),
        )

    @classmethod
    def anchor_barriers_for_cadence(cls, num_layers: int, anchor_cadence: int) -> List[int]:
        """Compute 0-homogeneous scale-anchor barrier layer indices for a given cadence (e.g. `4` -> `[3,7,11,15,19,23]`, `8` -> `[7,15,23]` on 24L 2B)."""
        if anchor_cadence < 1:
            raise ValueError(f"anchor_cadence must be >= 1, got {anchor_cadence}")
        if num_layers <= 0:
            return []
        barriers = [i for i in range(anchor_cadence - 1, num_layers, anchor_cadence)]
        if not barriers or barriers[-1] != num_layers - 1:
            barriers.append(num_layers - 1)
        return sorted(set(barriers))

    @classmethod
    def default_anchor_barriers(cls, num_layers: int, anchor_cadence: Optional[int] = None) -> List[int]:
        """Default 0-homogeneous scale-anchor barrier indices (`[7, 15, 23]` for cadence 8, `[3, 7, 11, 15, 19, 23]` for cadence 4 on 24L Bonsai-2B)."""
        if anchor_cadence is not None:
            return cls.anchor_barriers_for_cadence(num_layers, anchor_cadence)
        if num_layers == 24:
            return [7, 15, 23]
        if num_layers == 64:
            return [7, 15, 23, 31, 39, 47, 55, 63]
        if num_layers <= 4:
            return [max(0, num_layers // 2 - 1), num_layers - 1]
        step = max(1, num_layers // 3)
        barriers = [i for i in range(step - 1, num_layers, step)]
        if not barriers or barriers[-1] != num_layers - 1:
            barriers.append(num_layers - 1)
        return sorted(set(barriers))

    def apply_periodic_anchors(
        self,
        num_layers: int,
        anchor_barriers: Optional[Sequence[int]] = None,
        folded_mode: NormMode = NormMode.IDENTITY_SCALE,
        anchor_cadence: Optional[int] = None,
    ) -> None:
        """Configure periodic 0-homogeneous RMSNorm barriers (`45/48` folded at cadence 8 or `42/48` folded at cadence 4 on 24L Bonsai-2B)."""
        if anchor_cadence is not None:
            self.anchor_cadence = int(anchor_cadence)
        anchors = sorted(
            set(
                anchor_barriers
                if anchor_barriers is not None
                else self.default_anchor_barriers(num_layers, anchor_cadence=anchor_cadence)
            )
        )
        self.norm_policy = NormPolicyKind.PERIODIC_ANCHORS
        self.anchor_barriers = [int(a) for a in anchors if 0 <= int(a) < num_layers]
        anchor_set = set(self.anchor_barriers)
        self.attn_norm_modes = [folded_mode] * num_layers
        self.post_norm_modes = [
            NormMode.RMS_NORM if l in anchor_set else folded_mode for l in range(num_layers)
        ]


@dataclass
class BonsaiAlgebraicConfig:
    """Complete model + algebraic co-design configuration matching `bonsai_model::BonsaiConfig`."""

    name: str
    num_layers: int
    full_attention_interval: int
    hidden_size: int
    intermediate_size: int
    vocab_size: int
    tie_word_embeddings: bool
    rms_norm_eps: float
    hadamard_block: int
    group_size: int
    linear_num_key_heads: int
    linear_num_value_heads: int
    linear_head_dim: int
    linear_conv_kernel_dim: int
    gdn_v_grouped: bool
    num_attention_heads: int
    num_key_value_heads: int
    head_dim: int
    rotary_dim: int
    rope_theta: float
    mtp: Optional[MtpHeadConfig] = None
    hadamard: PrismHadamardConfig = field(default_factory=PrismHadamardConfig)
    algebraic: AlgebraicProfile = field(default_factory=AlgebraicProfile)
    anchor_cadence: Optional[int] = None

    def __post_init__(self) -> None:
        if not self.algebraic.attn_norm_modes:
            self.algebraic = AlgebraicProfile.stock(
                self.num_layers,
                self.num_full_attention_layers,
                self.num_attention_heads,
            )
        if self.anchor_cadence is not None and self.algebraic.anchor_cadence is None:
            self.algebraic.anchor_cadence = int(self.anchor_cadence)
        elif self.anchor_cadence is None and self.algebraic.anchor_cadence is not None:
            self.anchor_cadence = int(self.algebraic.anchor_cadence)

    def anchor_barriers_for_cadence(self, anchor_cadence: Optional[int] = None) -> List[int]:
        cad = anchor_cadence if anchor_cadence is not None else self.anchor_cadence
        return AlgebraicProfile.default_anchor_barriers(self.num_layers, anchor_cadence=cad)

    @classmethod
    def bonsai_2b(cls, with_mtp: bool = False) -> "BonsaiAlgebraicConfig":
        cfg = cls(
            name="Ternary-Bonsai-2-2B",
            num_layers=24,
            full_attention_interval=4,
            hidden_size=2048,
            intermediate_size=6144,
            vocab_size=248_320,
            tie_word_embeddings=True,
            rms_norm_eps=1e-6,
            hadamard_block=512,
            group_size=128,
            linear_num_key_heads=16,
            linear_num_value_heads=16,
            linear_head_dim=128,
            linear_conv_kernel_dim=4,
            gdn_v_grouped=False,
            num_attention_heads=8,
            num_key_value_heads=2,
            head_dim=256,
            rotary_dim=64,
            rope_theta=1e7,
            mtp=MtpHeadConfig.bonsai_2b() if with_mtp else None,
            hadamard=PrismHadamardConfig(
                version=2,
                block_size=512,
                tied_output=True,
                gdn_v_grouped=False,
                inverse_weight_names=["token_embd.weight"],
            ),
        )
        cfg.validate()
        return cfg

    @classmethod
    def bonsai_27b(cls) -> "BonsaiAlgebraicConfig":
        cfg = cls(
            name="Ternary-Bonsai-2.5-27B",
            num_layers=64,
            full_attention_interval=4,
            hidden_size=5120,
            intermediate_size=17_408,
            vocab_size=248_320,
            tie_word_embeddings=False,
            rms_norm_eps=1e-6,
            hadamard_block=1024,
            group_size=128,
            linear_num_key_heads=16,
            linear_num_value_heads=48,
            linear_head_dim=128,
            linear_conv_kernel_dim=4,
            gdn_v_grouped=True,
            num_attention_heads=24,
            num_key_value_heads=4,
            head_dim=256,
            rotary_dim=64,
            rope_theta=1e7,
            mtp=MtpHeadConfig.bonsai_27b(),
            hadamard=PrismHadamardConfig(
                version=1,
                block_size=1024,
                sign_mode=None,
                tied_output=False,
                gdn_v_grouped=True,
                inverse_weight_names=[],
            ),
        )
        cfg.validate()
        return cfg

    @classmethod
    def tiny_test(cls, with_mtp: bool = False, tie_word_embeddings: bool = True) -> "BonsaiAlgebraicConfig":
        """Synthetic `4L, D=256` Bonsai-2B-shaped test config preserving `128`-dim GDN heads, partial RoPE, and `PTQ1_0` g128 blocks."""
        cfg = cls(
            name="Bonsai-Tiny-Test",
            num_layers=4,
            full_attention_interval=4,
            hidden_size=256,
            intermediate_size=512,
            vocab_size=64,
            tie_word_embeddings=tie_word_embeddings,
            rms_norm_eps=1e-6,
            hadamard_block=128,
            group_size=128,
            linear_num_key_heads=2,
            linear_num_value_heads=2,
            linear_head_dim=128,
            linear_conv_kernel_dim=4,
            gdn_v_grouped=False,
            num_attention_heads=2,
            num_key_value_heads=1,
            head_dim=128,
            rotary_dim=32,
            rope_theta=1e7,
            mtp=MtpHeadConfig.tiny_test() if with_mtp else None,
            hadamard=PrismHadamardConfig(
                version=2,
                block_size=128,
                sign_mode="explicit",
                tied_output=tie_word_embeddings,
                gdn_v_grouped=False,
                inverse_weight_names=["token_embd.weight"] if tie_word_embeddings else [],
            ),
        )
        cfg.validate()
        return cfg

    def is_full_attention(self, layer: int) -> bool:
        return (
            self.full_attention_interval > 0
            and layer % self.full_attention_interval == self.full_attention_interval - 1
        )

    @property
    def full_attention_layers(self) -> List[int]:
        return [i for i in range(self.num_layers) if self.is_full_attention(i)]

    @property
    def gdn_layers(self) -> List[int]:
        return [i for i in range(self.num_layers) if not self.is_full_attention(i)]

    @property
    def num_full_attention_layers(self) -> int:
        return len(self.full_attention_layers)

    @property
    def num_gdn_layers(self) -> int:
        return self.num_layers - self.num_full_attention_layers

    def full_attn_slot(self, layer: int) -> int:
        slots = self.full_attention_layers
        return slots.index(layer)

    @property
    def key_dim(self) -> int:
        return self.linear_num_key_heads * self.linear_head_dim

    @property
    def val_dim(self) -> int:
        return self.linear_num_value_heads * self.linear_head_dim

    @property
    def qkv_dim(self) -> int:
        return 2 * self.key_dim + self.val_dim

    @property
    def gdn_gqa_ratio(self) -> int:
        return self.linear_num_value_heads // self.linear_num_key_heads

    @property
    def attn_gqa_ratio(self) -> int:
        return self.num_attention_heads // self.num_key_value_heads

    @property
    def attn_q_rows(self) -> int:
        return 2 * self.num_attention_heads * self.head_dim

    @property
    def attn_kv_dim(self) -> int:
        return self.num_key_value_heads * self.head_dim

    @property
    def attn_o_dim(self) -> int:
        return self.num_attention_heads * self.head_dim

    def distinct_projection_input_widths(self) -> List[int]:
        widths = {
            self.hidden_size,
            self.intermediate_size,
            self.val_dim,
            self.attn_o_dim,
        }
        if self.mtp is not None:
            widths.add(self.mtp.eh_in_dim)
        else:
            widths.add(2 * self.hidden_size)
        return sorted(widths)

    def validate(self) -> None:
        hb = self.hadamard_block
        if hb < 2 or (hb & (hb - 1)) != 0:
            raise ValueError(f"hadamard_block {hb} must be a power of 2 >= 2")
        for label, dim in [
            ("hidden_size", self.hidden_size),
            ("intermediate_size", self.intermediate_size),
            ("val_dim", self.val_dim),
            ("attn_o_dim", self.attn_o_dim),
        ]:
            if dim % hb != 0:
                raise ValueError(f"{label} ({dim}) must be divisible by hadamard_block ({hb})")
            if dim % self.group_size != 0:
                raise ValueError(f"{label} ({dim}) must be divisible by group_size ({self.group_size})")
        if self.linear_num_value_heads % self.linear_num_key_heads != 0:
            raise ValueError("linear_num_value_heads must be divisible by linear_num_key_heads")
        if self.num_attention_heads % self.num_key_value_heads != 0:
            raise ValueError("num_attention_heads must be divisible by num_key_value_heads")
        if self.rotary_dim > self.head_dim or self.rotary_dim % 2 != 0:
            raise ValueError(f"invalid rotary_dim {self.rotary_dim} for head_dim {self.head_dim}")
