"""End-to-end Python self-test suite for `bonsai_algebraic` (runnable via `python3 -m unittest` or `pytest`)."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import numpy as np
import torch

from bonsai_algebraic import (
    AttnMixerMode,
    BonsaiAlgebraicConfig,
    BonsaiAlgebraicModel,
    BonsaiGgufReader,
    DistillConfig,
    FfnMode,
    GdnMixerMode,
    NormMode,
    TokenBatchStream,
    audit_algebraic_operators,
    decode_ptq1_0_blocks,
    decode_q4_0_blocks,
    encode_ptq1_0_blocks,
    encode_q4_0_blocks,
    generate_synthetic_gguf,
    greedy_generate,
    load_safetensors_bundle,
    run_distillation_pipeline,
    speculative_generate_mtp,
    verify_gguf_parity,
)


class TestBonsaiAlgebraic(unittest.TestCase):
    def test_ptq1_0_and_q4_0_roundtrip_codecs(self) -> None:
        rng = np.random.default_rng(123)
        trits = rng.choice(np.array([-1, 0, 1], dtype=np.int8), size=(17, 256))
        scales = rng.uniform(0.0, 0.25, size=(17, 2)).astype("<f2").astype(np.float32)
        raw = encode_ptq1_0_blocks(trits, scales)
        self.assertEqual(len(raw), 17 * 2 * 28)
        dec_trits, dec_scales = decode_ptq1_0_blocks(raw, k=256, n=17)
        np.testing.assert_array_equal(trits, dec_trits)
        np.testing.assert_array_equal(scales, dec_scales)

        w = rng.normal(0.0, 0.5, size=(8, 128)).astype(np.float32)
        q4_raw = encode_q4_0_blocks(w)
        self.assertEqual(len(q4_raw), 8 * 4 * 18)
        w_hat = decode_q4_0_blocks(q4_raw, k=128, n=8)
        self.assertEqual(w_hat.shape, (8, 128))
        self.assertLess(float(np.max(np.abs(w - w_hat))), 0.25)

    def test_2b_norm_counting_45_of_48_internal_norms(self) -> None:
        cfg_2b = BonsaiAlgebraicConfig.bonsai_2b(with_mtp=False)
        self.assertEqual(cfg_2b.num_layers, 24)
        self.assertEqual(cfg_2b.num_gdn_layers, 18)
        self.assertEqual(cfg_2b.num_full_attention_layers, 6)
        cfg_2b.algebraic.apply_periodic_anchors(24)
        self.assertEqual(cfg_2b.algebraic.anchor_barriers, [7, 15, 23])
        folded = sum(1 for m in cfg_2b.algebraic.attn_norm_modes if m == NormMode.IDENTITY_SCALE) + sum(
            1 for m in cfg_2b.algebraic.post_norm_modes if m == NormMode.IDENTITY_SCALE
        )
        kept = sum(1 for m in cfg_2b.algebraic.attn_norm_modes if m == NormMode.RMS_NORM) + sum(
            1 for m in cfg_2b.algebraic.post_norm_modes if m == NormMode.RMS_NORM
        )
        self.assertEqual(folded, 45)
        self.assertEqual(kept, 3)

    def test_2b_shaped_gguf_header_and_step0_parity(self) -> None:
        """Verify 2B-geometry (`D=2048, I=6144, H_512, 16 GDN heads, 8/2 GQA heads, rot=64@1e7`) GGUF roundtrip & parity."""
        with tempfile.TemporaryDirectory() as tmp:
            gguf_2b = Path(tmp) / "synth_2b_4l.gguf"
            generate_synthetic_gguf(
                gguf_2b,
                preset="2b",
                with_mtp=False,
                seed=7,
                num_layers_override=4,
                vocab_size_override=128,
            )
            rep = verify_gguf_parity(gguf_2b, token_ids=(1, 7, 19, 33, 42), tol=1e-5)
            self.assertTrue(rep["passed"])
            self.assertLess(rep["max_abs_diff"], 1e-5)

    def test_end_to_end_3stage_15steps_distill_fold_and_export(self) -> None:
        """Execute:
        (1) synthetic `tiny_test` parity at `g=1, beta=1` (`< 1e-5`),
        (2) 15 steps of Stage 1 + Stage 2 + Stage 3 QAT distillation verifying loss decreases and `TaperNorm`
            weight-folding produces bit/float-exact folded vs unfolded outputs (`max_diff < 1e-5`),
        (3) GGUF + Safetensors export reload & Theorem 2.1 multi-chunk rollover (`T=12 > W=4`) parity (`< 1e-5`).
        """
        torch.manual_seed(42)
        np.random.seed(42)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            teacher_gguf = tmp_dir / "tiny_teacher.gguf"
            generate_synthetic_gguf(teacher_gguf, preset="tiny_test", with_mtp=False, seed=42)

            # (1) Step-0 (`g = 1.0, beta = 1.0`) parity check (< 1e-5) + golden JSON export for Rust
            step0_golden = tmp_dir / "step0_golden.json"
            step0_rep = verify_gguf_parity(
                teacher_gguf,
                token_ids=(1, 5, 11, 19, 23, 31, 7, 13),
                tol=1e-5,
                golden_json_out=step0_golden,
            )
            self.assertTrue(step0_rep["passed"])
            self.assertLess(step0_rep["max_abs_diff"], 1e-5)

            # (2) 15 steps each of Stage 1 (`tapernorm-bilinear`), Stage 2 (`algebraic3`), Stage 3 (`mtp-head`)
            # Use `chunk_size=4` with `seq_len=16` so every pass exercises 4 full Theorem 2.1 chunk rollovers!
            stream = TokenBatchStream(
                vocab_size=64,
                batch_size=4,
                seq_len=16,
                seed=101,
                fixed_pool_batches=2,
            )
            dcfg = DistillConfig(
                stage="all",
                steps_stage1=15,
                steps_stage2=15,
                steps_stage3=15,
                lr_stage1=4e-4,
                lr_stage2=4e-4,
                lr_stage3=8e-4,
                chunk_size=4,
                bpmax_shift_c=4.0,
                calib_batches=2,
                eval_batches=2,
                gradient_checkpointing=True,
                device="cpu",
            )
            out_dir = tmp_dir / "distilled"
            student, reports, gguf_out, st_dir = run_distillation_pipeline(
                teacher_gguf=teacher_gguf,
                out_dir=out_dir,
                dcfg=dcfg,
                stream=stream,
            )

            self.assertEqual(len(reports), 3)
            r1, r2, r3 = reports

            # Stage 1: TaperNorm fold max_abs_diff < 1e-5 AND loss decreases
            self.assertIsNotNone(r1.fold_max_abs_diff)
            assert r1.fold_max_abs_diff is not None
            self.assertLess(r1.fold_max_abs_diff, 1e-5)
            self.assertLess(r1.final_loss, r1.initial_loss, f"Stage 1 loss did not decrease: {r1.loss_history}")

            # Stage 2: Algebraic3 loss decreases
            self.assertLess(r2.final_loss, r2.initial_loss, f"Stage 2 loss did not decrease: {r2.loss_history}")

            # Stage 3: blk.4 MTP draft head loss decreases
            self.assertLess(r3.final_loss, r3.initial_loss, f"Stage 3 loss did not decrease: {r3.loss_history}")

            # Operator audit: only periodic anchors + output_norm remain RMSNorm; all FFNs BilinearGLU; all mixers Algebraic3!
            ops = audit_algebraic_operators(student)
            self.assertEqual(ops["bilinear_ffns"], 4)
            self.assertEqual(ops["power_retention_layers"], 3)
            self.assertEqual(ops["bpmax_layers"], 1)
            self.assertEqual(ops["folded_identity_norms"], 6)
            self.assertEqual(ops["active_rmsnorms"], 3)  # 2 periodic anchors [1, 3] + 1 final output_norm

            # (3) Exported PTQ1_0 GGUF & Safetensors bundle reload parity (< 1e-5 across 12 tokens = 3 chunk rollovers!)
            distilled_golden = tmp_dir / "distilled_golden.json"
            distilled_parity = verify_gguf_parity(
                gguf_out,
                token_ids=(2, 9, 14, 27, 33, 41, 12, 5, 18, 22, 30, 7),
                tol=1e-5,
                golden_json_out=distilled_golden,
            )
            self.assertTrue(distilled_parity["passed"])
            self.assertLess(distilled_parity["max_abs_diff"], 1e-5)

            st_ckpt = load_safetensors_bundle(st_dir)
            self.assertEqual(st_ckpt.config.algebraic.gdn_mixer_mode, GdnMixerMode.CHUNKED_POWER_RETENTION_P2)
            self.assertEqual(st_ckpt.config.algebraic.attn_mixer_mode, AttnMixerMode.BPMAX_P4)
            self.assertEqual(st_ckpt.config.algebraic.ffn_mode, FfnMode.BILINEAR_GLU)
            self.assertIsNotNone(st_ckpt.config.mtp)

            # Speculative MTP decoding produces exact greedy token sequence
            reloaded = BonsaiAlgebraicModel.from_checkpoint(BonsaiGgufReader(gguf_out).load_checkpoint())
            g_tokens = greedy_generate(reloaded, [1, 3, 5, 7], max_new_tokens=6)
            s_tokens, _ = speculative_generate_mtp(reloaded, [1, 3, 5, 7], max_new_tokens=6, draft_k=2)
            self.assertEqual(g_tokens, s_tokens)

            # (4) Cross-language Rust `bonsai-model` verification (`RUSTFLAGS="-D warnings"`) when cargo is present
            hfhss_root = Path(__file__).resolve().parents[2]
            if shutil.which("cargo") is not None and (hfhss_root / "Cargo.toml").exists():
                env = os.environ.copy()
                env["RUSTFLAGS"] = "-D warnings"
                env["BONSAI_ALGEBRAIC_CROSS_DIR"] = str(tmp_dir)
                proc = subprocess.run(
                    [
                        "cargo",
                        "test",
                        "-p",
                        "bonsai-model",
                        "--lib",
                        "algebraic::tests::",
                        "--",
                        "--nocapture",
                    ],
                    cwd=str(hfhss_root),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"Rust bonsai-model cross-language parity failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
                )
                print(
                    f"\n[Metrics] step0_diff={step0_rep['max_abs_diff']:.3e} "
                    f"s1_fold_diff={r1.fold_max_abs_diff:.3e} "
                    f"s1_loss={r1.initial_loss:.4f}->{r1.final_loss:.4f} "
                    f"s2_loss={r2.initial_loss:.4f}->{r2.final_loss:.4f} "
                    f"s3_loss={r3.initial_loss:.4f}->{r3.final_loss:.4f} "
                    f"distilled_diff={distilled_parity['max_abs_diff']:.3e}"
                )


if __name__ == "__main__":
    unittest.main()
