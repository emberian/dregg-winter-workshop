"""End-to-end Python self-test suite for `bonsai_algebraic` (runnable via `python3 -m unittest` or `pytest`)."""

from __future__ import annotations

import json
import os
import shutil
import socket
import subprocess
import tempfile
import unittest
from pathlib import Path

import numpy as np
import torch
import torch.distributed as dist
import torch.multiprocessing as mp

from bonsai_algebraic import (
    AlgebraicProfile,
    AttnMixerMode,
    BonsaiAlgebraicConfig,
    BonsaiAlgebraicModel,
    BonsaiGgufReader,
    DistillConfig,
    FfnMode,
    GdnMixerMode,
    NormMode,
    TokenBatch,
    TokenBatchStream,
    audit_algebraic_operators,
    build_synthetic_checkpoint,
    build_tokenizer_ggml_kvs,
    compute_doc_ids_from_eos,
    decode_ptq1_0_blocks,
    decode_q4_0_blocks,
    encode_ptq1_0_blocks,
    encode_q4_0_blocks,
    encode_text_with_loss_mask,
    export_ptq1_gguf,
    generate_synthetic_gguf,
    greedy_generate,
    load_qwen_tokenizer,
    load_safetensors_bundle,
    run_distillation_pipeline,
    run_stage1_tapernorm_bilinear,
    run_stage2_algebraic3,
    run_stage3_mtp_head,
    speculative_generate_mtp,
    verify_gguf_parity,
)
from bonsai_algebraic.model import FP16_MIN_NORMAL, ste_quantize_ternary_g128


def _find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def _ddp_2rank_worker(rank: int, world_size: int, port: int, teacher_gguf_str: str, result_queue) -> None:
    """Real 2-rank CPU gloo `DDP(..., find_unused_parameters=False)` smoke across Stages 1, 2, and 3."""
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    os.environ["RANK"] = str(rank)
    os.environ["LOCAL_RANK"] = str(rank)
    os.environ["WORLD_SIZE"] = str(world_size)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.manual_seed(42)
        np.random.seed(42)
        t_ckpt = BonsaiGgufReader(teacher_gguf_str).load_checkpoint()
        teacher = BonsaiAlgebraicModel.from_checkpoint(t_ckpt, qat_enabled=True)
        student = BonsaiAlgebraicModel.from_checkpoint(t_ckpt, qat_enabled=True)

        stream = TokenBatchStream(
            vocab_size=64,
            batch_size=2,
            seq_len=8,
            seed=101,
            rank=rank,
            world_size=world_size,
            fixed_pool_batches=2,
        )
        dcfg = DistillConfig(
            stage="all",
            steps_stage1=4,
            steps_stage2=4,
            steps_stage3=4,
            lr_stage1=3e-4,
            lr_stage2=3e-4,
            lr_stage3=5e-4,
            chunk_size=4,
            calib_batches=1,
            eval_batches=1,
            grad_accum_steps=2,
            device="cpu",
        )
        # Stage 1 exercises g=1.0 -> 0.5 -> 0.0 under DDP(find_unused_parameters=False) + no_sync()
        r1 = run_stage1_tapernorm_bilinear(teacher, student, stream, dcfg, use_ddp=True, local_rank=rank)
        assert r1.fold_max_abs_diff is not None and r1.fold_max_abs_diff < 1e-5

        # Stage 2 exercises CHUNKED_POWER_RETENTION_P2 + BPMAX_P4 under DDP + no_sync() + bpmax_rd ReduceOp.MAX
        r2 = run_stage2_algebraic3(teacher, student, stream, dcfg, use_ddp=True, local_rank=rank)
        # Explicitly verify cross-rank ReduceOp.MAX synchronization of bpmax_rd
        with torch.no_grad():
            for layer in student.layers:
                if layer.attn_mixer is not None:
                    layer.attn_mixer.bpmax_rd.fill_(10.0 if rank == 0 else 77.5)
        student.sync_bpmax_rd_to_config()
        synced_rd = list(student.cfg.algebraic.bpmax_rd)
        assert all(abs(v - 77.5) < 1e-5 for v in synced_rd), f"rank {rank}: expected 77.5, got {synced_rd}"

        # Stage 3 exercises MTP head (5 anchor TaperNorms) under DDP(find_unused_parameters=False) + no_sync()
        r3 = run_stage3_mtp_head(teacher, student, stream, dcfg, use_ddp=True, local_rank=rank)
        with torch.no_grad():
            assert student.mtp is not None and student.mtp.block.attn_mixer is not None
            student.mtp.block.attn_mixer.bpmax_rd.fill_(12.0 if rank == 0 else 88.25)
        student.sync_bpmax_rd_to_config()
        mtp_rd = list(student.cfg.mtp.bpmax_rd or [])
        assert all(abs(v - 88.25) < 1e-5 for v in mtp_rd), f"rank {rank}: expected 88.25, got {mtp_rd}"

        result_queue.put((rank, "ok", r1.fold_max_abs_diff, len(r2.loss_history), len(r3.loss_history)))
    except Exception as exc:
        result_queue.put((rank, f"error: {exc!r}", None, 0, 0))
        raise
    finally:
        if dist.is_initialized():
            dist.destroy_process_group()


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
            # (1) Build teacher GGUF with embedded `tokenizer.ggml.*` metadata so end-to-end GGUF roundtrip also verifies
            #     preservation across both Python export and Rust re-export!
            t_ckpt = build_synthetic_checkpoint(preset="tiny_test", with_mtp=False, seed=42)
            t_ckpt.raw_tokenizer_kvs = build_tokenizer_ggml_kvs(
                tokens=[f"<tok_{i}>" for i in range(64)],
                merges=["a b", "c d"],
                eos_token_id=0,
                bos_token_id=1,
                pad_token_id=0,
                token_type=[3 if i < 4 else 1 for i in range(64)],
                chat_template="{% for m in messages %}<|im_start|>{{ m.role }}\n{{ m.content }}<|im_end|>\n{% endfor %}",
            )
            export_ptq1_gguf(t_ckpt, teacher_gguf)

            # (1b) Step-0 (`g = 1.0, beta = 1.0`) parity check (< 1e-5) + golden JSON export for Rust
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

            # Speculative MTP decoding produces exact greedy token sequence with stateful `mtp_kv`
            reloaded = BonsaiAlgebraicModel.from_checkpoint(BonsaiGgufReader(gguf_out).load_checkpoint())
            g_tokens = greedy_generate(reloaded, [1, 3, 5, 7], max_new_tokens=6)
            s_tokens, s_stats = speculative_generate_mtp(reloaded, [1, 3, 5, 7], max_new_tokens=6, draft_k=2)
            self.assertEqual(g_tokens, s_tokens)
            self.assertGreaterEqual(s_stats["mtp_kv_len"], 4.0)

            # Verify `tokenizer.ggml.*` metadata survived full 3-stage distillation export!
            dist_reader = BonsaiGgufReader(gguf_out, load_tokenizer_arrays=True)
            self.assertEqual(dist_reader.metadata["tokenizer.ggml.model"], "gpt2")
            self.assertEqual(dist_reader.metadata["tokenizer.ggml.pre"], "qwen35")
            self.assertEqual(len(dist_reader.metadata["tokenizer.ggml.tokens"]), 64)
            self.assertEqual(dist_reader.metadata["tokenizer.ggml.tokens"][0], "<tok_0>")
            self.assertEqual(dist_reader.metadata["tokenizer.ggml.merges"], ["a b", "c d"])
            self.assertEqual(dist_reader.metadata["tokenizer.ggml.eos_token_id"], 0)
            self.assertIn("tokenizer.chat_template", dist_reader.metadata)

            # (4) Cross-language Rust `bonsai-model` verification (`RUSTFLAGS="-D warnings"`) when cargo is present
            cargo_root = None
            for candidate in (Path(__file__).resolve().parents[2], Path(__file__).resolve().parents[3]):
                if (candidate / "Cargo.toml").exists():
                    cargo_root = candidate
                    break
            if shutil.which("cargo") is not None and cargo_root is not None and not os.environ.get("BONSAI_SKIP_RUST_TEST"):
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
                    cwd=str(cargo_root),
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
                    f"distilled_diff={distilled_parity['max_abs_diff']:.3e} "
                    f"stateful_mtp_diff={distilled_parity['stateful_mtp_max_abs_diff']:.3e}"
                )

    def test_f18a_zero_none_grads_across_all_stages_and_gates(self) -> None:
        """Verify EVERY parameter with `p.requires_grad` receives a non-`None` `p.grad` after `.backward()`
        in Stage 1 (`g=1.0`, `g=0.5`, `g=0.0`), Stage 2 (`CHUNKED_POWER_RETENTION_P2` + `BPMAX_P4`), and Stage 3 (`MTP`).
        """
        torch.manual_seed(7)
        # Include an already-attached MTP head on the checkpoint to prove Stage 1 & 2 freeze it cleanly for DDP!
        ckpt = build_synthetic_checkpoint(preset="tiny_test", with_mtp=True, seed=7)
        model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True)
        batch = torch.randint(0, 64, (2, 8), dtype=torch.long)

        # Stage 1 across g = 1.0, 0.5, 0.0
        model.configure_stage1_tapernorm_bilinear()
        model.calibrate_stage1([batch])
        model.train()
        model.prepare_ddp_trainable_params("tapernorm-bilinear")
        for g_val in (1.0, 0.5, 0.0):
            model.set_stage1_schedule(taper_g=g_val, swish_beta=g_val)
            model.zero_grad(set_to_none=True)
            out = model(batch, compute_radial_loss=True)
            loss = out.logits.float().pow(2).mean() + out.radial_loss
            loss.backward()
            none_grads = [n for n, p in model.named_parameters() if p.requires_grad and p.grad is None]
            self.assertEqual(none_grads, [], f"Stage 1 (g={g_val}) had requires_grad=True params with grad=None: {none_grads}")

        # Fold Stage 1 -> convert Stage 2
        model.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)
        model.eval()
        model.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)
        model.calibrate_and_convert_stage2_algebraic3([batch], chunk_size=4, bpmax_shift_c=4.0)
        model.train()
        model.prepare_ddp_trainable_params("algebraic3")

        # Verify replaced GDN parameters are frozen before DDP
        for layer in model.layers:
            if layer.gdn_mixer is not None:
                self.assertFalse(layer.gdn_mixer.ssm_conv1d.requires_grad)
                self.assertFalse(layer.gdn_mixer.ssm_alpha.requires_grad)
                self.assertFalse(layer.gdn_mixer.ssm_beta.requires_grad)
            self.assertFalse(layer.attn_norm.gamma_tilde.requires_grad)
            self.assertFalse(layer.post_attention_norm.gamma_tilde.requires_grad)
        self.assertFalse(model.output_norm.gamma_tilde.requires_grad)

        model.zero_grad(set_to_none=True)
        out2 = model(batch, compute_radial_loss=True)
        (out2.logits.float().pow(2).mean() + out2.radial_loss).backward()
        none_grads_s2 = [n for n, p in model.named_parameters() if p.requires_grad and p.grad is None]
        self.assertEqual(none_grads_s2, [], f"Stage 2 had requires_grad=True params with grad=None: {none_grads_s2}")

        # Stage 3 MTP head
        model.eval()
        assert model.mtp is not None
        model.mtp.train()
        model.prepare_ddp_trainable_params("mtp-head")
        for nm in (
            model.mtp.enorm,
            model.mtp.hnorm,
            model.mtp.block.attn_norm,
            model.mtp.block.post_attention_norm,
            model.mtp.shared_head_norm,
        ):
            self.assertTrue(nm.gamma.requires_grad)
            self.assertFalse(nm.gamma_tilde.requires_grad)

        model.mtp.zero_grad(set_to_none=True)
        with torch.no_grad():
            trunk = model(batch, compute_radial_loss=False)
            emb_next = model.embed_tokens(batch[:, 1:])
            hid_prev = trunk.hidden[:, :-1, :]
        mh, ml = model.mtp(emb_next, hid_prev, model.project_lm_head, pos0=0)
        (ml.float().pow(2).mean() + mh.float().pow(2).mean()).backward()
        none_grads_s3 = [n for n, p in model.mtp.named_parameters() if p.requires_grad and p.grad is None]
        self.assertEqual(none_grads_s3, [], f"Stage 3 MTP had requires_grad=True params with grad=None: {none_grads_s3}")

    def test_f18a_real_2rank_ddp_all_stages_no_sync_and_bpmax_rd_sync(self) -> None:
        """Run actual 2-rank `gloo` `DDP(find_unused_parameters=False)` across Stages 1, 2, and 3 with `no_sync()` and `bpmax_rd` MAX all-reduce."""
        with tempfile.TemporaryDirectory() as tmp:
            teacher_gguf = Path(tmp) / "ddp_tiny_teacher.gguf"
            generate_synthetic_gguf(teacher_gguf, preset="tiny_test", with_mtp=False, seed=19)
            port = _find_free_port()
            ctx = mp.get_context("spawn")
            q = ctx.Queue()
            mp.spawn(
                _ddp_2rank_worker,
                args=(2, port, str(teacher_gguf), q),
                nprocs=2,
                join=True,
            )
            results = [q.get(timeout=30), q.get(timeout=30)]
            statuses = {r[0]: r[1] for r in results}
            self.assertEqual(statuses, {0: "ok", 1: "ok"}, f"DDP worker failure: {results}")

    def test_f18b_stateful_mtp_kv_speculative_decode_exactness(self) -> None:
        """Verify stateful trunk + `mtp_kv` incremental decode matches batched forward `< 1e-5` and `speculative_generate_mtp`
        matches `greedy_generate` for `draft_k in {1, 2, 3}` across chunk rollovers without prompt re-prefill.
        """
        torch.manual_seed(11)
        ckpt = build_synthetic_checkpoint(preset="tiny_test", with_mtp=False, seed=11)
        model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True)
        calib = [torch.randint(0, 64, (2, 12), dtype=torch.long)]
        model.configure_stage1_tapernorm_bilinear()
        model.calibrate_stage1(calib)
        model.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)
        model.eval()
        model.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)
        model.calibrate_and_convert_stage2_algebraic3(calib, chunk_size=4, bpmax_shift_c=4.0)
        model.attach_or_init_stage3_mtp_head(algebraic_mtp=True)
        model.eval()

        seq_t = torch.tensor([[1, 5, 9, 13, 17, 21, 25, 29, 33, 37, 41]], dtype=torch.long)
        with torch.no_grad():
            full_out = model(seq_t, compute_radial_loss=False)
            _, full_mtp_logits = model.forward_mtp(seq_t, trunk_hidden=full_out.hidden)

            # Incremental multi-step stateful trunk + stateful `mtp_kv`
            st = model.new_state(batch_size=1)
            o1, _ = model.forward_stateful(seq_t[:, :5], st)
            o2, _ = model.forward_stateful(seq_t[:, 5:8], st)
            o3, _ = model.forward_stateful(seq_t[:, 8:], st)
            inc_hid = torch.cat([o1.hidden, o2.hidden, o3.hidden], dim=1)
            inc_logits = torch.cat([o1.logits, o2.logits, o3.logits], dim=1)
            self.assertLess(float((inc_logits - full_out.logits).abs().max().item()), 1e-5)

            mtp_kv = None
            _, ml1, mtp_kv = model.forward_mtp_stateful(seq_t[:, 1:5], inc_hid[:, 0:4, :], mtp_kv=mtp_kv, pos0=0)
            _, ml2, mtp_kv = model.forward_mtp_stateful(seq_t[:, 5:8], inc_hid[:, 4:7, :], mtp_kv=mtp_kv, pos0=4)
            _, ml3, mtp_kv = model.forward_mtp_stateful(seq_t[:, 8:11], inc_hid[:, 7:10, :], mtp_kv=mtp_kv, pos0=7)
            inc_mtp_logits = torch.cat([ml1, ml2, ml3], dim=1)
            self.assertEqual(int(mtp_kv[0].shape[1]), 10)
            self.assertLess(float((inc_mtp_logits - full_mtp_logits).abs().max().item()), 1e-5)

        prompt = [2, 6, 10, 14, 18]
        greedy = greedy_generate(model, prompt, max_new_tokens=9)
        for dk in (1, 2, 3):
            spec, stats = speculative_generate_mtp(model, prompt, max_new_tokens=9, draft_k=dk)
            self.assertEqual(spec, greedy, f"draft_k={dk} diverged from greedy_generate")
            self.assertGreaterEqual(stats["mtp_kv_len"], float(len(prompt)))

    def test_f18c_tokenizer_248k_guard_and_no_modulo_wrap(self) -> None:
        """Never silently fall back from 248,320 vocab to 151,936 `Qwen3-1.7B`, and never modulo-wrap token IDs."""

        class MockTok:
            def __init__(self, n: int) -> None:
                self._n = n
                self.eos_token_id = n - 1

            def __len__(self) -> int:
                return self._n

            def encode(self, text: str, add_special_tokens: bool = False):
                return [1, 2, 3]

        # 1. Loader failure on default Qwen/Qwen3.5-4B must raise (ZERO fallback to Qwen3-1.7B!)
        called: list[str] = []

        def failing_loader(name: str):
            called.append(name)
            raise OSError("network offline")

        with self.assertRaises(OSError):
            load_qwen_tokenizer(None, 248_320, tokenizer_loader=failing_loader)
        self.assertEqual(called, ["Qwen/Qwen3.5-4B"])

        # 2. 151,936 / 151,669-vocab Qwen3-1.7B tokenizer on 248,320-vocab Bonsai must raise ValueError!
        with self.assertRaises(ValueError):
            load_qwen_tokenizer("Qwen/Qwen3-1.7B", 248_320, tokenizer_loader=lambda _: MockTok(151_669))
        with self.assertRaises(ValueError):
            load_qwen_tokenizer("Qwen/Qwen3-1.7B", 248_320, tokenizer_loader=lambda _: MockTok(151_936))

        # 3. Real Qwen3.5 (248,077 padded to 248,320) and exact 248,320 match pass; > 248,320 raises!
        self.assertEqual(len(load_qwen_tokenizer(None, 248_320, tokenizer_loader=lambda _: MockTok(248_077))), 248_077)
        self.assertEqual(len(load_qwen_tokenizer(None, 248_320, tokenizer_loader=lambda _: MockTok(248_320))), 248_320)
        with self.assertRaises(ValueError):
            load_qwen_tokenizer("bad-huge", 248_320, tokenizer_loader=lambda _: MockTok(250_000))

        # 4. Out-of-range input_ids in JSONL must raise ValueError (ZERO silent `tid % vocab_size`!)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad_ids.jsonl"
            p.write_text(json.dumps({"input_ids": [1, 2, 999999]}) + "\n", encoding="utf-8")
            stream = TokenBatchStream(vocab_size=64, batch_size=1, seq_len=4, jsonl_path=p)
            with self.assertRaises(ValueError):
                next(stream.iter_batches())

    def test_f18c_doc_boundary_reset_zero_bleed_and_chatml_loss_mask(self) -> None:
        """Verify EOS insertion, zero cross-trajectory state bleed (Stock GDN + Algebraic3), and ChatML assistant masking."""
        # 1. ChatML `<|im_start|>assistant` loss masking + EOS insertion + doc_ids separation in TokenBatchStream
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "trajs.jsonl"
            recs = [
                {
                    "messages": [
                        {"role": "system", "content": "sys"},
                        {"role": "user", "content": "question one"},
                        {"role": "assistant", "content": "answer one"},
                        {"role": "tool", "content": "stdout noise"},
                        {"role": "assistant", "content": "final one"},
                    ]
                },
                {
                    "messages": [
                        {"role": "user", "content": "question two"},
                        {"role": "assistant", "content": "answer two"},
                    ]
                },
            ]
            p.write_text("\n".join(json.dumps(r) for r in recs) + "\n", encoding="utf-8")
            stream = TokenBatchStream(vocab_size=256, batch_size=1, seq_len=256, jsonl_path=p, eos_token_id=0)
            tb = next(stream.iter_batches())
            ids_list = tb.input_ids[0].tolist()
            mask_list = tb.loss_mask[0].tolist()
            doc_list = tb.doc_ids[0].tolist()
            # EOS (0) inserted between concatenated trajectories AND doc_ids advances right after EOS!
            self.assertIn(0, ids_list)
            eos_pos = ids_list.index(0)
            self.assertLess(eos_pos + 1, len(doc_list))
            self.assertEqual(doc_list[eos_pos + 1], doc_list[eos_pos] + 1)
            self.assertGreater(len(set(doc_list)), 1)
            # Both masked (system/user/tool = 0.0) and supervised (assistant = 1.0) tokens exist!
            self.assertGreater(sum(1 for m in mask_list if m == 0.0), 0)
            self.assertGreater(sum(1 for m in mask_list if m == 1.0), 0)
            # Directly verify encode_text_with_loss_mask zeroes system/user/tool and keeps assistant=1.0
            chatml = (
                "<|im_start|>user\nhello<|im_end|>\n"
                "<|im_start|>assistant\nworld<|im_end|>\n"
                "<|im_start|>tool\nnoisy<|im_end|>\n"
            )
            e_ids, e_mask = encode_text_with_loss_mask(chatml, None, lambda s: [ord(c) % 255 + 1 for c in s])
            self.assertEqual(len(e_ids), len(e_mask))
            asst_start = chatml.index("world")
            asst_end = chatml.index("<|im_start|>tool")
            self.assertTrue(all(m == 0.0 for m in e_mask[:asst_start]))
            self.assertTrue(all(m == 1.0 for m in e_mask[asst_start:asst_end]))
            self.assertTrue(all(m == 0.0 for m in e_mask[asst_end:]))

        # 2. Zero cross-trajectory bleed in BOTH Stock (`GDN` + `SoftmaxGQA`) and Algebraic3 (`ChunkedPowerRetentionP2` + `BpMaxP4`)!
        torch.manual_seed(23)
        ckpt = build_synthetic_checkpoint(preset="tiny_test", with_mtp=False, seed=23)
        model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True)
        model.eval()

        eos_id = 0
        doc0 = torch.tensor([[5, 11, 17, 23, 29, eos_id]], dtype=torch.long)
        doc1 = torch.tensor([[7, 13, 19, 31, 37]], dtype=torch.long)
        packed = torch.cat([doc0, doc1], dim=1)
        doc_ids = compute_doc_ids_from_eos(packed, eos_id)
        self.assertEqual(doc_ids[0].tolist(), [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1])

        with torch.no_grad():
            # Stock GDN + SoftmaxGQA
            out_packed_stock = model(packed, compute_radial_loss=False, eos_token_id=eos_id)
            out_solo_stock = model(doc1, compute_radial_loss=False)
            diff_stock = float((out_packed_stock.logits[:, doc0.shape[1] :, :] - out_solo_stock.logits).abs().max().item())
            self.assertLess(diff_stock, 1e-5, f"Stock GDN/GQA cross-doc bleed: {diff_stock:.3e}")

            # Convert to Algebraic3 (ChunkedPowerRetentionP2 + BpMaxP4 + BilinearGLU)
            model.configure_stage1_tapernorm_bilinear()
            model.calibrate_stage1([packed])
            model.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)
            model.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)
            model.calibrate_and_convert_stage2_algebraic3([packed], chunk_size=4, bpmax_shift_c=4.0)
            model.eval()

            out_packed_alg = model(packed, compute_radial_loss=False, eos_token_id=eos_id)
            out_solo_alg = model(doc1, compute_radial_loss=False)
            diff_alg = float((out_packed_alg.logits[:, doc0.shape[1] :, :] - out_solo_alg.logits).abs().max().item())
            self.assertLess(diff_alg, 1e-5, f"Algebraic3 cross-doc bleed: {diff_alg:.3e}")

    def test_f18c_single_half_fold_avoids_fp16_subnormals(self) -> None:
        """Verify single `0.5` bilinear fold + `post_attention_norm` folding NEVER drives FFN scales into FP16 subnormals (`< 2^-14`)
        and maintains `< 1e-5` folded vs unfolded parity even when FFN scales start right above the FP16 subnormal cliff!
        """
        torch.manual_seed(31)
        ckpt = build_synthetic_checkpoint(preset="tiny_test", with_mtp=False, seed=31)
        model = BonsaiAlgebraicModel.from_checkpoint(ckpt, qat_enabled=True)
        model.configure_stage1_tapernorm_bilinear()
        probe = torch.randint(1, 64, (2, 8), dtype=torch.long)
        model.calibrate_stage1([probe])
        model.set_stage1_schedule(taper_g=0.0, swish_beta=0.0)

        # Force tiny normal FP16 scales (~9e-5, so halving them into `4.5e-5` would be an FP16 subnormal!)
        # on layer 0's `ffn_gate`, `ffn_up`, AND `ffn_down`, plus `c_star = 0.5` on `post_attention_norm`.
        with torch.no_grad():
            l0 = model.layers[0]
            l0.post_attention_norm.c_star.fill_(0.5)
            for proj in (l0.ffn.ffn_gate, l0.ffn.ffn_up, l0.ffn.ffn_down):
                _, tr, _ = ste_quantize_ternary_g128(proj.weight.detach(), proj.group_size)
                proj.weight.copy_(tr * 9.0e-5)
            # Layer 2 has `ffn_gate` at `1.3e-4` (safe for ONE 0.5 fold -> 6.5e-5 >= 6.1e-5, NOT safe for TWO 0.5 folds!)
            l2 = model.layers[2]
            l2.post_attention_norm.c_star.fill_(0.5)
            _, tr2, _ = ste_quantize_ternary_g128(l2.ffn.ffn_gate.weight.detach(), l2.ffn.ffn_gate.group_size)
            l2.ffn.ffn_gate.weight.copy_(tr2 * 1.3e-4)

        model.eval()
        with torch.no_grad():
            unfolded = model(probe, compute_radial_loss=False)
            unfolded_logits = unfolded.logits.float().clone()
            unfolded_hidden = unfolded.hidden.float().clone()

        model.fold_stage1_for_export(absorb_dyadic_into_ptq1=True)

        # Calling fold_swish_beta_to_bilinear again must be strictly idempotent (no second 0.5!)
        for layer in model.layers:
            self.assertEqual(layer.ffn.fold_swish_beta_to_bilinear(), "already_folded")
            for proj_name, proj in (
                ("ffn_gate", layer.ffn.ffn_gate),
                ("ffn_up", layer.ffn.ffn_up),
                ("ffn_down", layer.ffn.ffn_down),
            ):
                _, _, sc = ste_quantize_ternary_g128(proj.weight.detach(), proj.group_size)
                nz = sc[sc > 0.0]
                if nz.numel() > 0:
                    self.assertGreaterEqual(
                        float(nz.min().item()),
                        FP16_MIN_NORMAL,
                        f"layer {layer.layer_idx} {proj_name} dropped into FP16 subnormal: min={float(nz.min().item()):.3e}",
                    )

        with torch.no_grad():
            folded = model(probe, compute_radial_loss=False)
            diff = max(
                float((folded.logits.float() - unfolded_logits).abs().max().item()),
                float((folded.hidden.float() - unfolded_hidden).abs().max().item()),
            )
            self.assertLess(diff, 1e-5, f"Single 0.5 fold parity diff={diff:.3e}")

    def test_f18d_anchor_cadence_4_vs_8(self) -> None:
        """Verify configurable `--anchor-cadence {4,8}` produces `[3,7,11,15,19,23]` (6-anchor, 42/48 folded)
        vs `[7,15,23]` (3-anchor, 45/48 folded) on 24-layer `Ternary-Bonsai-2-2B`!
        """
        cfg4 = BonsaiAlgebraicConfig.bonsai_2b(with_mtp=False)
        cfg4.algebraic.apply_periodic_anchors(24, anchor_cadence=4)
        self.assertEqual(cfg4.algebraic.anchor_barriers, [3, 7, 11, 15, 19, 23])
        self.assertEqual(cfg4.algebraic.anchor_cadence, 4)
        folded4 = sum(1 for m in cfg4.algebraic.attn_norm_modes if m == NormMode.IDENTITY_SCALE) + sum(
            1 for m in cfg4.algebraic.post_norm_modes if m == NormMode.IDENTITY_SCALE
        )
        kept4 = sum(1 for m in cfg4.algebraic.attn_norm_modes if m == NormMode.RMS_NORM) + sum(
            1 for m in cfg4.algebraic.post_norm_modes if m == NormMode.RMS_NORM
        )
        self.assertEqual(folded4, 42)
        self.assertEqual(kept4, 6)

        cfg8 = BonsaiAlgebraicConfig.bonsai_2b(with_mtp=False)
        cfg8.algebraic.apply_periodic_anchors(24, anchor_cadence=8)
        self.assertEqual(cfg8.algebraic.anchor_barriers, [7, 15, 23])
        self.assertEqual(cfg8.algebraic.anchor_cadence, 8)
        self.assertEqual(AlgebraicProfile.anchor_barriers_for_cadence(64, 4), list(range(3, 64, 4)))
        self.assertEqual(AlgebraicProfile.anchor_barriers_for_cadence(64, 8), list(range(7, 64, 8)))

        # Verify CLI `--anchor-cadence 4` parses and exports `prism.algebraic.anchor_cadence = 4`
        from bonsai_algebraic.distill import main as distill_main

        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "cli_cad4"
            rc = distill_main(
                [
                    "--synth-preset",
                    "tiny_test",
                    "--out-dir",
                    str(out_dir),
                    "--stage",
                    "tapernorm-bilinear",
                    "--steps",
                    "3",
                    "--batch-size",
                    "2",
                    "--seq-len",
                    "8",
                    "--anchor-cadence",
                    "4",
                    "--device",
                    "cpu",
                ]
            )
            self.assertEqual(rc, 0)
            rdr = BonsaiGgufReader(out_dir / "bonsai-algebraic.ptq1_0.gguf")
            self.assertEqual(rdr.metadata["prism.algebraic.anchor_cadence"], 4)
            self.assertEqual(rdr.metadata["prism.algebraic.anchor_barriers"], [3])
            rep_json = json.loads((out_dir / "distill_report.json").read_text(encoding="utf-8"))
            self.assertEqual(rep_json["algebraic_profile"]["anchor_cadence"], 4)


if __name__ == "__main__":
    unittest.main()
