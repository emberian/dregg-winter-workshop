"""C127 Fast30 analytic schedule for the measured three-block 64/128 fixture.

CPU-only, reads checked-in JSON. No TPU throughput for clear execution, full
encrypted execution or private verification is inferred from the two partial
kernel timings. Documented v5e assumptions are decimal GB/s and TOPS, as in
zkml-research/notes/tpu-perf/tpuperf/hw.py. Pass measured rates to override.
All stage floors assume their arrays cross HBM, no inter-kernel reuse, and
the selected bandwidth limit. Fusing or retaining a tile invalidates those
traffic assumptions. No VPU, latency, or unmeasured speedup is imputed.
"""

import argparse
import json
import re
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[2] / "docs/notes"
D, F, S = 64, 128, 9216
M = 2 * S  # R length per ciphertext component
LEVELS = (10, 8, 6)
WORD = 4  # device residue bytes


def load(name):
    return json.loads((ROOT / name).read_text())


def memory(record, field):
    return int(re.search(rf"\b{field}_size_in_bytes=(\d+)", record["memory"])[1])


def matvec_budget(data, bw, tops):
    # tpu_matvec.py: prepacked five u7 planes; K padded to 128.
    # Two components for each prime. Same input for gate and up.
    xla = {r["case"]: r for r in data["matvec"] if r.get("backend") == "xla"}
    spec = [("gate_up", sum(LEVELS), D, 2 * F), ("down", sum(LEVELS) - 3, F, D)]
    total_ms = raw = mxu = traffic = pack = 0
    per_group = {}
    for name, count, k, n in spec:
        row = xla[name]
        assert row["ok"] and (row["points"], row["k"], row["n"]) == (M, k, n)
        kp = row["padded_k"]
        reps = 2 * count
        total_ms += reps * row["median_ms"]
        per_group[name] = 2 * row["median_ms"]
        raw += reps * M * k * n
        mxu += reps * M * kp * n * 5
        traffic += reps * (kp * n + 5 * kp * M + WORD * n * M)
        pack += reps * (WORD * k * M + 5 * kp * M)
    result = {
        "component_calls": 2 * sum(t[1] for t in spec),
        "raw_integer_macs": raw,
        "int8_macs_with_k_padding": mxu,
        "arg_and_result_payload_bytes": traffic,
        "standalone_pack_bytes": pack,
        "prepacked_floor_ms": max(traffic / (bw * 1e6), 2 * mxu / (tops * 1e9)),
        "weighted_xla_medians_ms": total_ms,
    }
    return result, [
        l * per_group["gate_up"] + (l - 1) * per_group["down"] for l in LEVELS
    ]


def ring_budget(data, bw, tops):
    # tpu_ring_check.py: 5 probes * 2 halves * 2 bytes per half.
    # Word contraction uses four balanced signed bytes, no uint64.
    info = {r["width"]: r for r in data["ring"] if "width" in r}
    records = [(sum(LEVELS), D + 2 * F), (sum(LEVELS) - 3, F + D)]
    report = data["ring"][-1]
    assert report["checked"] == sum(c for c, _ in records) and report["m"] == 2 * M
    words = sum(c * 2 * M * w for c, w in records)
    results = report["projection_values"]
    mxu = words * 20 * 4
    assert results == sum(c * w * 10 for c, w in records)
    footprints = sum(
        c * (memory(info[w], "argument") + memory(info[w], "output"))
        for c, w in records
    )
    return {
        "int8_macs": mxu,
        "raw_x_y_words": words,
        "raw_x_y_read_bytes": words * WORD,
        "possible_extra_concatenation_bytes": 2 * words * WORD,
        "logical_result_bytes": results * 8,
        "compiler_arg_and_result_footprint_bytes": footprints,
        "logical_read_write_floor_ms": max(
            (words * WORD + 8 * results) / (bw * 1e6), 2 * mxu / (tops * 1e9)
        ),
        "measured_sum_medians_ms": report["device_ms_sum_medians"],
    }


def materialized(bw):
    # c127_gpu_uplift.rs bilinear_limbs/relin_into and c127_gpu.rs
    # mod_up32, ks_acc_rkey32, mod_down32. TPU GEMMs use the measured
    # joined gate/up layout. All other stages mirror the 32-bit Vulkan port.
    # inv/fwd each materialize a W transform and an X (I)NTT.
    # Counts below exclude key, table and bias payload reads.
    l = sum(LEVELS)
    l2 = sum(i * i for i in LEVELS)
    digits = (l2 + l) * F * M
    acc = 2 * (l + 3) * F * M
    inv = F * (l + 4 * 3) + 2 * D * 3
    fwd = F * (l2 + 2 * l + 2 * (l - 3)) + 2 * D * (l - 6)
    # PW tensor has three mul (2 reads, 1 write) and one mul-add (4).
    # ModUp copies input and diagonal, converts every off-diagonal.
    # ModDown per retained word converts (2) and subtracts/scales (3).
    # Bias affects b only; residual and grafting affect both components.
    passes = {
        "tensor": 13 * l * F * M,
        "mod_up_copies_conversion": (4 * l + 2 * l2) * F * M,
        "transforms": 4 * (inv + fwd) * M,
        "ks_zero_and_digit_accum": acc + 5 * digits,
        "mod_down_conversion_sub_scale": 10 * ((2 * l - 3) * F + (l - 6) * D) * M,
        "relin_add": 6 * l * F * M,
        "bias_residual_graft": (4 * l * F + (8 * (l - 6) + 4 * (l - 3)) * D) * M,
    }
    # Optimization target: one target prime at a time, keeping two
    # accumulators local over all its source digits. A one-channel tile
    # holds M words. This saves the initial zero write and both RMWs
    # per digit, less one completed accumulator write (=initial zeros).
    saved = 4 * digits * WORD
    # Removing just the intermediates between W and X transforms eliminates
    # one write and one read per point. This is disjoint from keeping the
    # key-switch accumulators local. Check both claims against spills.
    transform_saved = 2 * (inv + fwd) * M * WORD
    return {
        "expanded_digit_write_bytes_included_in_passes": digits * WORD,
        "switch_montgomery_products": 2 * digits,
        "tensor_montgomery_products": 4 * F * M * l,
        "forward_transforms": fwd,
        "inverse_transforms": inv,
        "radix2_butterflies": (inv + fwd) * M * 5,
        "payload_by_stage_bytes": {k: v * WORD for k, v in passes.items()},
        "floor_ms_excluding_gemm": sum(passes.values()) * WORD / (bw * 1e6),
        "fused_ks_accumulator_bytes_per_channel_per_target": 2 * M * WORD,
        "fused_ks_accumulator_savings_bytes": saved,
        "fused_ks_accumulator_floor_drop_ms": saved / (bw * 1e6),
        "fused_transform_savings_bytes": transform_saved,
        "fused_transform_floor_drop_ms": transform_saved / (bw * 1e6),
    }


def main(args):
    data = load("tpu-vfhe-v5e.json")["runs"]
    controls = load("pipeline-ffn.json")["runs"]
    fixture = load("inference-measurements.json")["original"]["runs"][0]
    assert (
        fixture["ring_n"],
        fixture["d_model"],
        fixture["d_ff"],
        fixture["packed_tokens"],
    ) == (1024, D, F, S)
    link, bw, tops = args.link, args.hbm, args.int8
    if min(link, bw, tops) <= 0:
        raise ValueError("positive rates required")
    gemm, stages = matvec_budget(data, bw, tops)
    ring = ring_budget(data, bw, tops)
    staged = materialized(bw)
    # pipeline_ffn.rs, same warm resident FP32 denominating workload.
    clear_macs = 3 * S * (D * F * 3)
    clear_bytes = 3 * 4 * (S * (3 * D + 2 * F) + 3 * D * F + 2 * F + D)
    assert all(
        t["ciphertext_bytes"] == controls[0]["ciphertext_bytes"] for t in controls
    )
    packed = controls[0]["ciphertext_bytes"]
    raw = [2 * D * M * (l - 2) * WORD for l in LEVELS]
    assert all(
        x == 2 * D * M * ((30 * (l - 2) + 7) // 8)
        for x, l in zip(packed, LEVELS, strict=True)
    )
    total = gemm["weighted_xla_medians_ms"]
    assert abs(sum(stages) - total) < 1e-7
    tap = ring["measured_sum_medians_ms"]
    staged_bytes = (
        sum(staged["payload_by_stage_bytes"].values())
        + gemm["arg_and_result_payload_bytes"]
        + gemm["standalone_pack_bytes"]
    )
    # Without stage serialization, the robust aggregate bound is a max.
    # A per-stage sum may not hold if DMA and compute overlap.
    floor = max(
        staged_bytes / (bw * 1e6), 2 * gemm["int8_macs_with_k_padding"] / (tops * 1e9)
    )
    fused_bytes = (
        staged_bytes
        - staged["fused_ks_accumulator_savings_bytes"]
        - staged["fused_transform_savings_bytes"]
    )
    fused_floor = max(
        fused_bytes / (bw * 1e6), 2 * gemm["int8_macs_with_k_padding"] / (tops * 1e9)
    )
    # Require clear time >= encrypted time / 2 to meet a twofold target.
    sensitivity = {}
    for k, t in [("gemm", total), ("gemm_plus_serial_ring", total + tap)]:
        sensitivity[k] = {
            "kernel_sum_ms": t,
            "requires_clear_ms_for_2x": t / 2,
            "clear_GMAC_per_s_at_2x": clear_macs / (t / 2) / 1e6,
        }
    # One private-checker accelerator independent from the evaluator.
    # It must repeat the two affine GEMMs per level and one full down
    # on prime G, before checking folded channels. Add only the measured
    # W_out digit fold part of that path; its other stages are unpriced.
    rows = {r["case"]: r for r in data["matvec"] if r.get("backend") == "xla"}
    checked_private = (
        2 * (sum(LEVELS) * rows["gate_up"]["median_ms"] + 3 * rows["down"]["median_ms"])
        + data["channel"][-1]["sum_median_ms"]
    )
    # At fixed component speed, link demand for a steady stream of
    # independent jobs (D2H only). A fresh job also has a pipeline drain.
    drain = 0.0
    done = 0.0
    for stage, size in zip(stages, raw, strict=True):
        done += stage
        drain = max(done, drain) + size / (link * 1e6)
    private = {
        "raw_layer_d2h_bytes": raw,
        "wire_layer_bytes": packed,
        "raw_input_h2d_bytes": 2 * D * M * max(LEVELS) * WORD,
        "compressed_wire_upload_bytes": fixture["client_upload_bytes"]
        + fixture["eval_keys_bytes"],
        "transfer_only_ms": sum(raw) / (link * 1e6),
        "GB_s_at_gemm_cadence": sum(raw) / (total * 1e6),
        "GB_s_at_staged_floor_cadence": sum(raw) / (floor * 1e6),
        "gemm_and_async_copy_only_ms": drain,
        "gemm_and_blocking_copy_only_ms": total + sum(raw) / (link * 1e6),
        "separate_trusted_tpu_partial_ms": checked_private,
        "ms_left_at_gemm_cadence_for_other_checks": total - checked_private,
        "trusted_tpu_unpriced": [
            "tensor",
            "switch",
            "transforms",
            "rounding",
            "other folds",
            "wire checks",
        ],
        "Ryzen_median_serial_check_ms": [
            median(t["check_ms"] for t in r["trials"] if t["mode"] == "Serial")
            for r in controls
        ],
        "Ryzen_vulkan_checked_vs_clear": [
            r["medians"]["checked_vs_clear"] for r in controls
        ],
    }
    print(
        json.dumps(
            {
                "rates": {
                    "HBM_GB_s": bw,
                    "link_GB_s_assumption": link,
                    "int8_TOPS": tops,
                },
                "clear": {
                    "macs": clear_macs,
                    "fp32_staged_bytes": clear_bytes,
                    "fp32_staged_traffic_floor_ms": clear_bytes / (bw * 1e6),
                },
                "encrypted_gemm": gemm,
                "ring_only": ring,
                "staged_non_gemm": staged,
                "staged_payload_bytes": staged_bytes,
                "literal_staged_floor_ms": floor,
                "requires_clear_ms_for_staged_2x": floor / 2,
                "if_both_fusions_no_spill_floor_ms": fused_floor,
                "calibrated_break_even": sensitivity,
                "private_checker": private,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--link", type=float, default=32, help="hypothetical decimal D2H GB/s"
    )
    p.add_argument("--hbm", type=float, default=820)
    p.add_argument("--int8", type=float, default=394)
    main(p.parse_args())
