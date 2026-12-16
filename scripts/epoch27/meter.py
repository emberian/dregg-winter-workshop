#!/usr/bin/env python3
"""Counterfactual BSGS scan meter, using the nine-row 27B acceptance workload.

No currency, funding, or production authorization. One unit is the work of
one input row through 16 layers. Each quarter ends at the same GQA cadence.
Generate *separate* offers for prefill and decode. A provider_market::Plan
does not allow the same payee twice. This would require new price, model
and admission policy on both sides of the current 2B R1 service.

A tick is earned only on durable voucher delivery. A final group voucher
also requires checking and persisting the pass. The simulated operator
pauses after each group until paid. A disconnected buyer can still withhold
the last voucher. At expiry a payer refund races an uncollected claim.

The optional correction inventory is a separate deliverable. See
scripts/epoch27/check_inventory.rs for a standalone arithmetic check.
No existing receipt, payment or settlement path pays for this inventory.
"""

import argparse
import json
from pathlib import Path

from plan import BONSAI, SLOTS

MEASUREMENTS = Path(__file__).resolve().parents[2] / "docs/notes/epoch27.json"
GROUP = 64
PASSES = (5, 1, 1, 1, 1)
LIMIT = len(PASSES) * len(BONSAI)


def resources(shapes):
    return dict(
        macs_per_row=sum(k * n for k, n in shapes),
        live_bytes_per_row=8 * sum(k + n for k, n in shapes),
        header_bytes_per_batch=4 * len(shapes),
        full_bank_bytes=SLOTS * 8 * sum(n for _, n in shapes),
    )


def stop(cut, delivery="durable"):
    """Stop after cut successful responses. Earlier voucher ACKs are known.

    At a boundary compare a withheld voucher, persisted voucher, or missing
    ACK. Missing ACK is *not* evidence that the voucher failed to arrive.
    """
    if not 0 <= cut <= LIMIT or delivery not in ("durable", "withheld", "unknown"):
        raise ValueError("invalid cut or delivery")
    groups, partial = divmod(cut, GROUP)
    boundary = cut > 0 and partial == 0
    if not boundary and delivery != "durable":
        raise ValueError("last-voucher scenario requires a nonzero group boundary")
    # Prefill is reserved at cut zero. Decode activates on its first query.
    funded = 20 + (16 if cut > len(BONSAI) else 0)
    choices = [groups] if delivery == "durable" else [groups - 1]
    if delivery == "unknown":
        choices.append(groups)
    states = []
    for released in choices:
        prefill, decode = min(released, 4), max(0, released - 4)
        earned = 5 * prefill + decode
        states.append(dict(
            prefill_ticks=prefill, decode_ticks=decode,
            worker_claim_if_included=earned, buyer_return_if_settled=funded - earned,
            uncredited_calls=cut - released * GROUP,
            # A credit frontier is not proof of saved model state. A lost
            # ACK must be reconciled before funding a replacement suffix.
            credit_through_call=released * GROUP,
            billed_units_in_incomplete_pass=(released % 4) * (5 if released < 4 else 1)
            if cut % len(BONSAI) else 0,
        ))
    return dict(calls=cut, passes_delivered=cut // len(BONSAI),
                funded_scan_units=funded, possible_ledger_states=states)


def report():
    groups = [resources(BONSAI[i:i + GROUP]) for i in range(0, len(BONSAI), GROUP)]
    if len(groups) != 4 or any(group != groups[0] for group in groups):
        raise ValueError("the four groups no longer have equal work")
    g = groups[0]
    data = json.loads(MEASUREMENTS.read_text())
    initial = data["epoch_initial"]["preparation"]
    batch = data["epoch"]["preparation"]
    if batch["matrix_count"] != len(BONSAI) or data["epoch"]["transcript"] != data["reference"]["transcript"]:
        raise ValueError("unmatched benchmark")
    return dict(
        resource_unit=g,
        proposed_orders=[
            dict(kind="five-row prefill", ticks=4, units_per_tick=5),
            dict(kind="four one-row decode passes", ticks=16, units_per_tick=1),
        ],
        total_live=dict(
            scan_units=36, macs=g["macs_per_row"] * 36,
            ciphertext_bytes=g["live_bytes_per_row"] * 36 + g["header_bytes_per_batch"] * 20,
            mask_bytes_for_requested_rows=g["full_bank_bytes"] * 36 // SLOTS,
            full_bank_bytes_no_controls=g["full_bank_bytes"] * 4,
        ),
        # A separate proposed mask order. Precompute and deliver only the
        # next 16-layer group before requiring credit. Its price is not a
        # scan price. One full key/matrix bank still contains 64 slots.
        optional_portable_inventory=dict(
            groups=4, projections_per_group=GROUP,
            generated_bytes_per_group=g["full_bank_bytes"],
            delivered_bytes_per_group=g["full_bank_bytes"] * sum(PASSES) // SLOTS,
            extra_download_bytes=g["full_bank_bytes"] * 4 * sum(PASSES) // SLOTS,
        ),
        measured_seconds=dict(
            reusable_public_compile=batch["stage_s"]["compile"],
            buyer_sketch_setup=batch["stage_s"]["sketch"],
            initial_live_parts_only=initial["separate_live_mask_s"],
            optimized_both_full_banks_including_control=batch["stage_s"]["batch"],
            full_preparation_including_control=batch["total_wall_s"],
        ),
    )


def check():
    plan = report()
    assert plan["total_live"] == dict(scan_units=36, macs=218942668800,
                                      ciphertext_bytes=436474880,
                                      mask_bytes_for_requested_rows=280756224,
                                      full_bank_bytes_no_controls=1996488704)
    portable = plan["optional_portable_inventory"]
    assert portable["extra_download_bytes"] == plan["total_live"]["mask_bytes_for_requested_rows"]
    assert portable["delivered_bytes_per_group"] == 70_189_056
    for cut in range(LIMIT + 1):
        delivery = "unknown" if cut > 0 and cut % GROUP == 0 else "durable"
        result = stop(cut, delivery)
        for state in result["possible_ledger_states"]:
            assert 0 <= state["uncredited_calls"] <= GROUP
            assert state["worker_claim_if_included"] + state["buyer_return_if_settled"] == result["funded_scan_units"]
            assert state["credit_through_call"] + state["uncredited_calls"] == cut
    assert [s["worker_claim_if_included"] for s in stop(256, "unknown")["possible_ledger_states"]] == [15, 20]
    assert stop(255)["passes_delivered"] == 0
    assert stop(255)["possible_ledger_states"][0]["billed_units_in_incomplete_pass"] == 15
    assert stop(511)["possible_ledger_states"][0]["billed_units_in_incomplete_pass"] == 3
    assert stop(256, "withheld")["passes_delivered"] == 1
    assert stop(1280, "withheld")["possible_ledger_states"][0]["worker_claim_if_included"] == 35
    assert stop(1280)["possible_ledger_states"][0]["worker_claim_if_included"] == 36


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", type=int, help="successful responses, 0..1280")
    parser.add_argument("--delivery", choices=["durable", "withheld", "unknown"], default="durable")
    parser.add_argument("--check", action="store_true", help="check every possible disconnect position")
    args = parser.parse_args()
    if args.check:
        check()
    result = report()
    if args.cut is not None:
        try:
            result["stop"] = stop(args.cut, args.delivery)
        except ValueError as exc:
            parser.error(str(exc))
    elif args.delivery != "durable":
        parser.error("--delivery needs --cut")
    print(json.dumps(result, indent=2))
