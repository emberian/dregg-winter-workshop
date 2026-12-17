#!/usr/bin/env python3
"""Cold, keyless local deputy for one preauthorized encrypted projection."""
import asyncio
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "dreggference/web/ops"), str(ROOT / "scripts")]
import bonsai_eth as eth
import conditional_mandate as mandate


def require(ok):
    if not ok:
        raise mandate.Refused


def request_bytes(record):
    return mandate.request_wire(*(bytes.fromhex(record[name]) for name in
                                  ("qauth_wire_hex", "query_wire_hex", "ksk_wire_hex")))


def main():
    if len(sys.argv) != 7:
        raise SystemExit("usage: conditional_deputy.py CUSTODY CAPTURE PINS DEPLOYMENT GGUF VERIFIER")
    custody, capture, pins_path, deployment, model, verifier = map(Path, sys.argv[1:])
    require(custody.name == capture.name or capture.name == "capture")
    record = mandate.read_json(custody / "mandate.json")
    signed = record["mandate"]
    body = signed["body"]
    voucher = bytes.fromhex(record["voucher"])
    request = json.loads((capture / "request.json").read_bytes())
    receipt = json.loads((capture / "receipt.json").read_bytes())
    pins = json.loads(pins_path.read_bytes())
    wire = request_bytes(request)
    channel = bytes.fromhex(body["channel"])
    bank = eth.Escrow(json.loads(deployment.read_bytes()))
    require(bank.chain == 31337 and bank.rpc.local)
    lease = asyncio.run(bank.lease(channel, bank.safe))
    mandate.check_authority(
        signed, channel=channel, lease=lease, owner=bank.owner, bank=bank,
        request=wire, prefix_sha256=body["prefix_sha256"], voucher=voucher,
        now=int(__import__("time").time()), expected_session=bytes.fromhex(body["session"]),
        expected_model=bytes.fromhex(eth.bw.MODEL_SHA),
        expected_worker_ed448=bytes.fromhex(pins["worker_ed448"]),
        expected_mldsa44_pin=bytes.fromhex(pins["mldsa44_pin"]))
    require(body["request_sha256"] == pins["request_sha256"])
    require(body["worker_ed448"] == pins["worker_ed448"]
            and body["mldsa44_pin"] == pins["mldsa44_pin"])
    report = subprocess.run(
        [verifier, "verify", capture / "request.json", capture / "receipt.json", pins_path, model],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=90)
    require(report.returncode == 0)
    checked = json.loads(report.stdout)
    response = bytes.fromhex(receipt["response_wire_hex"])
    require(checked["valid"] is True
            and checked["request_sha256"] == body["request_sha256"]
            and checked["response_sha256"] == mandate.digest(response)
            and checked["seq"] == pins["seq"]
            and checked["matrix"] == pins["matrix_idx"]
            and pins["seq"] in (24, 48)
            and pins["matrix_idx"] == pins["seq"] - 1)

    def verified(outstanding, actual_request, actual_response):
        require(outstanding == body and actual_request == wire and actual_response == response)
        return dict(valid=True, request_sha256=checked["request_sha256"],
                    response_sha256=checked["response_sha256"], channel=body["channel"],
                    session=body["session"], worker=body["worker"],
                    model_sha256=body["model_sha256"])

    released = mandate.publish(custody, wire, response, verified)
    require(released == voucher and mandate.release(custody) == voucher)
    sys.stdout.buffer.write(released)


if __name__ == "__main__":
    os.umask(0o077)
    try:
        main()
    except (mandate.Refused, eth.Refused, ValueError, KeyError, OSError,
            subprocess.TimeoutExpired, json.JSONDecodeError):
        raise SystemExit(1) from None
