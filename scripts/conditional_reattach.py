#!/usr/bin/env python3
"""Fresh local ETH worker process completing a deputy-authorized R1 voucher."""
import asyncio
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "dreggference/web/ops"), str(ROOT / "scripts")]
import bonsai_eth as eth
from bonsai_eth import bw
import conditional_mandate as mandate


def require(ok):
    if not ok:
        raise eth.Refused


class CheckedDelivery(eth.Delivery):
    def __init__(self, operator, directory, voucher, tick, *, checked):
        super().__init__(operator, directory, voucher, tick)
        self.checked = checked

    async def answered(self):
        # The cold deputy rechecked the live lease, signatures, exact
        # mandate and public arithmetic, then persisted the response.
        return self.checked


async def reattach(root, custody, capture, pins_path, model, verifier):
    channel = bytes.fromhex(custody.name)
    directory = root / "leases" / custody.name
    require(directory.is_dir() and directory.name == custody.name)
    operator = eth.Operator(root, model)
    await operator.prepare()
    worker_pins = operator.pins
    record = mandate.read_json(custody / "mandate.json")
    fenced = mandate.read_json(directory / "conditional.json")
    require(fenced == {"mandate": record["mandate"]})
    body = record["mandate"]["body"]
    require(body["channel"] == channel.hex()
            and body["worker_ed448"] == worker_pins["worker_ed448_pk"]
            and body["mldsa44_pin"] == worker_pins["worker_mldsa44_hash"])
    release = subprocess.check_output(
        [sys.executable, "-I", ROOT / "scripts/conditional_deputy.py",
         custody, capture, pins_path, root / "deployment.json", model, verifier],
        env={}, timeout=120)
    require(release == mandate.release(custody))
    response = bytes.fromhex(json.loads((capture / "receipt.json").read_bytes())["response_wire_hex"])
    require((custody / "response.bin").read_bytes() == response)
    require(not operator.finished(directory))
    operator.lease = await operator.bank.lease(channel, operator.bank.safe)
    require(not operator.lease.closed and not operator.lease.refunded)
    tick = body["tick"]
    require((directory / "credit").read_bytes() == channel + bytes([tick - 1]))
    async with operator.job:
        delivery = CheckedDelivery(operator, directory, release, tick, checked=True)
        eth.require(await eth.execute(eth.DELIVER, delivery))
        require(delivery.ack == bytes([tick]))
        require(mandate.may_collect(directory))
        await operator.collect(directory)
    observed = await operator.bank.lease(channel, operator.bank.safe)
    require(observed.closed and observed.paid == tick)
    return tick


def main():
    if len(sys.argv) != 7:
        raise SystemExit("usage: conditional_reattach.py ROOT CUSTODY CAPTURE PINS GGUF VERIFIER")
    root, custody, capture, pins, model, verifier = [Path(p).resolve(strict=True) for p in sys.argv[1:]]
    require(root.stat().st_mode & 0o077 == 0)
    with (root / "operator.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        tick = asyncio.run(reattach(root, custody, capture, pins, model, verifier))
    print(json.dumps({"paid": tick}))


if __name__ == "__main__":
    os.umask(0o077)
    try:
        main()
    except (eth.Refused, mandate.Refused, OSError, ValueError, KeyError,
            subprocess.CalledProcessError, subprocess.TimeoutExpired):
        raise SystemExit(1) from None
