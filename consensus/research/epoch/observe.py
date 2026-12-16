"""Local single-validator epoch crossing. Creates an isolated, private test ledger."""

import http.client
import json
import os
import subprocess
import sys
import time
from pathlib import Path


def rpc(method, *params):
    c = http.client.HTTPConnection("127.0.0.1", 28421, timeout=4)
    try:
        c.request(
            "POST",
            "/",
            json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}),
            {"Content-Type": "application/json"},
        )
        result = json.load(c.getresponse())
        if "error" in result:
            raise RuntimeError(result["error"])
        return result["result"]
    finally:
        c.close()


def cmd(*args):
    return subprocess.check_output(args, text=True, timeout=20).strip()


def collect(d):
    d.mkdir(mode=0o700)
    payer = d / "test-payer.json"
    stake = d / "test-stake.json"
    for key in [payer, stake]:
        cmd("solana-keygen", "new", "--silent", "--no-bip39-passphrase", "-o", key)
    pk = cmd("solana-keygen", "pubkey", payer)
    cli = ["solana", "--url", "http://127.0.0.1:28421", "--keypair", payer]
    with (d / "stdout.log").open("w") as log:
        proc = subprocess.Popen(
            [
                "solana-test-validator",
                "--alpenglow",
                "--quiet",
                "--ledger",
                d / "ledger",
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                "28421",
                "--faucet-port",
                "28423",
                "--dynamic-port-range",
                "28500-28600",
                "--slots-per-epoch",
                "32",
                "--mint",
                pk,
            ],
            stdout=log,
            stderr=log,
            env=dict(os.environ, LD_PRELOAD=str(Path("loopback.so").resolve())),
        )
        try:
            samples = []
            for _ in range(550):
                if proc.poll() is not None:
                    raise RuntimeError(log.name)
                try:
                    slot = rpc("getSlot", {"commitment": "finalized"})
                except (OSError, RuntimeError):
                    time.sleep(0.2)
                    continue
                if slot >= 3 + 32 * len(samples):
                    if not samples:
                        if rpc("getBalance", pk)["value"] == 0:
                            raise RuntimeError("unexpected validator")
                        schedule = rpc("getEpochSchedule")
                        print(schedule, flush=True)
                    tables = [rpc("getVatActiveSetRankMap", 32 * i) for i in range(4)]
                    samples.append(tables)
                    print(
                        slot,
                        [x["value"] and x["value"]["totalStake"] for x in tables],
                        flush=True,
                    )
                    if len(samples) == 1:
                        [rank] = tables[0]["value"]["validators"]
                        cmd(*cli, "create-stake-account", stake, "100")
                        sig = cmd(
                            *cli,
                            "delegate-stake",
                            cmd("solana-keygen", "pubkey", stake),
                            rank["votePubkey"],
                        )
                        activation = rpc("getSlot", {"commitment": "finalized"})
                        print("delegated", activation, flush=True)
                    if len(samples) == 3:
                        (d / "samples.json").write_text(
                            json.dumps(
                                {
                                    "schedule": schedule,
                                    "samples": samples,
                                    "delegation": sig,
                                    "confirmed_by": activation,
                                }
                            )
                        )
                        return
                time.sleep(0.2)
            raise TimeoutError("epochs")
        finally:
            proc.terminate()
            proc.wait(timeout=15)


if __name__ == "__main__":
    collect(Path(sys.argv[1]))
