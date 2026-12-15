"""Match Osaka receipt scopes to the pinned SEAL paper data, without inventing missing spends."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

URL = "https://raw.githubusercontent.com/Polylog-Labs/seal-mono-repo/v0.3.0-rc.1/benchmarks/2026-12-13.json"
SHA = "28c8273eb3b86e30665a04e566547b05727bf2b802b7472f254a7a923d8fe7ef"


def compare(report, reference):
    if report["hardfork"] != "osaka":
        raise ValueError("Use deposit_gas.py --hardfork osaka")
    if hashlib.sha256(reference).hexdigest() != SHA:
        raise ValueError("Reference data differs from the December 13 release")
    baseline = json.loads(reference)
    print(report["anvil"], "runtime", report["runtimeSha256"])
    print(baseline["environment"]["chain"])
    print("Receipt gas / calldata bytes    DreggFi                 SEAL")
    print("Deployment, setup and later root publication are excluded from each action.")
    for key in ("deposit-eth-first", "deposit-eth-idle", "commit-root",
                "deposit-eth-first-and-commit", "deposit-eth-repeat-and-commit",
                "verify-transfer", "transfer-self", "transfer-relayed", "withdraw-eth-two",
                "intent-fill", "intent-fill-two", "rfq"):
        def cell(data):
            row = data["receipts"].get(key)
            return f'{row["gas"]:,} / {row["calldataBytes"]:,}' if row else "—"
        print(f"{key:32}{cell(report):24}{cell(baseline)}")
    print("Missing receipts stay empty. An opening or a local proof cannot fill a settlement row.")
    print("SEAL verifier execution only", baseline["verifierExecutionGas"]["test_verify_transfer"])
    for n, batch in baseline["withdrawalBatches"].items():
        total = sum(batch[k]["gas"] for k in ("fri", "inputs", "certify", "settle"))
        print(f"SEAL withdrawals x{n} over four transactions, {total:,} gas, {total/int(n):,.1f} per action")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--reference", type=Path, help="offline copy of " + URL)
    args = parser.parse_args()
    if args.reference:
        blob = args.reference.read_bytes()
    else:
        with urlopen(URL, timeout=20) as response:
            blob = response.read()
    compare(json.loads(args.receipts.read_text()), blob)
