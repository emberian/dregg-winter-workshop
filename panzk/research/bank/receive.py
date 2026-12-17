"""Offline consumer. The caller supplies a trusted block policy, never a bank from a sender."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# experiment.isolate ships the verifier alongside this file in a cold reader.
FOOTER_OPEN = HERE / "footer-open"
if not FOOTER_OPEN.is_file():
    FOOTER_OPEN = Path(os.environ.get("FOOTER_OPEN", HERE.parents[2] / "consensus/target/debug/footer-open"))


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def opening(slot, version, block, witness):
    """Ask the native verifier to open a receiver-selected block."""
    request = dict(slot=slot, version=version, block=block.hex(), footer=witness)
    try:
        result = subprocess.run([FOOTER_OPEN], input=json.dumps(request), text=True,
                                capture_output=True, timeout=10)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError("build footer-open or set FOOTER_OPEN") from exc
    check(result.returncode == 0, result.stderr.strip() or "footer refused")
    return json.loads(result.stdout)


def load(path):
    with (gzip.open if path.suffix == ".gz" else open)(path, "rb") as f:
        limit = 32 << 20
        data = f.read(limit + 1)
        if len(data) > limit:
            raise ValueError("workshop file budget")
        return json.loads(data)


def receive(policy, edge, proof, schedule, fragments=None):
    block = bytes.fromhex(policy["block"])
    opened = opening(policy["slot"], policy["version"], block, edge["footer"])
    # Construct exactly one normalized input. Never reopen the sender's path
    # between validating the footer and proving the bank relation.
    witness = {k: edge[k] for k in ("genesis", "parent_inner", "parent_raw", "signatures", "changes")}
    witness["last"] = opened["last"]
    local = dict(bank=opened["bank"], routes=policy["routes"])
    if schedule in ("fragment","frontier","reuse","cached","classical-reuse","classical-cached"):
        if (proof is None) != (schedule=="frontier"):
            raise ValueError("wrong mode for selected evidence")
        local["registration"] = policy["registration"]
        local["fragment_sha256"] = policy["fragment_sha256"]
    with tempfile.TemporaryDirectory() as tmp:
        v, p = Path(tmp)/"edge", Path(tmp)/"policy"
        v.write_text(json.dumps(witness))
        p.write_text(json.dumps(local))
        method = "replay" if proof is None else "accept"
        cmd = [HERE/"target/release/bank-xof", method, v, proof or "-", schedule, p]
        if schedule in ("reuse","cached","classical-reuse","classical-cached"):
            if fragments is None:
                raise ValueError("missing subtree certificate or receiver state")
            cmd.append(fragments)
        result = json.loads(subprocess.check_output(cmd))
    if schedule in ("classical-reuse","classical-cached"):
        result["security"] = "Classical128"
    return dict(result, slot=policy["slot"], block=block.hex(), bank=opened["bank"],
                genesis=witness["genesis"], method=method)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path)
    parser.add_argument("edge", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--proof", type=Path)
    mode.add_argument("--native", action="store_true")
    parser.add_argument("--schedule", default="shared")
    args = parser.parse_args()
    print(json.dumps(receive(load(args.policy), load(args.edge), args.proof, args.schedule)))
