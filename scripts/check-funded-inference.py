#!/usr/bin/env python3
"""Drive the local SDK example over its browser API, including worker exits."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
EXE = Path(os.getenv("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/funded_inference"


def exercise(origin, single):
    real = "DREGG_BONSAI_2B_GGUF" in os.environ

    def request(op, version=None):
        headers = {"Origin": origin, "X-Workshop": "local"}
        if version is not None:
            headers["X-Workshop-Version"] = version
        req = Request(f"{origin}/{op}", headers=headers, method="GET" if op == "state" else "POST")
        with urlopen(req, timeout=1800 if real else 120) as reply:
            return json.load(reply)

    state = request("state")
    assert state["phase"] == "ready"
    assert state["real2b"] is real
    assert state["projections"] == (97 if real else 17)
    if real:
        assert state["modelCommitment"] == "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e"
    print("Testing", state["tier"], state["projections"], "projections per pass", flush=True)

    def action(op):
        nonlocal state
        state = request(op, state["version"])
        assert state["error"] is None, state
        assert state["paid"] == 2 * len(state["tokens"])
        for tick, item in enumerate(state["tokens"], 1):
            assert item["tick"] == tick and item["bytes"] > 0
            assert len(bytes.fromhex(item["sha256"])) == 32
        text = bytes.fromhex(state["outputHex"]).decode()
        assert bool(text) == (real and bool(state["tokens"]))
        if op in ("step", "drop"):
            if real:
                print("Sampled continuation", repr(text), flush=True)
            print(op, state["tokens"][-1], flush=True)
        return state

    # An old browser tab must never release another tick.
    first = action("fund")
    step = action("step")
    stale = request("step", first["version"])
    assert stale["error"] and stale["tokens"] == step["tokens"]
    assert stale["version"] == step["version"]
    if single:
        assert action("disconnect")["pid"] is None
        settled = action("collect")
        assert settled["phase"] == "settled" and settled["recovered"] == 138
        print("One token, 2 collected and 138 recovered", flush=True)
        return
    lost = action("drop")
    assert lost["pending"] and lost["pid"] is None and lost["paid"] == 4
    assert request("state") == lost
    resumed = action("resume")
    assert resumed["pid"] != first["pid"] and resumed["tokens"] == lost["tokens"]
    assert not resumed["pending"]
    assert action("step")["tokens"][:2] == lost["tokens"]
    assert action("disconnect")["pid"] is None
    settled = action("collect")
    assert settled["phase"] == "settled" and settled["recovered"] == 134
    print("Payment retry, restart, 6 earned and 134 recovered", flush=True)

    action("reset")
    action("fund")
    action("disconnect")
    assert action("refund")["recovered"] == 140
    print("No work, 140 recovered", flush=True)

    action("reset")
    action("fund")
    for _ in range(4):
        action("step")
    assert action("drop")["paid"] == 10
    settled = action("collect")
    assert settled["recovered"] == 130 and not settled["pending"]
    refused = request("collect", settled["version"])
    assert refused["error"] and refused["tokens"] == settled["tokens"]
    state = request("state")
    assert state["phase"] == "settled" and state["recovered"] == 130
    print("Full cap, 10 collected without resuming, 130 recovered", flush=True)
    action("reset")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--single", action="store_true", help="collect after the first verified token")
    parser.add_argument("--synthetic", action="store_true", help="use the small four-layer fixture")
    args = parser.parse_args()
    if args.synthetic == ("DREGG_BONSAI_2B_GGUF" in os.environ):
        parser.error("set DREGG_BONSAI_2B_GGUF or pass --synthetic, exclusively")
    if not EXE.exists():
        raise SystemExit("First build with cargo build --profile test -j2 -p dreggference-sdk --example funded_inference")
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "DSIG_THREADS": "2", "TMPDIR": tmp}
        cmd = [EXE, "--synthetic"] if args.synthetic else [EXE]
        with subprocess.Popen(cmd, env=env, text=True, stdout=subprocess.PIPE) as controller:
            try:
                url = controller.stdout.readline().strip()
                assert url.startswith("http://127.0.0.1:"), url
                exercise(url.rstrip("/"), args.single)
            finally:
                controller.terminate()
