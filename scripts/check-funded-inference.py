#!/usr/bin/env python3
"""Drive the local SDK example over its browser API, including worker exits."""
import argparse
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
import tempfile
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
EXE = Path(os.getenv("CARGO_TARGET_DIR", ROOT / "target")) / "debug/examples/funded_inference"


BUILD = "DSIG_THREADS=2 cargo build --profile test --offline --locked -j2 -p dreggference-sdk --example funded_inference"


def interrupt(controller, tmp, request, step):
    # Detect the actual durable challenge, not a machine-dependent delay.
    journal, = tmp.glob("funded-demo-*/client")
    previous = journal.read_bytes()
    pid = step["pid"]
    with ThreadPoolExecutor(1) as executor:
        future = executor.submit(request, "step", step["version"])
        until = time.monotonic() + 30
        while journal.read_bytes() == previous:
            if future.done() or time.monotonic() >= until:
                raise RuntimeError("Did not observe the unpaid challenge")
            time.sleep(0.003)
        # Only signal the private child of this isolated test session.
        if pid == controller.pid or os.getsid(pid) != controller.pid:
            raise RuntimeError("Unexpected worker process")
        os.kill(pid, signal.SIGKILL)
        interrupted = future.result()
    assert interrupted["interrupted"]
    assert interrupted["phase"] == "offline" and interrupted["error"], interrupted
    assert interrupted["tokens"] == step["tokens"] and interrupted["paid"] == 2
    print("Worker stopped during token 2. Token 1 remains paid.", flush=True)
    resumed = request("resume", interrupted["version"])
    assert not resumed["interrupted"]
    assert not resumed["error"], resumed["error"]
    assert resumed["pid"] != pid and resumed["paid"] == 4, resumed
    assert resumed["tokens"][:1] == step["tokens"]
    assert request("resume", interrupted["version"])["tokens"] == resumed["tokens"]
    offline = request("disconnect", resumed["version"])
    # Retain an old copy of our own file to model a worker losing its journal.
    worker = journal.with_name("worker")
    worker.rename(worker.with_name("unavailable"))
    closed = request("collect", offline["version"])
    assert not closed["error"] and closed["phase"] == "settled", closed
    assert (closed["paid"], closed["recovered"]) == (4, 136)
    print("Same request finished once. Worker journal unavailable, 4 collected and 136 recovered.")


def exercise(origin, args, controller, tmp):
    real = "DREGG_BONSAI_2B_GGUF" in os.environ

    def request(op, version=None):
        headers = {"Origin": origin, "X-Workshop": "local"}
        if version is not None:
            headers["X-Workshop-Version"] = version
        req = Request(f"{origin}/{op}", headers=headers, method="GET" if op == "state" else "POST")
        until = time.monotonic() + (3600 if real else 180)
        last_stage = None
        while True:
            with urlopen(req, timeout=10) as reply:
                state = json.load(reply)
                if reply.status != 202:
                    return state
            if time.monotonic() >= until:
                raise RuntimeError(f"Timed out during {state['busy']} ({state['stage']})")
            if state["stage"] != last_stage:
                print(state["busy"], state["stage"], state["elapsedMs"], "ms", flush=True)
                last_stage = state["stage"]
            time.sleep(0.5 if real else 0.08)
            req = Request(f"{origin}/state")

    state = request("state")
    if not {"real2b", "projections", "interrupted", "modelCommitment"} <= state.keys():
        raise SystemExit(f"Old controller API at {EXE}. Rebuild with {BUILD}")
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
    if args.interrupt:
        return interrupt(controller, tmp, request, step)
    if args.single:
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
    steps = parser.add_mutually_exclusive_group()
    steps.add_argument("--interrupt", action="store_true", help="terminate the synthetic test worker during the second proof")
    parser.add_argument("--registered", action="store_true", help="load independently registered 2B commitment")
    steps.add_argument("--single", action="store_true", help="collect after the first verified token")
    parser.add_argument("--synthetic", action="store_true", help="use the small four-layer fixture")
    args = parser.parse_args()
    if args.synthetic == ("DREGG_BONSAI_2B_GGUF" in os.environ):
        parser.error("set DREGG_BONSAI_2B_GGUF or pass --synthetic, exclusively")
    if args.interrupt and not args.synthetic:
        parser.error("--interrupt requires --synthetic")
    if args.synthetic and args.registered:
        parser.error("--registered requires the pinned GGUF")
    if not EXE.exists():
        raise SystemExit(f"Missing {EXE}. Build with {BUILD}")
    sdk = ROOT / "dreggference/crates/dreggference-sdk"
    node = sdk.parent / "dreggference-node/src/bonsai_engine"
    inputs = [sdk / "examples/funded_inference.rs", sdk / "tests/support/auction.rs",
              node.with_suffix(".rs"), node / "meter.rs",
              *node.glob("meter/*.rs"), *(sdk / "examples/funded_inference").glob("*.*")]
    newest = max(inputs, key=lambda p: p.stat().st_mtime_ns)
    if newest.stat().st_mtime_ns > EXE.stat().st_mtime_ns:
        raise SystemExit(f"{EXE} predates {newest.name}. Rebuild with {BUILD}")
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "DSIG_THREADS": "2", "TMPDIR": tmp}
        cmd = [EXE]
        if args.synthetic:
            cmd.append("--synthetic")
        if args.registered:
            cmd.append("--registered")
        with subprocess.Popen(cmd, env=env, text=True, stdout=subprocess.PIPE,
                              start_new_session=True) as controller:
            try:
                with selectors.DefaultSelector() as ready:
                    ready.register(controller.stdout, selectors.EVENT_READ)
                    if not ready.select(60 if args.synthetic else 1800):
                        raise SystemExit(f"Timed out starting {EXE}")
                    url = controller.stdout.readline().strip()
                if not url.startswith("http://127.0.0.1:"):
                    raise SystemExit(f"{EXE} failed before opening the local controller")
                exercise(url.rstrip("/"), args, controller, Path(tmp))
            finally:
                controller.terminate()
