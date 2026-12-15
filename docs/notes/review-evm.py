"""Offline probes for benchmark evidence. Pass --gate to fail on missing controls.

This runs the current harness functions with recorded samples or synthetic receipts.
No EVM execution, network call, process launch or proof generation is measured.
"""
import argparse
import contextlib
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "dreggference/scripts"


def receipt_controls(optimize):
    # Compile the actual sender under each Python mode, with local RPC responses.
    ns = {"__file__": str(SCRIPTS / "row_effects.py"), "__name__": "probe"}
    path = Path(ns["__file__"])
    try:
        exec(compile(path.read_text(), str(path), "exec", optimize=optimize), ns)
    except RuntimeError:
        if optimize:
            return "refused optimized mode"
        raise
    outcomes = []
    for actual, expected in [(1, True), (0, False), (1, False), (0, True)]:
        def rpc(method, *_):
            return {"eth_accounts": ["fixture"], "eth_sendTransaction": "synthetic",
                    "eth_getTransactionReceipt": {"status": hex(actual)}}[method]

        send = ns["transaction_sender"](rpc)
        try:
            send(b"test", success=expected)
            accepted = True
        except (AssertionError, RuntimeError, ValueError):
            accepted = False
        outcomes.append(accepted)
    return outcomes


def replay_control():
    script = SCRIPTS / "price_p3.py"
    fixture = json.loads((ROOT / "docs/notes/p3-binary-whir.json").read_text())
    responses = [json.dumps(s).encode() for s in fixture["samples"]]
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "saved.json"
        args = [str(script), "--exe", "mock", "--revision", fixture["revision"], "--save", str(out)]
        with patch.object(sys, "argv", args), patch("subprocess.check_output", side_effect=responses), \
             contextlib.redirect_stdout(io.StringIO()):
            runpy.run_path(str(script), run_name="__main__")
        saved = json.loads(out.read_text())
        def replay():
            with patch.object(sys, "argv", [str(script), "--replay", str(out)]), contextlib.redirect_stdout(io.StringIO()):
                runpy.run_path(str(script), run_name="__main__")
        replay()
        out.write_text(json.dumps(dict(saved, revision="0" * 40)))
        with contextlib.redirect_stderr(io.StringIO()):
            try:
                replay()
            except SystemExit as e:
                if e.code != 2:
                    raise
            else:
                raise RuntimeError("changed revision was accepted")
        # Check only the reader's required metadata, not the claimed binary provenance.
        return {key: saved.get(key) == fixture[key] for key in ("revision", "cases", "samples")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gate", action="store_true")
    args = parser.parse_args()
    sys.path.insert(0, str(SCRIPTS))
    outcomes = {str(mode): receipt_controls(mode) for mode in (0, 1)}
    metadata = replay_control()
    passed = all(o in ([True, True, False, False], "refused optimized mode")
                 for o in outcomes.values()) and all(metadata.values())
    print(json.dumps(dict(receipt_acceptance=outcomes, recorded_case_roundtrip=metadata, passed=passed)))
    if args.gate and not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
