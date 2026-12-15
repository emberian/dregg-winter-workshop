"""Offline CLI regressions. No wallet, RPC, browser or workspace build required.

Run python3 scripts/test_workshop_scripts.py. Set WORKSHOP_TEST_FORGE=1 to
include the generated WHIR refusal test with Forge and a local solc.
"""
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parent


def executable(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o700)


class Sandbox(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="workshop-check-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.env = dict(os.environ, HOME=str(self.root), TMPDIR=str(self.root),
                        PATH=f"{self.bin}:/usr/bin:/bin", DSIG_THREADS="2")

    def script(self, name):
        script = self.root / "scripts" / name
        script.parent.mkdir(exist_ok=True)
        return shutil.copy(SCRIPTS / name, script)


class Budget(Sandbox):
    def test_stage_accounting(self):
        peak = runpy.run_path(str(SCRIPTS / "dregg-budget"))["peak"]
        self.assertEqual(peak(1, 2, 9, 0, buffer=4), 13)
        self.assertEqual(peak(2, 2, 9, 0, buffer=4), 26)
        self.assertEqual(peak(2, 2, 9, 0, buffer=4, shared=True), 22)
        self.assertEqual(peak(4, 2, 9, 1), 22)
        self.assertEqual(peak(4, 2, 9, 1, retained=1), 31)
        self.assertEqual(peak(4, 2, 9, 1, retained=4), 40)

    def test_invalid_retention_before_wallet_access(self):
        for flags in (["--retained-stages", "-1"], ["--retained-stages", "2"],
                      ["--retained-stages", "1", "--no-reuse"]):
            result = subprocess.run([SCRIPTS / "dregg-budget", *flags], env=self.env,
                                    capture_output=True, timeout=5)
            self.assertEqual(result.returncode, 2, result.stderr)

    def test_terminal_profiles(self):
        # The cost-floor and evidence scripts also consume RUNS and stage() via run_path.
        source = runpy.run_path(str(SCRIPTS / "solana-terminal-costs"))
        for row in source["workloads"]():
            legs = source["RUNS"][row.profile][1:1 + row.spends]
            size = max(leg[0] for leg in legs)
            self.assertEqual(source["stage"](size), source["reserve"](row.stage_bytes))
            self.assertEqual(row.packets, sum(leg[2] for leg in legs) + 2 * row.deposits)

    def test_cli_reserve(self):
        # Use a fictitious account with zero balance. Never read real credentials.
        wallets = self.root / ".config/dreggfi/wallets.json"
        wallets.parent.mkdir(parents=True)
        wallets.write_text(json.dumps({"local": {"network": "Solana Devnet", "address": "fixture"}}))
        main = runpy.run_path(str(SCRIPTS / "dregg-budget"))["main"]

        def fake_rpc(_, method, *args):
            if method == "getMinimumBalanceForRentExemption":
                return args[0]
            return {"getGenesisHash": "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
                    "getBalance": {"value": 0}, "eth_chainId": "0xaa36a7"}[method]

        for extra, stages, buffers in [
            ([], 2, 2),
            (["--buffer-scope", "shared"], 2, 1),
            (["--retained-stages", "1"], 3, 3),
            (["--no-reuse"], 4, 4),
            (["--no-reuse", "--buffer-scope", "shared"], 4, 1),
        ]:
            argv = ["budget", "--runs", "4", "--parallel", "2", "--buffer-bytes", "99",
                    "--gwei", "1", *extra]
            with self.subTest(extra=extra), patch.dict(os.environ, self.env), \
                    patch.object(sys, "argv", argv), patch.dict(main.__globals__, rpc=fake_rpc), \
                    contextlib.redirect_stdout(io.StringIO()) as output:
                main()
                for label, stage, packets in [
                    ("Everyday80 local transfer", 221709, 50),
                    ("Standard128 local transfer", 231981, 55),
                    ("Earlier Everyday80 transfer", 261357, 54),
                ]:
                    reserve = stages * stage + buffers * 99 + 4 * (packets * 5000 + 176 + 2 * 8)
                    row = next(s for s in output.getvalue().splitlines() if s.startswith(label))
                    self.assertIn(f"reserve {reserve/1e9:.9f} SOL", row)


class BrowserInputs(Sandbox):
    def test_stale_wasm_is_replaced_before_browser(self):
        script = self.script("check-solana-rows")
        web = self.root / "dreggference/web"
        (web / "public").mkdir(parents=True)
        wasm = web / "public/dreggfi_vault.wasm"
        wasm.write_text("old")
        # Stand in for Cargo's output. Both the dependency check and
        # republication must happen before the row_stage test.
        (web / "source").write_text("current")
        executable(web / "scripts/build-wasm.sh",
                   '#!/bin/sh\nset -eu\ntest "${CARGO_BUILD_JOBS}" = 2\n'
                   'cp source public/dreggfi_vault.wasm\n')
        executable(self.bin / "node", "#!/bin/sh\nexit 0\n")
        executable(self.bin / "python3", "#!/bin/sh\nexit 0\n")
        executable(self.bin / "cargo", '#!/bin/sh\nset -eu\n'
                   'cmp dreggference/web/source dreggference/web/public/dreggfi_vault.wasm\n'
                   'echo "$*" > run.args\n')
        env = dict(self.env, DSIG_SOLANA_SBF_SO="stub")
        subprocess.run([script, "--invoice-paid"], check=True, env=env, timeout=5)
        self.assertEqual(wasm.read_text(), "current")
        self.assertIn("--exact funded_browser_paid_invoice_route", (self.root / "run.args").read_text())
        (self.root / "run.args").unlink()
        executable(web / "scripts/build-wasm.sh", "#!/bin/sh\nexit 23\n")
        result = subprocess.run([script], env=env, timeout=5)
        self.assertEqual(result.returncode, 23)
        self.assertFalse((self.root / "run.args").exists())


class Capacity(Sandbox):
    def test_scratch_lifetime(self):
        script = self.script("whir-capacity.sh")
        (self.root / "dreggference/lean").mkdir(parents=True)
        (self.root / "dreggference/evm").mkdir()
        (self.root / "dreggference/evm/foundry.toml").touch()
        executable(self.bin / "cargo", """#!/bin/bash
set -eu
case "$OUTCOME" in
  fail) exit 23 ;;
  interrupt) kill -TERM "$PPID"; exit 143 ;;
esac
mkdir "${!#}"
touch "${!#}/profiles.txt"
""")
        executable(self.bin / "lake", "#!/bin/sh\nexit 0\n")
        executable(self.bin / "forge", "#!/bin/sh\ntest -s test/Capacity.t.sol\n")
        other = self.root / "whir-capacity.unrelated"
        other.mkdir()
        for outcome, code, keep in [("ok", 0, False), ("fail", 23, False),
                                    ("interrupt", 143, False), ("ok", 0, True)]:
            with self.subTest(outcome=outcome, keep=keep):
                result = subprocess.run([script] + (["--keep-output"] if keep else []),
                                        env=dict(self.env, OUTCOME=outcome), text=True,
                                        capture_output=True, timeout=5)
                self.assertEqual(result.returncode, code, result.stderr)
                folder = Path(result.stdout.strip().removeprefix("Benchmark directory "))
                self.assertEqual(folder.parent, self.root)
                self.assertEqual(folder.exists(), keep)
                self.assertTrue(other.is_dir())

    @unittest.skipUnless(os.getenv("WORKSHOP_TEST_FORGE"), "set WORKSHOP_TEST_FORGE=1 for local solc")
    def test_boolean_and_custom_error_abi(self):
        (self.root / "test").mkdir()
        (self.root / "src").mkdir()
        shutil.copy(SCRIPTS.parent / "dreggference/evm/foundry.toml", self.root)
        source = (SCRIPTS / "whir-capacity.sh").read_text().split("<<'SOL'\n")[1].split("\nSOL\n")[0]
        (self.root / "test/Capacity.t.sol").write_text(source)
        subprocess.run(["forge", "test", "--offline", "-j2", "--match-contract", "RefusalTest"],
                       cwd=self.root, env=dict(os.environ, RAYON_NUM_THREADS="2"),
                       check=True, timeout=30)


class Delivery(Sandbox):
    def setUp(self):
        super().setUp()
        script = SCRIPTS / "check-proof-delivery"
        with patch.object(sys, "argv", [str(script), "--paid", "--bin-dir", str(self.bin)]):
            self.module = runpy.run_path(str(script))
        self.processes = []
        popen = subprocess.Popen

        def spawn(*cmd, **kwargs):
            p = popen(*cmd, **kwargs)
            self.processes.append(p)
            return p

        mock = patch.object(subprocess, "Popen", spawn)
        mock.start()
        self.addCleanup(mock.stop)
        signal_line = self.module["signal_line"]
        short = patch.dict(signal_line.__globals__,
                           signal_line=lambda p, stage, t: signal_line(p, stage, 0.3))
        short.start()
        self.addCleanup(short.stop)

    def test_partial_or_silent_second_replica(self):
        for line in ["", "LISTENING 127.0.0.1:10"]:
            with self.subTest(line=line):
                marker = self.root / "seen"
                marker.unlink(missing_ok=True)
                executable(self.bin / "dragon_dead_drop", f"""#!{sys.executable}
from pathlib import Path
import sys, time
seen = Path({str(marker)!r})
if seen.exists():
    sys.stdout.write({line!r})
    sys.stdout.flush()
else:
    seen.touch()
    print('LISTENING 127.0.0.1:12000', flush=True)
time.sleep(10)
""")
                before = time.monotonic()
                with self.assertRaisesRegex(TimeoutError, "replica startup"):
                    with self.module["replicas"](128):
                        self.fail("unfinished readiness line")
                self.assertLess(time.monotonic() - before, 4)
                self.assertTrue(all(p.returncode is not None for p in self.processes))

    def test_incomplete_sponsor_signal(self):
        executable(self.bin / "examples/proof_bounty", f"""#!{sys.executable}
import time
print('funded', flush=True)
input()
print('award', end='', flush=True)
time.sleep(10)
""")
        with self.assertRaisesRegex(TimeoutError, "sponsor awarded"), contextlib.redirect_stdout(io.StringIO()):
            with self.module["sponsor"](self.root) as advance:
                advance("funded")
        self.assertIsNotNone(self.processes[-1].returncode)

    def test_complete_sponsor_protocol(self):
        executable(self.bin / "examples/proof_bounty", f"""#!{sys.executable}
for stage in ('funded', 'awarded'):
    print(stage, flush=True)
    assert input() == stage
print('final report')
""")
        with contextlib.redirect_stdout(io.StringIO()) as output:
            with self.module["sponsor"](self.root) as advance:
                advance("funded")
        self.assertIn("final report", output.getvalue())


if __name__ == "__main__":
    unittest.main()
