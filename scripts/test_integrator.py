# SPDX-License-Identifier: AGPL-3.0-or-later
"""The Rust test desk consumes both emitted books and separately built Solana programs."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import check
else:
    import check

I = check.I


class GateResults(unittest.TestCase):
    def test_verdict_separates_carried_greens_from_pending_and_fresh_runs(self):
        green = dict(status="green", commit="abc", secs=5, peak=20, line="lane\tcrate")
        why = "skipped in b2, unchanged executable and tracked inputs (last run b1)"
        carried = green | dict(skipped=why)
        gates = {"a": carried, "b": carried | dict(queued={"tree": "new"}), "c": green}
        summary, detail = I.render({"worker": (I.S | dict(gates=gates), {}, 1, 1)})
        self.assertIn("latest decision: 1.", summary)
        self.assertEqual([line.split("\t")[-1] for line in detail.splitlines()], ["decision", why, "queued", "-"])

    def test_journey_needs_the_verifier_as_well_as_the_vault(self):
        sbf = {"SOLANA_SQUARED_SBF_SO": {"status": "green"}, "DSIG_SOLANA_SBF_SO": {"status": "red"}}
        with patch.object(I, "S", {"sbf": sbf}):
            self.assertEqual(I.browser_programs({"filters": "scripts/shell-check.mjs"}), "")
            journey = {"filters": "scripts/demo-journeys.test.mjs"}
            self.assertIn("DSIG_SOLANA_SBF_SO", I.browser_programs(journey))
            sbf["DSIG_SOLANA_SBF_SO"]["status"] = "green"
            self.assertEqual(I.browser_programs(journey), "")

    def test_queued_siblings_keep_the_page_under_construction(self):
        old = {"tree": "first", "own": "shell-first"}
        g = {"id": "shell", "target": "browser", "sha": "second"}
        with tempfile.TemporaryDirectory() as d, patch.object(I, "TREES", Path(d)), \
                patch.object(I, "S", {"gates": {"shell": {"queued": old}}}):
            (Path(d) / "first/browser").mkdir(parents=True)
            self.assertIs(I.queue(g, "second", "batch", 2), old)

    def test_browser_worker_needs_the_package_and_both_launch_modes(self):
        with tempfile.TemporaryDirectory() as d, patch.object(I, "ROOT", Path(d)):
            tools = Path(d) / "tools/browser"
            self.assertIn(str(tools), I.browser_need())
            entry = tools / "node_modules/playwright/index.mjs"
            entry.parent.mkdir(parents=True)
            entry.touch()
            manifest = tools / "node_modules/playwright-core/browsers.json"
            manifest.parent.mkdir()
            manifest.write_text('{"browsers":[{"name":"chromium","revision":"1"},{"name":"chromium-headless-shell","revision":"1"}]}')
            for binary in ("chromium-1/linux/chrome", "chromium_headless_shell-2/linux/headless_shell"):
                p = tools / "browsers" / binary
                p.parent.mkdir(parents=True)
                p.touch(mode=0o755)
            self.assertIn("chromium_headless_shell-1", I.browser_need())
            (tools / "browsers/chromium_headless_shell-2").rename(tools / "browsers/chromium_headless_shell-1")
            self.assertEqual(I.browser_need(), "")

    def test_nested_rust_fixture_is_not_the_outer_test(self):
        rust = "running 1 test\ntest standard128_spend_budget ... ok\n"
        with tempfile.TemporaryDirectory() as d, patch.object(I, "step", return_value=(0, 1, 0, False)):
            root = Path(d)
            log = root / "gate.log"

            def result(target, text):
                g = dict(dir=".", name=target, target=target, args="", env="", commit="a" * 40,
                         filters="scripts/check-build.mjs" if target != "lib" else "another_test")
                if target != "lib":
                    g["cmd"] = "node --test " + g["filters"]
                log.write_text(text)
                return I.run_gate(root, g, [], "1G", 10, log, "tests", 1, tree=root if target == "browser" else None)["status"]

            for target in ("node", "browser"):
                self.assertEqual(result(target, rust + "ℹ pass 1\n"), "green")
                self.assertEqual(result(target, rust + "ℹ pass 0\n"), "no-test-matched")
                self.assertEqual(result(target, rust), "no-test-matched")
            self.assertEqual(result("lib", rust + "ℹ pass 1\n"), "no-test-matched")


class ProgramRelay(unittest.TestCase):
    @staticmethod
    def state(commit):
        return ({"head": "tip", "batches": [{"commit": commit}],
                 "sbf": {v: {"status": "green", "commit": "reused"} for v, *_ in I.SBF_IMAGES}},)

    def test_either_builder_can_be_behind(self):
        # Both fetched the tip. Only one has completed a batch with the new ledger.
        for a, b, expected in [("old", "new", "hbox"), ("new", "old", "forge")]:
            with patch.object(I, "repo_git", return_value="old\n") as git:
                self.assertEqual(I.program_host({"forge": self.state(a), "hbox": self.state(b)}), expected)
                git.assert_called_once_with("merge-base", a, b)

    def test_incomplete_or_failed_set_does_not_replace_a_good_one(self):
        bad = self.state("new")
        bad[0]["sbf"]["SOLANA_SQUARED_SBF_SO"]["status"] = "red"
        self.assertEqual(I.program_host({"hbox": bad, "forge": self.state("old")}), "forge")
        del bad[0]["sbf"]["SOLANA_SQUARED_SBF_SO"]
        self.assertIsNone(I.program_host({"hbox": bad}))

    def test_late_batch_cannot_roll_the_desk_back(self):
        with tempfile.TemporaryDirectory() as d, patch.object(I, "ST", Path(d)), \
                patch.object(I, "repo_git", return_value="old\n"), patch.object(I.subprocess, "run") as send:
            with patch.object(I, "PROGRAM_SOURCE", ("hbox", "new")):
                I.programs()
            self.assertEqual(send.call_count, 2)
            send.reset_mock()
            with patch.object(I, "PROGRAM_SOURCE", ("dregg-forge", "old")):
                I.programs()
            send.assert_not_called()
            self.assertEqual((Path(d) / "sbf-commit").read_text(), "new")


class TestInputs(unittest.TestCase):
    def test_desk_uses_batch_cargo_and_the_workspace_test_profile(self):
        with tempfile.TemporaryDirectory() as d, patch.object(check, "W", Path(d)), \
                patch.object(check, "POOL", None), patch.object(check, "REPO", ""), \
                patch.object(I, "git", return_value='channel = "1.99.1"'):
            for name in ("repo.git", ".cargo", "bin"):
                (Path(d) / name).mkdir()
            check.setup()
            self.assertIn(f"/{I.UNITING}/bin/cargo", (Path(d) / "bin/cargo").read_text())
            config = (Path(d) / ".cargo/config.toml").read_text()
            self.assertIn("/1.99.1-x86_64-unknown-linux-gnu/bin/rustc", config)
            self.assertIn('feature-unification = "workspace"', config)
            self.assertNotIn("[profile.test", config)

    def test_book_refresh_and_vault_replacement_each_change_the_key(self):
        with tempfile.TemporaryDirectory() as d, patch.object(check, "BASE", Path(d)), patch.object(check, "GENS", Path(d)):
            so = Path(d) / "sbf/current/solana_squared_sbf.so"
            so.parent.mkdir(parents=True)
            so.write_bytes(b"old")
            (Path(d) / "rust-1-samecommit.json").touch()
            old = check.test_inputs()
            self.assertEqual(check.test_inputs(), old)
            (Path(d) / "rust-2-samecommit.json").touch()
            new = check.test_inputs()
            self.assertNotEqual(old, new)
            # The relay preserves timestamps, and two images may have the same length.
            nxt = so.with_suffix(".new")
            nxt.write_bytes(b"new")
            os.utime(nxt, ns=(so.stat().st_atime_ns, so.stat().st_mtime_ns))
            nxt.replace(so)
            self.assertNotEqual(check.test_inputs(), new)


if __name__ == "__main__":
    unittest.main()
