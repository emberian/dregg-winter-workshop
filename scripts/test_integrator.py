# SPDX-License-Identifier: AGPL-3.0-or-later
"""The Rust test desk consumes both emitted books and separately built Solana programs."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

if __package__:
    from . import check
else:
    import check

I = check.I


class Registries(unittest.TestCase):
    def setUp(self):
        # A landing runs with a private candidate index. The temporary
        # repository, including the simulated host, must use its own.
        env = patch.dict(os.environ)
        env.start()
        self.addCleanup(env.stop)
        for name in ("GIT_INDEX_FILE", "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR",
                     "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            os.environ.pop(name, None)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()

    def commit(self, *files):
        def git(*args):
            subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@localhost",
                            "-c", "commit.gpgSign=false", *args], cwd=self.root, check=True)
        git("init", "-q")
        git("add", "scripts", *files)
        git("commit", "-qm", "fixture")
        git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_batch_and_mirror_include_fragments_and_in_flight_rows(self):
        gates, jobs = self.scripts / "gates.d", self.scripts / "artifacts.d"
        gates.mkdir()
        jobs.mkdir()
        for label, g, j in (("old", self.scripts / "integrator-gates.tsv", self.scripts / "artifacts.tsv"),
                            ("z", gates / "z.tsv", jobs / "z.tsv"), ("a", gates / "a.tsv", jobs / "a.tsv")):
            g.write_text(f"{label}\tcrate\tlib\t-\tfilter\tlight\t-\t-\n"
                         f"#cannot-run\t{label}\tcrate\tlib\tfilter\treason\n")
            j.write_text(f"x/{label}\tcmd\t.\tmake\t-\tout/{label}\t1\t-\n")
        self.commit()
        order = ["a", "z", "old"]
        rows = I.gate_rows(self.root, asked=False)
        self.assertEqual([g["lane"] for g in rows], order)
        self.assertEqual([g["id"] for g in rows], [I.sha(g["line"]) for g in rows])
        self.assertEqual([j["name"] for j in I.art_jobs(self.root)], ["x/" + n for n in order])
        self.assertTrue(I.needs_emission(["scripts/artifacts.d/z.tsv"]))
        self.assertFalse(I.needs_emission(["scripts/gates.d/z.tsv"]))
        (jobs / "a.tsv").unlink()
        (gates / "z.tsv").unlink()
        (self.root / "out").mkdir()
        (self.root / "out/z").touch()
        with patch.multiple(I, GIT=self.root / ".git", ARTS=self.root, COVER={},
                            S={"emitted": {"job_count": 100}}):
            self.assertEqual(I.lacks("HEAD"), ["out/a", "out/old"])
            self.assertEqual([r[0] for r in I.cannot_run("HEAD")], order)
            self.assertEqual(I.cannot_run("not-fetched"), [])

    def test_census_archive_keeps_the_revision_toolchain_and_gate_rows(self):
        import gate_census
        pin = self.root / "rust-toolchain.toml"
        pin.write_text('[toolchain]\nchannel = "1.99.1"\n')
        (self.root / "Cargo.toml").touch()
        (self.root / "Cargo.lock").touch()
        (self.root / "example.rs").touch()
        (self.scripts / "gates.d").mkdir()
        row = "test\tcrate\tlib\t-\tfilter\tlight\t-\t-\n"
        (self.scripts / "gates.d/test.tsv").write_text(row)
        self.commit("Cargo.toml", "example.rs")
        self.commit(pin.name, "Cargo.lock")
        pin.write_text("newer")
        with patch.object(gate_census, "__file__", str(self.scripts / "gate_census.py")):
            with gate_census.tree_of("HEAD") as tree:
                self.assertIn("1.99.1", (tree / pin.name).read_text())
                self.assertTrue((tree / "Cargo.lock").is_file())
                with patch.object(gate_census.subprocess, "run") as cargo:
                    cargo.return_value.stdout = '{"packages": []}'
                    gate_census.packages(tree)
                    self.assertEqual(cargo.call_args.kwargs["cwd"], tree)
                self.assertEqual([line for line, _ in gate_census.rows(tree)], [row.rstrip()])
            with gate_census.tree_of("HEAD^") as tree:
                self.assertFalse((tree / pin.name).exists())
                self.assertFalse((tree / "Cargo.lock").exists())
                self.assertEqual([line for line, _ in gate_census.rows(tree)], [row.rstrip()])

    def test_empty_or_truncated_tables_do_not_lose_history(self):
        gate = self.scripts / "integrator-gates.tsv"
        job = self.scripts / "artifacts.tsv"
        for new, old in ((0, 0), (1, 3), (2, 4)):
            gate.write_text("lane\tcrate\tlib\t-\tfilter\tlight\t-\t-\n" * new)
            job.write_text("job\tcmd\t.\tmake\t-\tgenerated\t1\t-\n" * new)
            with patch.object(I, "S", {"rows": old, "emitted": {"job_count": old}}):
                if new == 2:
                    self.assertEqual(len(I.gate_rows(self.root, asked=False)), 2)
                    self.assertEqual(len(I.art_jobs(self.root)), 2)
                else:
                    with self.assertRaisesRegex(RuntimeError, "gate registry"):
                        I.gate_rows(self.root, asked=False)
                    with self.assertRaisesRegex(RuntimeError, "artifact registry"):
                        I.art_jobs(self.root)

    def test_mirror_clean_keeps_only_declared_outputs(self):
        jobs = self.scripts / "artifacts.d"
        jobs.mkdir()
        (jobs / "one.tsv").write_text("x/one\tcmd\t.\tmake\t-\tout/value out/site/\t1\t-\n")
        self.commit()
        src = self.root / "snapshot"
        (src / "out/site").mkdir(parents=True)
        (src / "out/site/index").touch()
        (src / "out/value").touch()
        (src / "out/other").touch()
        with patch.object(I, "GIT", self.root / ".git"):
            I.checkout(src, "HEAD")
        self.assertTrue((src / "out/site/index").exists())
        self.assertTrue((src / "out/value").exists())
        self.assertFalse((src / "out/other").exists())

    def test_isolated_handover_checks_the_pinned_reader(self):
        for name in ("registries.py", "integrator.py"):
            (self.scripts / name).write_bytes((I.HERE / name).read_bytes())
        self.commit()
        (self.scripts / "registries.py").write_text("uncommitted\n")
        loop = self.root / "host/loop"
        nxt = loop / "next.py"

        def local(host, cmd, inp=None):
            self.assertEqual(host, "fixture")
            if cmd.startswith("p=$(cat "):  # simulate an old loop ready to queue a successor
                return subprocess.CompletedProcess(cmd, 0)
            self.assertTrue(cmd.startswith(("mkdir -p ", "cd ", "mv ")))
            return subprocess.run(["bash", "-c", cmd], input=inp, text=True, capture_output=True)

        with patch.multiple(I, HERE=self.scripts, ROOTS={"fixture": loop.parent}, LOOP=loop, NEXT=nxt, ssh=local):
            I.deploy("fixture")
            self.assertTrue(I.ready_to_take_over())
            for broken in (None, "raise ImportError('broken reader')\n"):
                reader = loop / "registries.py"
                if broken is None:
                    reader.unlink()
                else:
                    reader.write_text(broken)
                self.assertFalse(I.ready_to_take_over())
                self.assertFalse(nxt.exists())  # the running loop can resume
                self.assertIn("refusing handover", (loop / "runner.log").read_text())
                (loop / "rejected.py").replace(nxt)


class SharedRust(unittest.TestCase):
    def test_metadata_uses_the_host_tree(self):
        tree = Path("/srv/batch/src")
        for suffix in ("#root@1", "/member#member@1"):
            self.assertEqual(I.host_package_id("path+file:///w/dww" + suffix, tree), f"path+{tree.as_uri()}{suffix}")
        for pid in ("path+file:///w/dwwn/crate#x", "registry+https://example.org#x"):
            self.assertEqual(I.host_package_id(pid, tree), pid)

    def test_gate_paths_follow_the_snapshot(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d) / "snapshot"
            cmd = I.enter(tree, "true", Path(d))
            self.assertNotIn("/w/dww", cmd)
            self.assertIn(f"mount --bind {tree}/src /w/dww", I.enter(tree, "true", Path(d), True))

    def test_checks_and_joined_tests_keep_their_arguments(self):
        for argv in (["cargo", "check", "--locked", "--lib"],
                     ["cargo", "test", "--locked", "--no-fail-fast", "--", "filter with spaces", "--exact"]):
            self.assertEqual(check.cargo_args(False, argv), argv)
            call = check.cargo_args(True, argv)
            self.assertTrue(call[4].endswith(f"/{I.UNITING}/bin/cargo"))
            self.assertEqual(call[5:6] + call[8:], argv[1:])
            self.assertEqual(call[6:8], ["--config", str(check.W / ".cargo/config.toml")])
        script = ["bash", "-c", "cargo +other check"]
        self.assertEqual(check.cargo_args(True, script), script)
        self.assertEqual(check.cargo_args(True, ["cargo", "+other", "test"]), ["cargo", "+other", "test"])

    def test_guard_sees_original_cargo_before_cached_execution(self):
        argv = ["cargo", "test", "--locked", "-p", "dregg-tab", "--", "literal filter"]
        with tempfile.TemporaryDirectory() as d, patch.object(check, "REPO", ""), patch.object(check, "BASE", Path(d)):
            src = Path(d)
            marker = src / "reason"
            self.assertEqual(check.guard_cargo(src, argv, marker, 60, True), ["false"])
            self.assertTrue(marker.exists())
            wrapper = src / "scripts/emit-bin/cargo"
            wrapper.parent.mkdir(parents=True)
            wrapper.touch(mode=0o755)
            for name in ("emit-all", "emit_cache.py", "check-artifacts", "registries.py"):
                (src / "scripts" / name).touch()
            call = check.guard_cargo(src, argv, marker, 60, True)
            self.assertEqual(marker.read_text(), "generation guard did not start")
            i = call.index("--guard-cargo")
            self.assertEqual(json.loads(call[i + 1]), argv)
            self.assertEqual(call[i + 2:], ["--", *check.cargo_args(True, argv)])

    def test_profile_only_keeps_quick_edits_incremental(self):
        args = I.UNIFIED_PROFILE
        self.assertEqual(args[::2], ["--config"] * (len(args) // 2))
        expected = {f"profile.{p}.incremental=false" for p in ("dev", "test")}
        expected |= {f"profile.{p}.package.{c}.incremental=true" for c in I.QUICK for p in ("dev", "test")}
        self.assertEqual(set(args[1::2]), expected)
        self.assertEqual(len(args), len(expected) * 2)

    def test_broken_harness_cannot_reuse_an_older_executable(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            rustc, exe = root / "rustc", root / "probe-abc"
            error = '{"level":"error","message":"failure","rendered":"error: planted failure"}'
            rustc.write_text(f"#!/bin/bash\necho '{error}' >&2\nexit 1\n")
            rustc.chmod(0o755)
            exe.write_text("old")
            kept = root / "kept"
            os.link(exe, kept)
            env = dict(os.environ, DWW_SCCACHE="/bin/true", TMPDIR=d)
            p = subprocess.run(["bash", "-c", I.LEAF_RUSTC, "_", rustc, "--crate-name", "probe", "--test",
                                "--out-dir", root, "-C", "extra-filename=-abc"], env=env, capture_output=True)
            self.assertEqual(p.returncode, 0)
            self.assertIn("planted failure", I.not_compiled(exe))
            self.assertFalse(exe.exists())
            self.assertEqual(kept.read_text(), "old")


class GateResults(unittest.TestCase):
    def test_worker_panics_are_not_failed_tests(self):
        log = """==== runtime
running 2 tests
thread 'panics' (11) panicked at /src/net.rs:35:9:
a proof that cannot be made
test net::shutdown ... ok
thread 'deploy::missing' (12) panicked at /src/deploy.rs:97:5:
assertion failed
  left: 2
 right: 1
test deploy::missing ... FAILED

failures:

failures:
    deploy::missing

test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out
"""
        self.assertEqual(I.whys(log, "/src"), [["deploy::missing", "deploy.rs:97:5", "assertion failed (2 / 1)"]])
        # A later executable may abort before it can print any summary.
        interrupted = "==== later\nrunning 1 test\nthread 'worker' panicked at /src/later.rs:5:1:\ncrash\n"
        self.assertEqual([w[0] for w in I.whys(log + interrupted, "/src")], ["deploy::missing", "worker"])
        green = "==== earlier\nrunning 1 test\nthread 'caught' panicked at /src/a.rs:1:1:\nexpected\n" \
                "test first ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored\n"
        self.assertEqual(I.whys(green + log, "/src"), I.whys(log, "/src"))

    def test_failed_test_without_its_own_panic_keeps_its_name(self):
        report = "running 1 test\ntest missing - should panic ... FAILED\n\nfailures:\n    missing\n\n" \
                 "test result: FAILED. 0 passed; 1 failed; 0 ignored\n"
        self.assertEqual(I.whys(report, "/src"), [["missing", "", "no panic message"]])
        # A truncated or unrecognised failure list cannot rule out a crash.
        panic = "thread 'worker' panicked at /src/f.rs:7:2:\nboom\n"
        self.assertEqual(I.whys(panic + report.replace("    missing", ""), "/src"),
                         [["worker", "f.rs:7:2", "boom"]])

    def test_crashes_after_a_summary_or_in_another_binary_survive(self):
        ok = "running 1 test\ntest caught ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored\n"
        tail = "thread 'main' panicked at /src/foo.rs:37:1:\nafter the tests\n"
        overflow = ("==== runtime\nrunning 2 tests\ntest a ... ok\n"
                    "thread 'book::nested' (74433) has overflowed its stack\n"
                    "fatal runtime error: stack overflow, aborting\n")
        self.assertEqual(I.whys(ok + tail + overflow, "/src"),
                         [["main", "foo.rs:37:1", "after the tests"],
                          ["book::nested", "", "stack overflow, aborting"]])
        # A captured per-test log from run_merged has no harness summary.
        fragment = "thread 'actual' panicked at /src/bar.rs:7:11:\nassert failed\n"
        self.assertEqual(I.whys(fragment, "/src"), [["actual", "bar.rs:7:11", "assert failed"]])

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
            self.assertIn("DSIG_SOLANA_SBF_SO", I.browser_programs({"filters": "scripts/frozen-escape-journey.mjs"}))
            sbf["DSIG_SOLANA_SBF_SO"]["status"] = "green"
            self.assertEqual(I.browser_programs(journey), "")
            frozen = {"filters": "scripts/frozen-network.mjs"}
            self.assertEqual(I.browser_programs(frozen), "")
            sbf["SOLANA_SQUARED_SBF_SO"]["status"] = "red"
            self.assertIn("SOLANA_SQUARED_SBF_SO", I.browser_programs(frozen))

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



class Settlement(unittest.TestCase):
    def gate(self, lane, target="lib", kind="heavy"):
        g = I.row(f"{lane}\tc\t{target}\t-\texample\t{kind}\t-\t--exact", lane)
        return g | dict(exes=["exe"], sha="same", dir=".", name="c")

    def test_a_green_network_runs_first_even_after_a_long_run(self):
        smoke = self.gate("directory-settlement", "test:multi_node_e2e", "light")
        control = self.gate("credential-door", kind="light")
        old = {"status": "green", "slow": True, "ranat": time.time()}
        other = self.gate("ordinary", kind="light")
        with patch.object(I, "LIGHT_PART", True), patch.dict(I.S, gates={g["id"]: old for g in [smoke, control]}):
            order = sorted([[other], [control], [smoke]], key=I.light_order)
            self.assertEqual(order, [[smoke], [control], [other]])
            self.assertFalse(I.goes_slow(smoke))
            self.assertFalse(I.goes_slow(control))
            self.assertFalse(I.mergeable(smoke | {"args": ""}))
            self.assertFalse(I.every_batch(other))
            self.assertFalse(I.every_batch(smoke | {"request": "once"}))

    def test_names_network_refuses_an_old_vault_even_if_the_file_survived(self):
        var = "SOLANA_SQUARED_SBF_SO"
        g = self.gate("directory-settlement")
        with tempfile.TemporaryDirectory() as d, patch.object(I, "SBF", Path(d)), patch.dict(I.S, sbf={}):
            path = Path(I.sbf_env(Path(d) / "current")[var])
            path.parent.mkdir()
            I.S["sbf"][var] = dict(status="green")
            self.assertEqual(I.network_build_error(g)["status"], "build-red")
            path.touch()
            self.assertIsNone(I.network_build_error(g))  # no note verifier needed
            I.S["sbf"][var] = dict(status="red", log="failure")
            self.assertEqual(I.network_build_error(g)["log"], "failure")
            self.assertIsNone(I.network_build_error(self.gate("ordinary")))

    def test_failed_vault_is_retried_and_an_exception_cannot_reuse_green(self):
        var = "SOLANA_SQUARED_SBF_SO"
        with tempfile.TemporaryDirectory() as d, patch.multiple(I, SBF=Path(d), SBF_IMAGES=[(var, ".", "vault.so", "", "")]), \
                patch.dict(I.S, sbf={var: dict(status="green")}), patch.object(I, "log"), patch.object(I, "doing"), \
                patch.object(I.Workspace, "of", side_effect=RuntimeError), patch.object(I, "oid", return_value="same"), \
                patch.object(I, "step", side_effect=[OSError("fixture"), (1, 1, 0, False), (1, 1, 0, False)]) as step:
            (Path(d) / "Cargo.toml").touch()
            (Path(d) / "current").mkdir()
            (Path(d) / "current/vault.so").touch()
            for commit in ["a", "b", "c"]:
                I.sbf_build(Path(d), commit, Path(d))
                self.assertEqual(I.S["sbf"][var]["status"], "red")
            self.assertEqual(step.call_count, 3)

    def test_small_jobs_cannot_keep_a_network_out_of_the_memory_queue(self):
        big, small = (False, 1, "big"), (True, 0, "small")
        size = {"big": 80, "small": 4}.__getitem__
        self.assertEqual(I.slow_fits([small, big], size, 82 - 12, 2), [small])
        self.assertEqual(I.slow_fits([small, big], size, 82 - 12, 301), [])
        self.assertEqual(I.slow_fits([small, big], size, 94 - 12, 302), [big])
        self.assertEqual(I.slow_fits([small, big], size, 82 - 12, 901), [small])

    def test_settlement_features_follow_their_batch_once_and_survive_restart(self):
        gpu = self.gate("custody", "test:custody_live_batch") | dict(features="vulkan")
        loader = self.gate("deployed-programs", kind="light") | dict(features="sbpf-loader")
        other = self.gate("ordinary") | dict(features="extra")
        with patch.object(I, "LIGHT_PART", False):
            todo = I.followups([gpu, gpu, other, loader | dict(request="once")], "old")
            self.assertEqual(json.loads(json.dumps(todo)), [["settlement", "old", "c vulkan"]])
        with patch.object(I, "LIGHT_PART", True):
            self.assertEqual(I.followups([loader, other], "batch"),
                             ["checks", ["settlement", "batch", "c sbpf-loader"], "alone", "features"])

    def test_settlement_cannot_be_left_as_a_straggler(self):
        class Thread:
            left, required = [1], {"settlement"}
            def is_alive(self):
                return True
        with patch.object(I, "TESTS", [Thread()]):
            self.assertTrue(I.testing())
            I.TESTS[0].required.clear()
            self.assertFalse(I.testing())

    def test_heavy_settlement_precedes_age_and_manual_priority(self):
        def rank(g, at):
            return I.slow_order(dict(line=g["line"], status="green", queued=g | dict(queued_at=at)), ["other"])
        for g in (self.gate("last-proof", "test:custody_live_batch"), self.gate("directory-l1-proof"),
                  self.gate("credential-door"), self.gate("deployed-programs")):
            self.assertTrue(I.goes_slow(g))
            self.assertLess(rank(g, 1), rank(g, 2))
            self.assertLess(rank(g, 2), rank(self.gate("other"), 0))
        self.assertFalse(I.every_batch(self.gate("deployed-programs-page")))

    def test_a_new_build_error_survives_the_previous_network_finishing(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(I, "save"), patch.object(I, "RUNNING", set()), \
                patch.object(I, "HEAVY_BINS", Path(tmp)), patch.dict(I.S, gates={}, runs={}):
            g = self.gate("directory-l1-proof")
            gid = g["id"]
            # An existing queue at rollout has no queued_at field.
            j = g | dict(own="old", commit="old", batch="1", seq=0)
            I.S["gates"][gid] = I.never(g, "old", "1") | dict(queued=j)
            I.record(g, dict(status="build-red", secs=0, peak=0), "new", "2", None, 0)
            self.assertEqual(I.pending(I.S["gates"][gid]), [j])
            I.settled(gid, j, dict(status="green", secs=1, peak=10, log="ok"))
            self.assertEqual(I.S["gates"][gid]["status"], "build-red")
            self.assertFalse(I.S["gates"][gid]["queued"])

    def test_slow_worker_exception_releases_only_its_own_job_for_retry(self):
        g = self.gate("credential-door")
        gid = g["id"]
        j = g | dict(own=gid + "-one", commit="a", batch="1", seq=0, tree="a", cmd="fixture")
        x = I.never(g, "a", "1") | dict(queued=j)
        with tempfile.TemporaryDirectory() as d, patch.dict(I.S, gates={gid: x}, runs={}, need={}), \
                patch.multiple(I, LOOP=Path(d), NEXT=Path(d) / "next", RUNNING={"another"}, BEGUN=[],
                               BUSY=set(), FORGE=True, BOX=False, LIGHT_BOX=False, WANT={"until": 0, "gid": ""}), \
                patch.object(I, "crowded", return_value=False), patch.object(I, "only_away", return_value=False), patch.object(I, "save"), patch.object(I, "log"), \
                patch.object(I, "doing"), patch.object(I, "run_gate", side_effect=OSError("fixture")) as run, \
                patch.object(I.time, "sleep", side_effect=StopIteration):
            for tries in (1, 2):
                with self.assertRaises(StopIteration):
                    I.slow_loop("worker", True)
                self.assertEqual(run.call_count, tries)
                self.assertEqual(I.RUNNING, {"another"})
                self.assertNotIn("now", I.S["runs"][gid])
                self.assertIs(x["queued"], j)

    def test_three_batches_keep_their_programs_even_with_the_same_test_binary(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(I, "save"), patch.object(I, "RUNNING", set()), \
                patch.object(I, "SBF", Path(tmp)), patch.object(I, "HEAVY_BINS", Path(tmp) / "bins"), \
                patch.dict(I.S, gates={}, runs={}):
            binary = Path(tmp) / "test"
            binary.touch()
            program = Path(tmp) / "current/node.so"
            program.parent.mkdir()
            g = self.gate("last-proof", "test:custody_live_batch") | {"exes": [str(binary)]}
            gid = g["id"]
            x = I.S["gates"][gid] = I.never(g, "a", "1")
            for i, c in enumerate("abc"):
                program.unlink(missing_ok=True)
                program.write_text(c)
                x["queued"] = I.queue(g, c, str(i), i)
                if i == 0:
                    I.RUNNING.add(x["queued"]["own"])
            # The pending entries survive writing and reloading the state.
            I.S["gates"][gid] = json.loads(json.dumps(x))
            for i, c in enumerate("abc"):
                x = I.S["gates"][gid]
                self.assertEqual(len(I.pending(x)), 3 - i)
                j = x["queued"]
                self.assertEqual(j["commit"], c)
                here = I.HEAVY_BINS / j["own"]
                self.assertEqual((here / "sbf/node.so").read_text(), c)
                self.assertEqual((here / "tree").read_text(), f"{i}-{c}")
                I.settled(gid, j, dict(status="green", secs=1, peak=10, log="ok"))
                self.assertFalse(here.exists())
            self.assertEqual(I.S["gates"][gid]["commit"], "c")
            self.assertFalse(I.S["gates"][gid]["queued"])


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



class TestMutantsVerdict(unittest.TestCase):
    def _minimal_state(self, head="abcdef123456"):
        return ({
            "head": head, "gates": {}, "lean": {}, "emit": {}, "sbf": {},
            "locks": {}, "batches": [], "runs": {},
        }, {}, 0.0, 100)

    def test_missing_corrupt_and_permission_error_cost_one_line(self):
        with tempfile.TemporaryDirectory() as d:
            missing = Path(d) / "mutants.json"
            lines = I.mutants_lines(I.read_mutants(missing), tip="abcdef123456")
            self.assertEqual(len(lines), 1)
            self.assertIn("no run yet", lines[0])
            missing.write_text("{not json")
            bad = I.mutants_lines(I.read_mutants(missing), tip="abcdef123456")
            self.assertEqual(len(bad), 1)
            self.assertIn("could not read", bad[0])
            # Unreadable / PermissionError (simulated via read_text raising PermissionError)
            with patch.object(Path, "read_text", side_effect=PermissionError("denied")):
                perm = I.mutants_lines(I.read_mutants(missing), tip="abcdef123456")
            self.assertEqual(len(perm), 1)
            self.assertIn("could not read", perm[0])

    def test_malformed_inner_fields_never_raise(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "mutants.json"
            p.write_text(json.dumps([
                {
                    "area": "wire", "commit": "111111111222", "at": True,
                    "total_mutants": "3", "killed": None, "timeouts": "bad",
                    "results": None,
                },
                {
                    "area": "sbf", "commit": "222222222333", "at": 10_000,
                    "total_mutants": 2, "killed": 0,
                    "results": [
                        "not-a-dict",
                        {"id": 7, "sev": ["S0"], "status": "ALIVE", "path": "a\nb.rs", "line": 10, "fn": "f", "impact": "bad\nline"},
                        {"id": "M2", "sev": ["S0"], "status": "ALIVE", "path": "c.rs", "line": 20, "fn": "g", "impact": "ok"},
                    ],
                },
            ]))
            lines = I.mutants_lines(I.read_mutants(p), tip="222222222333", now=10_600)
            self.assertGreaterEqual(len(lines), 1)
            for ln in lines:
                self.assertNotIn("\n", ln)
            # Even raw unnormalized malformed dict passed directly to mutants_lines cannot raise
            direct = I.mutants_lines({
                "summaries": [{"area": "x", "total_mutants": "bad", "results": [{"id": 1, "sev": ["S0"], "status": "ALIVE"}, {"id": "2", "sev": ["S0"], "status": "ALIVE"}]}],
                "at": 10_000, "commit": "abc", "label": "x",
            }, now=10_100)
            self.assertGreaterEqual(len(direct), 1)

    def test_infinity_count_and_huge_timestamp_never_raise(self):
        with tempfile.TemporaryDirectory() as d:
            p_inf = Path(d) / "inf.json"
            p_inf.write_text('[{"area": "wire", "commit": "111111111", "at": 10000, "total_mutants": Infinity, "killed": Infinity, "results": []}]')
            lines_inf = I.mutants_lines(I.read_mutants(p_inf), tip="111111111", now=10_100)
            self.assertEqual(len(lines_inf), 1)
            self.assertIn("0 of 0 killed", lines_inf[0])

            p_huge = Path(d) / "huge.json"
            p_huge.write_text('[{"area": "wire", "commit": "111111111", "at": ' + ("9" * 400) + ', "total_mutants": 1, "killed": 1, "results": []}]')
            lines_huge = I.mutants_lines(I.read_mutants(p_huge), tip="111111111")
            self.assertEqual(len(lines_huge), 1)
            self.assertIn("1 of 1 killed", lines_huge[0])

            p_fut = Path(d) / "future.json"
            p_fut.write_text(json.dumps([{"area": "wire", "commit": "111111111", "at": 20_000, "total_mutants": 1, "killed": 1, "results": []}]))
            lines_fut = I.mutants_lines(I.read_mutants(p_fut), tip="111111111", now=10_000)
            self.assertEqual(len(lines_fut), 1)
            self.assertIn("clock ahead", lines_fut[0])

    def test_older_and_ms_timestamp_and_commit_from_newest_area(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "mutants.json"
            # Milliseconds timestamp (> 1e11) from 72h ago must be treated as old, not "0m ago"
            ms_ts = 1_700_000_000_000
            p.write_text(json.dumps([
                {"area": "newest", "commit": "aaaaaaaaa111", "at": ms_ts, "total_mutants": 2, "killed": 1, "results": [
                    {"id": "M99", "sev": "S0", "status": "ALIVE", "path": "a.rs", "line": 10, "fn": "f", "impact": "bad"},
                ]},
                {"area": "older_listed_last", "commit": "bbbbbbbbb222", "at": ms_ts - 3_600_000, "total_mutants": 1, "killed": 1, "results": []},
            ]))
            info = I.read_mutants(p)
            self.assertEqual(info["commit"], "aaaaaaaaa111")
            lines = I.mutants_lines(info, tip="999999999000", now=1_700_000_000 + 72 * 3600)
            self.assertEqual(len(lines), 1)
            self.assertIn("72h old", lines[0])
            self.assertIn("aaaaaaaaa", lines[0])

    def test_fresh_file_caps_living_list_and_render_default_omits_mutants(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "mutants.json"
            results = [
                {"id": f"M{i:02d}", "sev": "S2" if i < 12 else "S0", "status": "ALIVE", "path": "b.rs", "line": i, "fn": "g", "impact": f"imp {i}"}
                for i in range(13)
            ]
            p.write_text(json.dumps([{
                "area": "sbf", "commit": "123456789abc", "at": int(I.time.time()) - 600,
                "total_mutants": 14, "killed": 1, "results": results,
            }]))
            info = I.read_mutants(p)
            lines = I.mutants_lines(info, tip="abcdef123456", now=info["at"] + 600)
            self.assertEqual(len(lines), 1 + I.MUTANTS_MAX_LINES + 1)
            self.assertIn("(not main's tip)", lines[0])
            self.assertIn("ALIVE [S0] M12", lines[1])
            self.assertIn("and 3 more living mutants", lines[-1])
            # Verify render(states) omits mutants by default (build boxes), while render(states, mutants=info) includes them (Mac)
            states = {"hbox": self._minimal_state("abcdef123456")}
            with patch.object(I, "cannot_run", return_value=[]):
                v_box, _ = I.render(states)
                v_mac, _ = I.render(states, mutants=info)
            self.assertNotIn("Mutants (", v_box)
            self.assertIn("Mutants (123456789", v_mac)

class Crowded(unittest.TestCase):
    """A shared server takes nothing new over 0.85 of its threads, and always runs one thing."""
    def test_gates(self):
        now = time.time()
        with patch.object(I, "BOX", True):
            self.assertTrue(I.crowded(1, True, load=42, cpus=48, begun=[]))
            self.assertFalse(I.crowded(1, True, load=40, cpus=48, begun=[(now - 30, 1, "")]))
            self.assertTrue(I.crowded(1, True, load=10, cpus=48, begun=[(now - 5, 1, "")]))
            self.assertFalse(I.crowded(1, False, load=10, cpus=48, begun=[(now - 5, 1, "")]))
            self.assertFalse(I.crowded(0, True, load=200, cpus=48, begun=[]))
        with patch.object(I, "BOX", False), patch.object(I, "LIGHT_BOX", False):
            self.assertFalse(I.crowded(3, True, load=200, cpus=48, begun=[]))

    def test_desk(self):
        with patch.dict(check.HERE, {"cpus": 16}):
            self.assertTrue(check.crowded(4, load=42, cpus=48))
            self.assertFalse(check.crowded(4, load=40, cpus=48))
            self.assertFalse(check.crowded(3, load=200, cpus=48))
        with patch.dict(check.HERE, clear=True):
            self.assertFalse(check.crowded(5, load=200, cpus=48))


class SparePool(unittest.TestCase):
    def make(self, key, kind="heavy", age=None, crate="c", feature="-", env="-", target="lib"):
        j = I.row(f"{key}\t{crate}\t{target}\t{feature}\texample\t{kind}\t{env}\t--exact", key)
        j.update(exes=["exe"], sha="sha", dir=".", name=crate, own=key + "-one", tree="tree", commit="c", batch="b")
        x = I.never(j, "c", "1") | dict(queued=j)
        if age is not None:
            x.update(ranat=age, status="green")
        return x

    def test_first_never_run_then_oldest_not_already_taken(self):
        gates = dict(new=self.make("new", age=20), old=self.make("old", "light", 10), first=self.make("first"))
        with patch.dict(I.S, gates=gates, need={}), patch.object(I, "RUNNING", set()):
            self.assertEqual(I.spare_pick({}, 100)["id"], "first")
            I.RUNNING.add("first-other")
            self.assertEqual(I.spare_pick({}, 100)["id"], "old")
            self.assertEqual(I.spare_pick({"old": 101}, 100)["id"], "new")
            self.assertEqual(I.spare_pick({"old": 99}, 100)["id"], "old")

    def test_stale_red_first_in_each_queue_and_no_pointless_repeat(self):
        fail = self.make("fail", age=50) | dict(status="red", commit="previous", exe="sha")
        new = self.make("new")
        old = self.make("old", age=2)
        jobs = [old, new, fail]
        gates = {x["queued"]["id"]: x for x in jobs}
        with patch.dict(I.S, gates=gates, need={}), patch.object(I, "RUNNING", set()):
            self.assertEqual(I.spare_pick({}, 100)["id"], "fail")
            self.assertEqual(sorted(jobs, key=I.slow_order), [fail, new, old])
            self.assertEqual(sorted(jobs, key=lambda x: I.light_order([x["queued"]], "c")), [fail, new, old])
            self.assertTrue(I.needs_run(fail["queued"], fail, "c"))
            fail["commit"] = "c"
            self.assertFalse(I.needs_run(fail["queued"], fail, "c"))
            self.assertTrue(I.needs_run(fail["queued"] | dict(sha="changed"), fail, "c"))
            self.assertEqual(I.spare_pick({}, 100)["id"], "new")
            self.assertEqual(sorted(jobs, key=I.slow_order), [new, old, fail])

    def test_large_lease_only_for_portable_gates_within_budget(self):
        for gb in (48, 60, 100, 160):
            gate = self.make("large", env=f"GATE_GB={gb}")
            self.assertFalse(I.spare_candidate(gate, 0))
            self.assertTrue(I.spare_candidate(gate, 0, 160))
            self.assertFalse(I.spare_candidate(gate, 160 * 1024 + 1, 160))
        gate = self.make("image", env="X=/home/hbox/lanes/dww-integ/sbf/current/test.so GATE_GB=48")
        self.assertTrue(I.spare_candidate(gate, 0, 160))
        for path in ("/tank/tool", "/home/hbox/lanes/dww-integ/sbf/current/../test.so"):
            self.assertFalse(I.spare_candidate(self.make("external", env=f"X={path}"), 0, 160))

    def test_large_worker_has_one_writer_and_prefers_the_heavy_queue(self):
        import integrator_spare as W
        import io
        import sys
        for root in W.ROOTS.values():
            self.assertTrue(W.accepts("dregg-burst-7", root))
        self.assertFalse(W.accepts("dregg-burst-7", "/other"))
        self.assertFalse(W.accepts("dregg-burst-3", W.ROOTS["dregg-burst-1"]))
        with tempfile.TemporaryDirectory() as d, patch.object(W, "BASE", Path(d)), \
                patch.object(sys, "stdin"), patch.object(sys, "stdout", new_callable=io.StringIO) as out:
            with (Path(d) / "writer").open("a") as lock:
                W.fcntl.flock(lock, W.fcntl.LOCK_EX)
                W.claim(True)
            W.claim(False)
            self.assertFalse(out.getvalue())
            W.claim(True)
            self.assertEqual(out.getvalue(), "ready\n")
            with patch.object(W.time, "time", return_value=time.time() + 30):
                W.claim(False)
            self.assertEqual(out.getvalue(), "ready\nready\n")

    def test_machine_specific_and_command_gates_stay_home(self):
        for k in [dict(crate="path:a"), dict(crate="tree:a"), dict(crate="dark-fhe-active"),
                  dict(feature="vulkan"), dict(env="X=/tmp/foo"), dict(env="GATE_GB=33"),
                  dict(env="DSIG_VULKAN_REQUIRE_GPU=1"), dict(target="browser")]:
            self.assertFalse(I.spare_candidate(self.make("a", **k), 0), k)
        self.assertFalse(I.spare_candidate(self.make("directory-l1-proof"), 0))
        x = self.make("a")
        self.assertFalse(I.spare_candidate(x, 33000))
        x["queued"]["cmd"] = "cargo test"
        self.assertFalse(I.spare_candidate(x, 0))

    def test_both_queues_and_running_load_limit(self):
        import integrator_spare as W
        with tempfile.TemporaryDirectory() as d, patch.object(W, "SLOTS", Path(d)), \
                patch.object(W.os, "getloadavg", return_value=(45, 1, 1)):
            for q in ("q", "qk"):
                (Path(d) / q).mkdir()
            self.assertEqual(W.pressure(True), "load")
            for q in ("q", "qk"):
                p = Path(d) / q / "ticket"
                p.touch()
                self.assertEqual(W.pressure(True), "pool queue")
                p.unlink()

    def test_interrupt_releases_job_without_publishing_a_failure(self):
        x = self.make("first")
        with tempfile.TemporaryDirectory() as d, patch.dict(I.S, gates={"first": x}, runs={}, need={}), \
                patch.multiple(I, LOOP=Path(d), NEXT=Path(d) / "next", RUNNING={"other"}, AWAY_OWN={}), \
                patch.object(I, "save"), patch.object(I, "log"), patch.object(I, "doing"), \
                patch.object(I.Spare, "call", return_value=({"tree": "tree"}, b"")), patch.object(I.Spare, "send"), \
                patch.object(I, "file_sha", return_value="file"), patch.object(I.time, "sleep", side_effect=StopIteration), \
                patch.object(I, "run_gate", side_effect=I.Lost("pool queue")) as run:
            x["queued"]["sha"] = I.sha("file")
            (Path(d) / "spare.json").write_text(json.dumps(dict(ssh="worker", until=time.time() + 100)))
            with self.assertRaises(StopIteration):
                I.spare_loop()
            run.assert_called_once()
            self.assertEqual(I.RUNNING, {"other"})
            self.assertEqual(I.AWAY_OWN, {})
            self.assertNotIn("now", I.S["runs"]["first"])
            self.assertTrue(x["queued"])
            self.assertEqual(x["status"], "never-run")


class Shares(unittest.TestCase):
    def gate(self, n, **k):
        return {"id": f"{n:020x}", "class": "heavy", "crate": "c", "target": "lib", "features": "", "env": "GATE_GB=8", "line": "a\tc\tlib\t-\t-\theavy\tGATE_GB=8\t-"} | k

    def test_half_of_the_plain_heavy_gates_are_lent(self):
        lent = [n for n in range(200) if I.lent(self.gate(n))]
        self.assertTrue(70 < len(lent) < 130)
        g = self.gate(lent[0])
        self.assertFalse(I.for_hbox(g))
        self.assertTrue(I.for_hbox(self.gate(next(n for n in range(200) if n not in lent))))
        for k in ({"env": "X=/tank/a"}, {"features": "last-proof"}, {"target": "browser"}, {"crate": "path:x"}, {"class": "light"}, {"request": "r"}, {"crate": "dark-fhe-active"}):
            self.assertFalse(I.lent(g | k), k)

    def test_a_lent_gate_must_fit_the_destination(self):
        for share, limit in ((0, I.LIGHT_CAP_GB), (1, I.GPU_CAP_GB)):
            with patch.object(I, "share", return_value=share):
                fits = self.gate(1, crate="panzk-ledger", env=f"GATE_GB={limit} DSIG_PIN=0")
                self.assertEqual(I.lent(fits), share == 0)
                self.assertEqual(I.only_hbox(fits), share == 1)
                large = fits | {"env": f"DSIG_PIN=0 GATE_GB={limit + 1}"}
                self.assertTrue(I.for_hbox(large))
                self.assertFalse(I.only_hbox(large))

    def test_a_waiting_network_gets_memory_before_later_small_jobs(self):
        with patch.object(I, "MEM_SUM", 100), patch.object(I, "S", {"need": {}}):
            memory = I.Memory()
            memory.free = 10
            order = []
            waiting = threading.Event()
            wait = memory.cv.wait_for

            def observed(predicate):
                waiting.set()
                return wait(predicate)

            def job(key, gb):
                def run(cap):
                    order.append(key)
                    return {"status": "green", "peak": 1024}
                memory.run(key, run, gb * 1024)

            with patch.object(memory.cv, "wait_for", observed):
                threads = [threading.Thread(target=job, args=pair, daemon=True) for pair in (("network", 48), ("small", 1))]
                for t in threads:
                    waiting.clear()
                    t.start()
                    self.assertTrue(waiting.wait(5))
                with memory.cv:
                    memory.free += 38
                    memory.cv.notify_all()
                for t in threads:
                    t.join(5)
            self.assertEqual(order, ["network", "small"])
            self.assertEqual(memory.free, 48)

    def test_each_plain_heavy_gate_has_one_machine(self):
        n = {"light": 0, "hbox": 0, "box": 0}
        for i in range(300):
            g = self.gate(i, crate=("panzk-ledger", "solana-squared-node")[i % 2])
            at = "light" if not I.for_hbox(g) else "hbox" if I.only_hbox(g) else "box"
            self.assertFalse(at == "hbox" and i % 2)
            n[at] += 1
        self.assertTrue(all(n.values()), n)

    def test_project_deadline_does_not_prevent_a_second_project(self):
        limits, clock = [], [0]
        def step(who, name, cmd, lg, mem, limit, cwd, *args, **kwargs):
            if name == "emit":
                raise StopIteration
            limits.append((name, limit))
            if name == "build-first":
                clock[0] += 2680
                return (1, 2680, 0, False)
            clock[0] += limit
            return (124, limit, 0, False)
        with tempfile.TemporaryDirectory() as d, patch.multiple(I, LEAN=Path(d), ROOT=Path(d), LOOP=Path(d)), \
                patch.object(I, "tree_gb", return_value=0), patch.object(I, "uniting", return_value=None), \
                patch.object(I, "gate_lean_exes", return_value=[("first", "a"), ("first", "b"), ("second", "c")]), \
                patch.object(I, "doing"), patch.object(I, "art_jobs", return_value=[]), patch.object(I, "step", step):
            for project, exe in [("first", "a"), ("first", "b"), ("second", "c")]:
                old = Path(d) / "src" / I.lean_exe_path(project, exe)
                old.parent.mkdir(exist_ok=True, parents=True)
                old.touch()
            with patch.object(I.time, "monotonic", side_effect=lambda: clock[0]), self.assertRaises(StopIteration):
                I.emit("commit")
        self.assertEqual(limits, [("build-first", 2700), ("build-first-a", 20), ("build-second", 2700)])

    def test_a_feature_set_does_not_wait_for_the_files_of_red_jobs(self):
        red = [f"red{i}" for i in range(I.FEW + 1)]
        jobs = [{"name": n, "outputs": n} for n in red] + [{"name": "good", "outputs": "g"}]
        for have, want in (({"g"}, "E"), (set(), None)):
            with tempfile.TemporaryDirectory() as d, patch.object(I, "ARTS", Path(d)), patch.object(I, "parse_jobs", return_value=jobs), \
                    patch.object(I.registries, "at", return_value=""), patch.object(I, "ensure"), patch.dict(I.S, {"emitted": {"commit": "E", "failed": red}, "emit": {}}):
                for f in have:
                    (Path(d) / f).touch()
                self.assertEqual(I.whole("P"), want)


class Renew(unittest.TestCase):
    def test_a_changed_file_is_newer_than_an_older_commits_build(self):
        with tempfile.TemporaryDirectory() as d:
            loop, view = Path(d) / "loop", Path(d) / "view"
            loop.mkdir()
            view.mkdir()
            for n in ("same.rs", "other.rs"):
                (loop / n).write_text(n)
                os.utime(loop / n, (1000, 1000))
                os.link(loop / n, view / n)
            built = time.time() - 1                      # the older commit was compiled after the loop's checkout
            with patch.object(I, "changed", side_effect=lambda a, b: {"A": ["other.rs", "gone.rs"], "B": []}[a]):
                I.renew(view, "C", {"A", "B"})
            self.assertGreater((view / "other.rs").stat().st_mtime, built)
            self.assertEqual((view / "other.rs").read_text(), "other.rs")
            self.assertEqual([(view / "same.rs").stat().st_mtime, (loop / "other.rs").stat().st_mtime], [1000, 1000])


if __name__ == "__main__":
    unittest.main()
