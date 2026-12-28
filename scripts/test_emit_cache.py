# SPDX-License-Identifier: AGPL-3.0-or-later
"""Focused emission probes. The end-to-end case compiles one tiny Lean executable
and one dependency-free Rust unit test, outside the workshop's workspaces."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
import zipfile

HERE = Path(__file__).resolve().parent


class Generation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = os.environ | dict(EMIT_STORE=str(self.root / "store"), EMIT_REMOTE="",
                                     CARGO_TARGET_DIR=str(self.root / "target"), EMIT_LIMIT="90",
                                     EMIT_BLOCKED=str(self.root / "blocked"))
        for name in ("EMIT_MANIFEST", "EMIT_SOURCE_ROOT", "EMIT_WRAP", "GIT_INDEX_FILE", "GIT_DIR",
                     "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            self.env.pop(name, None)
        for name in ("emit-all", "emit_cache.py", "emit-bin/cargo", "check-artifacts", "registries.py"):
            dst = self.root / "scripts" / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(HERE / name, dst)
        self.write("rust-toolchain.toml", (HERE.parent / "rust-toolchain.toml").read_text())
        self.write("lean/lean-toolchain", (HERE.parent / "panzk/lean/lean-toolchain").read_text())
        self.write("lean/lakefile.toml", 'name = "sample"\n[[lean_exe]]\nname = "writer"\nroot = "Write"\n')
        self.write("Cargo.toml", '[workspace]\nmembers=["reader"]\nresolver="2"\n')
        self.write("reader/Cargo.toml", '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n')
        self.write("scripts/artifacts.tsv",
                   "tiny/emit\tlean\tlean\twriter\t@OUT@/reader/value\treader/value\t1\t-\n"
                   "tiny/after\tlean\tlean\twriter\t@OUT@/reader/read @OUT@/reader/value\treader/read\t1\ttiny/emit\n"
                   "unrelated/job\tcmd\t.\tfalse\t-\tunused\t1\t-\n")
        self.write("reader/src/lib.rs", '''#[cfg(test)]
mod tests {
    #[test]
    fn emitted_bytes() {
        assert_eq!(include_str!("../read"), std::env::var("EXPECTED").unwrap());
    }
}
''')

    def write(self, p, data):
        path = self.root / p
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        return path

    def call(self, *args, rc=0):
        t = time.monotonic()
        r = subprocess.run(["bash", "scripts/emit-all", *args], cwd=self.root, env=self.env,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"{time.monotonic()-t:.3f}s {args}: {r.stdout}", flush=True)
        self.assertEqual(r.returncode, rc, r.stdout)
        return r.stdout

    def test_landing_retry_compares_verified_cargo_inputs(self):
        def write_program(value):
            self.write("lean/Write.lean", """def main (args : List String) : IO Unit := do
  match args with
  | [dst] => IO.FS.writeFile dst "VALUE"
  | [dst, src] => IO.FS.writeFile dst (← IO.FS.readFile src)
  | _ => throw (IO.userError "missing argument")
""".replace("VALUE", value))

        def run(previous, expected="one"):
            self.env["EXPECTED"] = expected
            return self.call("--change-cargo", previous, "test", "--offline", "-p", "reader", "--lib",
                             "--", "tests::emitted_bytes", "--exact")

        write_program("one")
        first = run("-")
        self.assertIn("test tests::emitted_bytes ... ok", first)
        key = first.split("change: cargo inputs run ")[1].splitlines()[0]
        self.assertEqual(len(key), 64)
        self.write("reader/read", "tampered")
        same = run(key)
        self.assertIn("change: cargo inputs reuse " + key, same)
        self.assertNotIn("test result:", same)
        self.assertEqual((self.root / "reader/read").read_text(), "one")

        write_program("two")
        changed = run(key, "two")
        self.assertIn("test tests::emitted_bytes ... ok", changed)
        self.assertNotIn("change: cargo inputs reuse", changed)
        # An unreviewed command cannot supply reusable evidence.
        self.write("scripts/artifacts.tsv", "tiny/other\tcmd\t.\tprintf one >\t@OUT@/reader/read\treader/read\t1\t-\n")
        unknown = run(key)
        self.assertIn("test tests::emitted_bytes ... ok", unknown)
        self.assertIn("change: cargo inputs run -", unknown)

    def test_warm_export_keeps_its_producers_when_listing_a_crate(self):
        self.write("scripts/artifacts.tsv", "")
        self.write("scripts/artifacts.d/source.tsv",
                   "x/build\tcmd\t.\tprintf x >\t@OUT@/reader/value\treader/value\t1\t-\n")
        self.write("scripts/artifacts.d/runtime.tsv",
                   "x/run\tcmd\t.\tprintf y >\t@OUT@/reader/read\treader/read\t1\t-\n")
        self.write("reader/src/lib.rs", 'pub const X: &str = include_str!("../value");')
        self.write("reader/value", "x")
        with (self.root / "reader/Cargo.toml").open("a") as f:
            f.write('[package.metadata.artifacts]\nrun = ["x/run"]\n')
        self.assertEqual(self.call("--outputs", "--for", "reader").splitlines(), ["reader/value"])
        self.assertEqual(self.call("--outputs", "--run", "reader").splitlines(), ["reader/read", "reader/value"])

    def test_split_manifest_preserves_keys_receipt_and_selection(self):
        from emit_cache import read_record, sha
        self.write("lean/Write.lean", """def main (args : List String) : IO Unit := do
  match args with
  | [dst] => IO.FS.writeFile dst "one"
  | [dst, src] => IO.FS.writeFile dst (← IO.FS.readFile src)
  | _ => throw (IO.userError "missing argument")
""")
        first, after, extra = (self.root / "scripts/artifacts.tsv").read_text().splitlines(True)
        self.write("scripts/artifacts.tsv", first + after)
        self.assertIn("2 ran", self.call("tiny/after"))
        receipt = self.root / "target/emit-all/inputs.json"
        expected = sha(receipt)
        keys = {n: j["key"] for n, j in read_record(receipt)["jobs"].items()}
        self.assertEqual(set(keys), {"tiny/emit", "tiny/after"})
        self.assertTrue(all(keys.values()))

        # Both jobs move in reverse creation order. No new generation is needed.
        self.write("scripts/artifacts.tsv", "")
        moved = self.write("scripts/artifacts.d/b.tsv", after)
        self.write("scripts/artifacts.d/a.tsv", first)
        self.call("--verify-files", expected)
        self.assertEqual(self.call("--outputs", "tiny/after").splitlines(), ["reader/read", "reader/value"])
        self.assertIn("2 verified in place", self.call("--tests-for", "reader"))
        self.assertEqual(sha(receipt), expected)
        self.call("--stage", "export", "tiny/after")
        self.assertEqual((self.root / "export/reader/read").read_text(), "one")

        # Changing the row without changing what its executable writes still
        # changes its key. A legacy addition must be visible alongside both.
        moved.write_text(after.replace("\t1\t", "\t2\t"))
        self.assertIn("manifest differs", self.call("--verify-files", expected, rc=1))
        self.write("scripts/artifacts.tsv", extra)
        self.assertEqual(self.call("--outputs").splitlines(), ["reader/read", "reader/value", "unused"])
        self.assertIn("1 ran", self.call("tiny/after"))
        new = read_record(receipt)["jobs"]
        self.assertEqual(keys["tiny/emit"], new["tiny/emit"]["key"])
        self.assertNotEqual(keys["tiny/after"], new["tiny/after"]["key"])

        self.env["EMIT_MANIFEST"] = "custom.tsv"
        self.write("custom.tsv", first)
        self.assertEqual(self.call("--outputs").splitlines(), ["reader/value"])
        self.assertIn("no job matches", self.call("tiny/after", rc=1))

    def test_lane(self):
        def edit(value):
            path = self.write("lean/Write.lean", '''def main (args : List String) : IO Unit := do
  match args with
  | [dst] => IO.FS.writeFile dst "VALUE"
  | [dst, src] => IO.FS.writeFile dst (← IO.FS.readFile src)
  | _ => throw (IO.userError "missing argument")
'''.replace("VALUE", value))
            os.utime(path, (1, 1))
            self.env["EXPECTED"] = value

        cmd = ("--guard", "--", "bash", "-c", "cargo test --offline -p reader --lib -- tests::emitted_bytes --exact")
        edit("one")
        self.assertIn("1 passed", self.call(*cmd))
        edit("two")
        result = self.call(*cmd)
        self.assertIn("1 passed", result)
        self.assertEqual((self.root / "reader/read").read_text(), "two")
        self.write("lean/Unrelated.lean", "def unrelated := 42")
        unchanged = self.call(*cmd)
        self.assertIn("0 ran", unchanged)
        self.assertNotIn("lake build", unchanged)
        (self.root / "reader/read").unlink()
        self.assertIn("1 restored", self.call(*cmd))
        receipt = json.loads((self.root / "target/emit-all/inputs.json").read_bytes())[0]
        key = receipt["jobs"]["tiny/after"]["key"]
        archive = self.root / "store" / key
        with zipfile.ZipFile(archive) as z:
            index = z.read("index.json")
        with zipfile.ZipFile(archive, "w") as z:
            z.writestr("index.json", index)
            z.writestr("files/reader/read", b"BAD")
        self.write("reader/read", "old")
        result = self.call(*cmd)
        self.assertIn("SHA-256 mismatch", result)
        self.assertIn("1 passed", result)
        # A second store starts empty. Exercise both directions of rsync
        # without requiring a service, and the desk's direct Cargo path.
        self.env.update(EMIT_REMOTE=str(self.root / "store"), EMIT_STORE=str(self.root / "second"))
        (self.root / "reader/read").unlink()
        direct = ["cargo", "test", "--offline", "-p", "reader", "--lib", "--", "tests::emitted_bytes", "--exact"]
        self.assertIn("1 restored", self.call("--guard-cargo", json.dumps(direct), "--", *direct))
        edit("three")
        self.assertIn("1 passed", self.call(*cmd))
        receipt = json.loads((self.root / "target/emit-all/inputs.json").read_bytes())[0]
        self.assertTrue((self.root / "store" / receipt["jobs"]["tiny/after"]["key"]).is_file())
        self.write("lean/Write.lean", "this cannot compile")
        result = self.call(*cmd, rc=2)
        self.assertIn("Cargo did not run", result)
        self.assertNotIn("1 passed", result)

    def test_newer_runtime_requirement_on_older_base(self):
        with (self.root / "reader/Cargo.toml").open("a") as f:
            f.write('[package.metadata.artifacts]\nrun = ["tiny/new"]\n')
        result = self.call("--guard", "--", "cargo", "test", "--offline", "-p", "reader", rc=2)
        self.assertIn("reader/Cargo.toml (reader) requests runtime job tiny/new", result)
        self.assertIn("scripts/artifacts.tsv does not declare", result)
        self.assertIn("Cargo did not run", result)
        self.assertNotIn("lake build", result)

    def test_publication_is_complete_and_bound_to_the_checkout(self):
        import integrator as I
        from unittest.mock import patch
        self.write("scripts/artifacts.tsv", "custom/x\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n")
        self.write("input", "first")
        self.call("custom/x")
        root = self.root / "publisher"
        loop = root / "loop"
        loop.mkdir(parents=True)
        state = dict(emitted=None, emit={})
        def git(*args):
            return subprocess.check_output(["git", "-c", "user.name=test", "-c", "user.email=test@localhost",
                                            "-c", "commit.gpgSign=false", *args], cwd=self.root, env=self.env, text=True).strip()
        git("init", "-q")
        git("add", "input", "scripts/artifacts.tsv")
        git("commit", "-qm", "first")
        head = git("rev-parse", "HEAD")
        with patch.multiple(I, ROOT=root, LOOP=loop, ARTS=root / "artifacts", S=state), patch.object(I, "gate_lean_exes", return_value=[]):
            I.publish_emission(self.root, head, loop, 1)
            marker = loop / "emitted.json"
            def verify():
                return subprocess.run(["python3", "scripts/emit_cache.py", "--verify-receipt", str(marker)],
                                      env=self.env, cwd=self.root).returncode
            self.assertEqual(verify(), 0)
            self.write("input", "second")
            git("commit", "-qm", "second", "--", "input")
            self.assertNotEqual(verify(), 0)
            self.call("custom/x")
            new = git("rev-parse", "HEAD")
            with patch.object(I.subprocess, "run", side_effect=OSError("store full")), self.assertRaises(OSError):
                I.publish_emission(self.root, new, loop, 1)
            self.assertEqual(json.loads(marker.read_bytes())["commit"], head)
            self.assertEqual((I.ARTS / "reader/value").read_text(), "first")
            self.write("reader/value", "wrong!")
            with self.assertRaisesRegex(RuntimeError, "staged emission SHA-256 mismatch"):
                I.publish_emission(self.root, new, loop, 1)
            self.assertEqual(json.loads(marker.read_bytes())["commit"], head)
            self.assertEqual((I.ARTS / "reader/value").read_text(), "first")
            self.write("reader/value", "second")
            I.publish_emission(self.root, new, loop, 1)
            self.assertEqual(verify(), 0)
            self.write("reader/value", "damage")
            self.assertNotEqual(verify(), 0)

    def test_check_reads_new_inputs_without_changing_workspace(self):
        self.write("scripts/artifacts.tsv",
                   "x/first\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n"
                   "x/copy\tcmd\t.\tcat @OUT@/reader/value >\t@OUT@/reader/read\treader/read\t1\tx/first\n")
        self.write("input", "right")
        self.write("reader/read", "right")
        result = self.call("--check", rc=1)
        self.assertIn("MISSING      reader/value", result)
        self.assertNotIn("DIFFERS      reader/read", result)
        self.assertFalse((self.root / "reader/value").exists())

    def test_batch_keeps_last_bytes_out_of_verified_bases(self):
        import integrator as I
        from unittest.mock import patch
        self.write("scripts/artifacts.tsv",
                   "x/first\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n"
                   "x/copy\tcmd\t.\tcat @OUT@/reader/value >\t@OUT@/reader/read\treader/read\t1\tx/first\n"
                   "x/other\tcmd\t.\tcat other >\t@OUT@/reader/other\treader/other\t1\t-\n")
        self.write("input", "first")
        self.write("other", "A")
        root = self.root / "publisher"
        loop = root / "loop"
        loop.mkdir(parents=True)
        state = dict(emitted=None, emit={})
        def publish():
            part = json.loads((self.root / "target/emit-all/pass.json").read_bytes())[0]
            I.publish_emission(self.root, "src", loop, 1, {n: {} for n in part["failed"]}, part["deferred"])
            return json.loads((loop / "emitted.json").read_bytes())
        with patch.multiple(I, ROOT=root, LOOP=loop, ARTS=root / "artifacts", S=state), patch.object(I, "gate_lean_exes", return_value=[]):
            self.call("--batch")
            self.assertTrue(publish()["verified"])
            self.write("reader/read", "untrusted")
            self.write("input", "second")
            self.call("--batch", "--defer", "x/copy")
            marker = publish()
            self.assertEqual(marker["deferred"], ["x/copy"])
            self.assertNotIn("verified", marker)
            self.assertEqual((I.ARTS / "reader/read").read_text(), "first")
            self.assertEqual((I.ARTS / "reader/value").read_text(), "second")
            self.call("--batch", "x/copy")
            self.assertTrue(publish()["verified"])
            self.assertEqual((I.ARTS / "reader/read").read_text(), "second")
            (self.root / "input").unlink()
            self.write("other", "B")
            self.call("--batch", rc=1)
            marker = publish()
            self.assertEqual(marker["failed"], ["x/copy", "x/first"])
            self.assertNotIn("verified", marker)
            self.assertEqual((I.ARTS / "reader/value").read_text(), "second")
            self.assertEqual((I.ARTS / "reader/other").read_text(), "B")

    def test_a_red_job_of_main_stops_nobody_who_has_its_inputs(self):
        import hashlib
        import integrator as I
        from unittest.mock import patch
        rows = ["x/first\tcmd\t.\tgrep good @SRC@/input >\t@OUT@/reader/value\treader/value\t1\t-",
                "x/copy\tcmd\t.\tcat @OUT@/reader/value >\t@OUT@/reader/read\treader/read\t1\tx/first"]
        self.write("scripts/artifacts.tsv", "".join(
            f"{r}\n# reviewed-command\t{r.split(chr(9))[0]}\t{hashlib.sha256(r.encode()).hexdigest()[:24]}\n" for r in rows))
        root = self.root / "publisher"
        loop = root / "loop"
        loop.mkdir(parents=True)
        def publish(failed):
            I.publish_emission(self.root, "src", loop, 1, {n: {} for n in failed})
            return json.loads((loop / "emitted.json").read_bytes())
        with patch.multiple(I, ROOT=root, LOOP=loop, ARTS=root / "artifacts", S=dict(emitted=None, emit={})), patch.object(I, "gate_lean_exes", return_value=[]):
            self.write("input", "good one\n")
            self.call("--batch")
            self.assertTrue(publish([])["verified"])
            self.write("input", "bad\n")
            self.call("--batch", rc=1)
            marker = publish(["x/first", "x/copy"])
            self.assertEqual(marker["failed"], ["x/copy", "x/first"])
            told = subprocess.run(["python3", "scripts/emit_cache.py", "--verify-files", marker["verified"]], cwd=self.root, env=self.env, text=True, capture_output=True)
            self.assertEqual((told.returncode, told.stderr), (0, ""))
            # One that no receipt names leaves the generation unusable for a base.
            self.assertNotIn("verified", publish(["x/first", "x/copy"] + ["lean/other"] * 1 + [f"n{i}" for i in range(9)]))
        said = self.call("--workspace", "--tests-for", "reader")
        self.assertIn("RED ON MAIN, not run here: x/copy, x/first", said)
        self.assertEqual((self.root / "reader/read").read_text(), "good one\n")
        self.call("x/first", rc=1)                       # asked for by name it runs
        self.write("input", "good two\n")                # and so it does for whoever mends it
        self.assertNotIn("RED ON MAIN", self.call("--workspace", "--tests-for", "reader"))
        self.assertEqual((self.root / "reader/read").read_text(), "good two\n")
        self.write("input", "bad\n")                      # what was mended is forgotten as main's red
        self.call("--workspace", "--tests-for", "reader", rc=2)

    def test_warm_rust_output_keeps_its_producer(self):
        self.write("scripts/artifacts.tsv", "x/job\tcmd\t.\tcat input >\t@OUT@/reader/value.rs\treader/value.rs\t1\t-\n")
        self.write("reader/src/lib.rs", 'pub const VALUE: &str = include_str!("../value.rs");')
        for value in ("one", "two"):
            self.write("input", value)
            self.call("--for", "reader")
            self.assertEqual((self.root / "reader/value.rs").read_text(), value)

    def test_directory_retires_only_its_previous_members(self):
        self.write("scripts/artifacts.tsv", "x/job\tcmd\t.\tcp -r data/.\t@OUT@/reader/gen/\treader/gen/\t1\t-\n")
        self.write("data/kept", "first")
        self.write("data/old", "earlier")
        self.write("reader/gen/foreign", "unowned")
        self.call("x/job")
        (self.root / "data/old").unlink()
        self.call("--batch", "--defer", "x/job")
        self.call("x/job")
        self.assertFalse((self.root / "reader/gen/old").exists())
        self.assertEqual((self.root / "reader/gen/foreign").read_text(), "unowned")

    @unittest.skipUnless(sys.platform == "linux", "integrator host")
    def test_probes_and_late_builds_share_one_project_budget(self):
        import emit_cache as E
        from unittest.mock import patch
        now, calls, remaining = [0], [], {}
        def run(cmd, cwd, **kw):
            calls.append((cwd, float(cmd[3])))
            now[0] += 2690 if len(calls) == 1 else 10
            return 1
        with patch.object(E.subprocess, "call", side_effect=run), patch.object(E.time, "monotonic", side_effect=lambda: now[0]), \
                patch.dict(os.environ, EMIT_BATCH_SECONDS="2700"):
            self.assertEqual(E.lake_call("one", ["a"], remaining), 1)
            self.assertEqual(E.lake_call("one", ["--no-build", "b"], remaining, 120), 1)
            self.assertEqual(E.lake_call("one", ["late"], remaining), 124)
            self.assertEqual(E.lake_call("two", ["c"], remaining), 1)
        self.assertEqual(calls, [("one", 2700), ("one", 10), ("two", 2700)])

    def test_stuck_project_and_producer_do_not_block_an_independent_output(self):
        self.write("scripts/artifacts.tsv",
                   "x/stuck\tlean\tlean\twriter\t@OUT@/reader/a\treader/a\t1\t-\n"
                   "x/slow\tcmd\t.\tsleep 30 && echo late >\t@OUT@/reader/b\treader/b\t1\t-\n"
                   "x/ok\tcmd\t.\techo good >\t@OUT@/reader/c\treader/c\t1\t-\n")
        lake = self.write("bin/lake", "#!/bin/sh\ncase \"$*\" in *--no-build*) touch ../unexpected-probe;; esac\nsleep 30\n")
        lake.chmod(0o755)
        self.env.update(EMIT_BATCH_SECONDS="1", PATH=str(lake.parent) + os.pathsep + self.env["PATH"])
        start = time.monotonic()
        output = self.call("--batch", rc=1)
        self.assertLess(time.monotonic() - start, 25)
        self.assertIn("lake build timed out", output)
        self.assertFalse((self.root / "unexpected-probe").exists())
        report = json.loads((self.root / "target/emit-all/pass.json").read_bytes())[0]
        self.assertEqual(report["failed"], ["x/slow", "x/stuck"])
        self.assertEqual(report["completed"], ["x/ok"])
        self.assertEqual((self.root / "reader/c").read_text(), "good\n")

    def test_integrator_releases_batch_before_a_slow_miss(self):
        import integrator as I
        from unittest.mock import patch
        self.write("scripts/artifacts.tsv",
                   "x/first\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n"
                   "x/slow\tcmd\t.\tcat @OUT@/reader/value >\t@OUT@/reader/read\treader/read\t1\tx/first\n")
        self.write("input", "fresh")
        root = self.root / "pub"
        loop = root / "loop"
        loop.mkdir(parents=True)
        (root / "src").symlink_to(self.root, target_is_directory=True)
        state = dict(emitted=None, emit={})
        state["emit"]["x/slow"] = {"since": "old", "commit": "old", "log": "old"}
        seen = []
        def step(who, label, cmd, lg, mem, limit, cwd, env, *args, **kw):
            lg.parent.mkdir(exist_ok=True, parents=True)
            if label == "later":
                first = json.loads((loop / "emitted.json").read_bytes())
                self.assertEqual(first["deferred"], ["x/slow"])
                self.assertEqual(state["emit"]["x/slow"]["since"], "old")
                self.assertNotIn("verified", first)
                self.assertEqual((I.ARTS / "reader/value").read_text(), "fresh")
            seen.append(label)
            with lg.open("w") as f:
                rc = subprocess.call(["bash", "-c", cmd], cwd=cwd, env=self.env | env,
                                     stdout=f, stderr=subprocess.STDOUT)
            return rc, 1, None, None
        with patch.multiple(I, ROOT=root, LOOP=loop, LEAN=root, ARTS=root / "artifacts", S=state,
                            LATER_JOBS={"x/slow"}, BUILD_ENV={}, gate_lean_exes=lambda *a, **kw: [],
                            tree_gb=lambda *a: 0, uniting=lambda *a: False, doing=lambda *a: None, step=step):
            I.emit("fixture")
            self.assertEqual(seen, ["emit", "later"])
            self.assertTrue(state["emitted"]["verified"])
            self.assertEqual((I.ARTS / "reader/read").read_text(), "fresh")
            (self.root / "input").unlink()
            I.emit("broken")
            self.assertEqual(state["emitted"]["failed"], ["x/first", "x/slow"])
            self.assertNotIn("verified", state["emitted"])

    def test_gate_build_failure_keeps_independent_outputs(self):
        import integrator as I
        from unittest.mock import patch
        self.write("scripts/artifacts.tsv", "x/ok\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n")
        self.write("input", "independent")
        root = self.root / "pub"
        loop = root / "loop"
        loop.mkdir(parents=True)
        (root / "src").symlink_to(self.root, target_is_directory=True)
        state = dict(emitted=None, emit={})
        gates = [("lean", t) for t in ("good", "stale", "absent")]
        good, stale, absent = [I.lean_exe_path(*pair) for pair in gates]
        self.write(good, "current")
        self.write(stale, "previous")
        def step(who, label, cmd, lg, mem, limit, cwd, env, *args, **kw):
            lg.parent.mkdir(exist_ok=True, parents=True)
            if label.startswith("build-"):
                return int("--no-build good" not in cmd), 1, None, None
            return subprocess.call(["bash", "-c", cmd], cwd=cwd, env=self.env | env), 1, None, None
        with patch.multiple(I, ROOT=root, LOOP=loop, LEAN=root, ARTS=root / "artifacts", S=state,
                            BUILD_ENV={}, gate_lean_exes=lambda *a, **kw: gates, tree_gb=lambda *a: 0,
                            uniting=lambda *a: False, doing=lambda *a: None, step=step):
            I.emit("fixture")
            marker = json.loads((loop / "emitted.json").read_bytes())
            self.assertEqual(marker["failed"], sorted([stale, absent]))
            self.assertTrue(marker["verified"])          # a gate's program is no emission job, and whoever needs it builds it
            self.assertEqual((I.ARTS / "reader/value").read_text(), "independent")
            self.assertEqual((I.ARTS / good).read_text(), "current")
            self.assertFalse((I.ARTS / stale).exists())
            self.assertFalse((I.ARTS / absent).exists())

    def test_publication_removal_advances_generation(self):
        import integrator as I
        from unittest.mock import patch
        self.write("scripts/artifacts.tsv", "x/job\tcmd\t.\tcp -r data/.\t@OUT@/reader/gen/\treader/gen/\t1\t-\n")
        self.write("data/stays", "same")
        old = self.write("data/goes", "gone")
        root = self.root / "pub"
        loop = root / "loop"
        loop.mkdir(parents=True)
        state = dict(emitted=None, emit={})
        with patch.multiple(I, ROOT=root, LOOP=loop, ARTS=root / "artifacts", S=state), patch.object(I, "gate_lean_exes", return_value=[]):
            self.call("x/job")
            I.publish_emission(self.root, "one", loop, 1)
            first = state["emitted"]["rev"]
            I.publish_emission(self.root, "two", loop, 1)
            self.assertEqual(first, state["emitted"]["rev"])
            old.unlink()
            self.call("x/job")
            I.publish_emission(self.root, "three", loop, 1)
            self.assertNotEqual(first, state["emitted"]["rev"])
            self.assertFalse((I.ARTS / "reader/gen/goes").exists())

    def test_lake_executable_root_in_sibling_directory(self):
        self.write("lean/lakefile.toml", 'name = "sample"\n[[lean_exe]]\nname = "writer"\nroot = "Write"\nsrcDir = "../bench"\n')
        self.write("scripts/artifacts.tsv", "tiny/zklean\tlean\tlean\twriter\t> @OUT@/reader/value\treader/value\t1\t-\n")
        for value in ("one", "two"):
            path = self.write("bench/Write.lean", f'def main : IO Unit := IO.print "{value}"\n')
            os.utime(path, (1, 1))
            self.assertIn("1 ran", self.call("tiny/zklean"))
            self.assertEqual((self.root / "reader/value").read_text(), value)
            again = self.call("tiny/zklean")
            self.assertIn("1 verified in place", again)
            self.assertNotIn("lake build", again)

    def test_receipt_upgrade_still_builds_a_missing_emitter_on_a_miss(self):
        import emit_cache as E
        self.write("lean/Write.lean", 'def main (args : List String) : IO Unit := IO.FS.writeFile args.head! "one"\n')
        self.assertIn("1 ran", self.call("tiny/emit"))
        receipt = self.root / "target/emit-all/inputs.json"
        old = E.read_record(receipt)
        # Reproduce a portable legacy inventory, even on runners where
        # Lake returns a synthetic trace without an input list.
        record = old["lake"]["lean:writer"]
        files = ["lean/Write.lean", "lean/lakefile.toml", "lean/lean-toolchain"]
        old["lake"]["lean:writer"] = dict(artifact=record["artifact"], platform=list(E.PLATFORM),
                                            files=files, inputs=E.digest([(f, E.sha(self.root / f)) for f in files]))
        binary = self.root / "lean/.lake/build/bin/writer"
        binary.unlink()
        # A machine with just the old receipt can still restore a hit.
        E.write_record(receipt, old)
        value = self.root / "reader/value"
        value.unlink()
        self.assertIn("1 restored", self.call("tiny/emit"))
        self.assertFalse(binary.exists())
        # The same receipt cannot supply a binary on a miss.
        E.write_record(receipt, old)
        value.unlink()
        self.env["EMIT_STORE"] = str(self.root / "empty")
        result = self.call("tiny/emit")
        self.assertIn("lake build writer", result)
        self.assertIn("1 ran", result)
        self.assertEqual(value.read_text(), "one")

    def test_a_record_holds_where_no_package_is(self):
        import emit_cache as E
        pkg = "p/.lake/packages/svm/Svm.lean"
        files = ["p/A.lean", "p/lake-manifest.json", pkg]
        here = os.getcwd()
        self.addCleanup(os.chdir, here)
        for f in files:
            self.write(f, "one")
        os.chdir(self.root)
        r = dict(files=files, inputs=E.sources(files), own=E.own(files), platform=list(E.PLATFORM))
        self.assertTrue(E.unchanged(r))
        self.write(pkg, "two")
        E.source.cache_clear()
        self.assertFalse(E.unchanged(r))
        shutil.rmtree(self.root / "p/.lake")
        self.assertTrue(E.unchanged(r))
        self.assertFalse(E.unchanged({k: v for k, v in r.items() if k != "own"}))
        self.write("p/lake-manifest.json", "another revision")
        E.source.cache_clear()
        self.assertFalse(E.unchanged(r))

    def test_ledger_does_not_build_its_vm_test_fixture(self):
        """A fresh ledger build needs no recorder. The VM tests still need the q22 source."""
        import argparse
        import contextlib
        from unittest.mock import patch
        from emit_cache import selection

        def jobs(crate, tests=False):
            opts = argparse.Namespace(jobs=[], crates=[] if tests else [crate],
                                      tests=[crate] if tests else [], run=[])
            return selection(opts)[0]

        with contextlib.chdir(HERE.parent), patch.dict(os.environ, EMIT_MANIFEST=""):
            ledger = jobs("panzk-ledger")
            self.assertIn("panzk/sem-vm-state", ledger)
            for selected in (ledger, jobs("panzk-ledger", tests=True)):
                self.assertEqual([n for n in selected if n.startswith("panzk/recorded-")], [])
            vm = jobs("panzk-vm", tests=True)
            source = "panzk/crates/panzk-zkvm/artifacts/sem_vm/fp_parallel_q22/source.txt"
            self.assertTrue(any(source in j["outputs"] for j in vm.values()))

    def test_focused_cargo_tests_do_not_build_examples(self):
        """The example still embeds its input. A named test doesn't need it."""
        self.write("reader/src/lib.rs", "pub fn answer() -> u8 { 42 }")
        self.write("reader/tests/check.rs", "#[test] fn works() { assert_eq!(reader::answer(), 42); }")
        self.write("reader/examples/example.rs", 'fn main() { println!("{}", include_str!("../value")); }')
        self.write("scripts/artifacts.tsv",
                   "demo/only\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n")
        def cargo(*target):
            return self.call("--guard", "--", "cargo", "test", "--offline", "-p", "reader", *target)

        self.assertIn("1 passed", cargo("--test", "check"))
        self.assertIn("0 ran", cargo("--lib"))
        self.assertFalse((self.root / "reader/value").exists())
        self.write("input", "first")
        for targets in ((), ("--example", "example"), ("--lib", "--examples"), ("--all-targets",)):
            self.assertIn("1 ran", cargo(*targets))
        self.write("input", "second")
        self.write("reader/examples/example.rs", 'pub fn read() -> String { include_str!("../value").into() }')
        self.write("reader/tests/check.rs", '#[path = "../examples/example.rs"] mod reused;\n'
                   '#[test] fn works() { assert_eq!(reused::read(), "second"); }')
        self.assertIn("1 ran", cargo("--test=check"))
        # A manifest can place the test itself in examples/.
        with (self.root / "reader/Cargo.toml").open("a") as f:
            f.write('[[test]]\nname="shared"\npath="examples/example.rs"\n')
        self.write("reader/tests/check.rs", "#[test] fn works() {}")
        self.write("input", "third")
        self.write("reader/examples/example.rs",
                   '#[test] fn shared() { assert_eq!(include_str!("../value"), "third"); }')
        self.assertIn("1 passed", cargo("--test", "shared"))

    def test_zkvm_named_test_omits_q22_example(self):
        import argparse
        import contextlib
        from unittest.mock import patch
        from emit_cache import cargo_selection, selection

        def source_selected(*args):
            flags = cargo_selection(["test", "-p", "panzk-zkvm", *args])
            opts = argparse.Namespace(jobs=[], crates=[], tests=["panzk-zkvm"], run=["panzk-zkvm"],
                                      test_targets="--test-targets" in flags)
            jobs = selection(opts)[0]
            source = "panzk/crates/panzk-zkvm/artifacts/sem_vm/fp_parallel_q22/source.txt"
            return any(source in j["outputs"] for j in jobs.values())

        with contextlib.chdir(HERE.parent), patch.dict(os.environ, EMIT_MANIFEST=""):
            self.assertFalse(source_selected("--test", "aurora_dealerless_48_orders"))
            self.assertTrue(source_selected("--example", "fp_parallel_registered"))


    def test_every_command_of_the_manifest_is_reviewed(self):
        """A row whose command changed is made again by every emission and every lane, until its review is renewed.
        See first that it opens nothing but its sources and files of the jobs before it."""
        from emit_cache import jobs_of, review_fingerprint, reviewed_command
        from registries import ARTIFACTS, workspace
        jobs = jobs_of(workspace(HERE.parent, ARTIFACTS))
        self.assertEqual({n: review_fingerprint(j)
                          for n, j in jobs.items() if j["kind"] == "cmd" and not reviewed_command(j)}, {})

    def test_local_command_review_is_bound_to_the_row(self):
        import hashlib
        from emit_cache import jobs_of, reviewed_command
        command = ".\tprintf example >\t@OUT@/reader/value"
        original = f"new/job\tcmd\t{command}\treader/value\t1\tupstream"
        fingerprint = hashlib.sha256(original.encode()).hexdigest()[:24]
        def reviewed(name, cmd, after="upstream", output="reader/value", cap=1):
            row = f"{name}\tcmd\t{cmd}\t{output}\t{cap}\t{after}\n"
            return reviewed_command(jobs_of(row + f"# reviewed-command\t{name}\t{fingerprint}\n")[name])
        with self.assertRaisesRegex(ValueError, "invalid job"):
            jobs_of("x\tcmd\t.\tmake\t-\tfirst\t1\t-\nx\tcmd\t.\tmake\t-\tsecond\t1\t-\n")
        self.assertTrue(reviewed("new/job", command))
        self.assertFalse(reviewed("new/job", command, "-"))
        self.assertFalse(reviewed("other/job", command))
        self.assertFalse(reviewed("new/job", command, output="reader/other"))
        self.assertFalse(reviewed("new/job", command, cap=2))
        self.assertFalse(reviewed("new/job", command.replace("example", "changed")))
        self.assertFalse(reviewed("panzk/recorded-shapes", command))
        self.assertFalse(reviewed("panzk/verifier", command))
        self.assertFalse(reviewed("panzk/passkey-wasm", command))

    def test_recording_selectors_require_reviewed_inputs(self):
        from emit_cache import reviewed_command
        def approved(name, folder, target, args, *deps):
            return reviewed_command(dict(name=name, row=[name, "cmd", folder, target, args], deps=set(deps)))
        target = "cargo run --locked -q --profile test -p panzk-zkvm --example record_shapes"
        args = "-- @OUT@/panzk/crates/panzk-zkvm/artifacts fp verifier legs general-ladder general-dealer general-gauge root-clearing"
        deps = ("panzk/general-venue", "panzk/root-clearing-book")
        self.assertTrue(approved("panzk/recorded-shapes", ".", target, args, *deps))
        self.assertFalse(approved("panzk/recorded-shapes", ".", target, args, deps[0]))
        self.assertFalse(approved("panzk/recorded-shapes", ".", target, args + " other", *deps))
        target = """sh -c 'lake build -q panzk-verifier-emit && .lake/build/bin/panzk-verifier-emit "$1" "$1/small" "$1/general_dealer"' emit"""
        args = "@OUT@/panzk/crates/panzk-zkvm/artifacts/sem_vm/verifier"
        self.assertTrue(approved("panzk/verifier", "panzk/lean", target, args, "panzk/recorded-shapes"))
        self.assertFalse(approved("panzk/verifier", "panzk/lean", target.replace("small", "../other"), args, "panzk/recorded-shapes"))

    def test_pool_emission_selects_the_publisher_cargo(self):
        import emit_cache as E
        import integrator as I
        from unittest.mock import patch
        host = self.write("nightly", '#!/bin/sh\necho "$RUSTC $*"\n')
        host.chmod(0o755)
        self.write(".cargo/bin/cargo", '#!/bin/sh\necho "rustup $*"\n').chmod(0o755)
        with patch.dict(os.environ, HOME=str(self.root)), patch.object(E, "ROOT", self.root), \
                patch.object(I, "uniting", return_value=(str(host), " -Zfeature-unification", "/pinned")):
            (self.root / "stage").mkdir()
            E.pool_cargo(self.root / "stage")
            def run(*args):
                return subprocess.check_output(["cargo", *args], cwd=self.root, text=True).strip()
            self.assertEqual(run("-vV"), "/pinned -Zfeature-unification -vV")
            self.assertEqual(run("run", "--locked"), "/pinned -Zfeature-unification run --locked")
            self.assertEqual(run("+solana", "build"), "rustup +solana build")
            self.assertEqual(run("run", "--manifest-path", "a"), "rustup run --manifest-path a")

    def test_sbf_rebuild_uses_the_local_root(self):
        from emit_cache import read_record
        name = "dregg/voice-cell-rs-sbf"
        crate = "dreggference/crates/voice-cell-rs"
        dest = "dreggference/crates/voice-cell-rs/artifacts/voice_cell_rs.so"
        self.write(f"{crate}/Cargo.toml", '[package]\nname="voice-cell-rs"\nversion="0.1.0"\n[workspace]\n')
        self.write("scripts/artifacts.tsv",
                   f'{name}\tcmd\t{crate}\tcargo-build-sbf\t--arch v3 -- --locked && cp '
                   '"${CARGO_TARGET_DIR:-target}/deploy/voice_cell_rs.so" '
                   f'@OUT@/{dest}\t{dest}\t2\t-\n')
        self.write("bin/cargo-build-sbf", '''#!/bin/sh
if [ "$1" = --version ]; then echo stub; exit; fi
mkdir -p "$CARGO_TARGET_DIR/deploy"
printf %s "$PWD" > "$CARGO_TARGET_DIR/deploy/voice_cell_rs.so"
''').chmod(0o755)
        self.env["PATH"] = str(self.root / "bin") + os.pathsep + self.env["PATH"]
        self.assertIn("1 ran", self.call(name))
        receipt = "target/emit-all/inputs.json"
        original = read_record(self.root / receipt)["jobs"][name]
        with tempfile.TemporaryDirectory() as second:
            self.root = shutil.copytree(self.root, Path(second) / "other")
            (self.root / dest).unlink()
            self.assertIn("1 restored", self.call(name))
            self.assertEqual((self.root / dest).read_text(), f'{original["sbf_root"]}/{crate}')
            (self.root / dest).unlink()
            (Path(self.env["EMIT_STORE"]) / original["key"]).unlink()
            self.assertIn("1 ran", self.call(name))
            local = read_record(self.root / receipt)["jobs"][name]
            self.assertNotEqual(local["key"], original["key"])
            self.assertEqual(local["sbf_root"], str(self.root.resolve()))
            self.assertEqual((self.root / dest).read_text(), str(self.root.resolve() / crate))
            self.assertFalse((Path(self.env["EMIT_STORE"]) / original["key"]).exists())

    def test_sbf_uses_its_own_compiler_without_changing_other_jobs(self):
        self.write("bin/cargo-build-sbf", '#!/bin/sh\nprintf %s "$CARGO_BUILD_RUSTC" > "$1"\n').chmod(0o755)
        self.env["PATH"] = str(self.root / "bin") + os.pathsep + self.env["PATH"]
        self.env["CARGO_BUILD_RUSTC"] = "/desk/host/rustc"
        self.write("scripts/artifacts.tsv",
                   "sample/sbf\tcmd\t.\tcargo-build-sbf\t@OUT@/sbf\tsbf\t1\t-\n"
                   'sample/host\tcmd\t.\tprintf %s "$CARGO_BUILD_RUSTC" >\t@OUT@/host\thost\t1\t-\n')
        self.call("sample")
        self.assertEqual((self.root / "sbf").read_text(), "rustc")
        self.assertEqual((self.root / "host").read_text(), "/desk/host/rustc")

    def test_generators_do_not_take_the_flags_of_the_caller(self):
        names = ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_TARGET", "CARGO_PROFILE_RELEASE_PANIC", "CARGO_TARGET_DIR")
        show = 'printf "%s|" ' + " ".join(f'"${name}"' for name in names)
        self.write("scripts/artifacts.tsv", f"sample/flags\tcmd\t.\t{show} >\t@OUT@/reader/read\treader/read\t1\t-\n")
        own = str(self.root / "target/wasm")
        self.env.update(RUSTFLAGS="-Zlocation-detail=none", CARGO_ENCODED_RUSTFLAGS="-Zlocation-detail=none",
                        CARGO_BUILD_TARGET="wasm32-unknown-unknown", CARGO_PROFILE_RELEASE_PANIC="immediate-abort", CARGO_TARGET_DIR=own)
        direct = ["cargo", "test", "-p", "reader"]
        seen = self.call("--guard-cargo", json.dumps(direct), "--", "bash", "-c", show)
        self.assertEqual((self.root / "reader/read").read_text(), f"||||{self.root.resolve() / 'target'}|")
        self.assertIn("|".join(self.env[name] for name in names) + "|", seen)

    def test_unknown_command_is_never_reused(self):
        self.write("scripts/artifacts.tsv", "custom/x\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n")
        for value in ["old", "new"]:
            self.write("input", value)
            self.assertIn("uncached custom/x", self.call("custom/x"))
            self.assertEqual((self.root / "reader/value").read_text(), value)
        self.assertFalse(list((self.root / "store").iterdir()))


if __name__ == "__main__":
    unittest.main()
