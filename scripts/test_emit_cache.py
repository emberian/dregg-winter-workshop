# SPDX-License-Identifier: AGPL-3.0-or-later
"""Focused emission probes. The end-to-end case compiles one tiny Lean executable
and one dependency-free Rust unit test, outside the workshop's workspaces."""
import json
import os
from pathlib import Path
import shutil
import subprocess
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
        for name in ("EMIT_MANIFEST", "EMIT_SOURCE_ROOT", "EMIT_WRAP"):
            self.env.pop(name, None)
        for name in ("emit-all", "emit_cache.py", "emit-bin/cargo", "check-artifacts"):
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
                                            "-c", "commit.gpgSign=false", *args], cwd=self.root, text=True).strip()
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
            I.publish_emission(self.root, new, loop, 1)
            self.assertEqual(verify(), 0)
            self.write("reader/value", "damage")
            self.assertNotEqual(verify(), 0)

    def test_unknown_command_is_never_reused(self):
        self.write("scripts/artifacts.tsv", "custom/x\tcmd\t.\tcat input >\t@OUT@/reader/value\treader/value\t1\t-\n")
        for value in ["old", "new"]:
            self.write("input", value)
            self.assertIn("uncached custom/x", self.call("custom/x"))
            self.assertEqual((self.root / "reader/value").read_text(), value)
        self.assertFalse(list((self.root / "store").iterdir()))


if __name__ == "__main__":
    unittest.main()
