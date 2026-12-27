# SPDX-License-Identifier: AGPL-3.0-or-later
"""Run python3 -B scripts/test_lockcheck.py in a clone containing the controls."""
from pathlib import Path
import subprocess
import sys
import unittest

import lockcheck


class Locks(unittest.TestCase):
    def test_requirements(self):
        for req, good, bad in [
            ("1.2.3", "1.9.0", "2.0.0"), ("=1.2.3", "1.2.3+build", "1.2.4"),
            ("0.2", "0.2.8", "0.3.0"), ("^0.0.2", "0.0.2", "0.0.3"),
            ("~3.5.0", "3.5.1", "3.6.0"), ("1.*", "1.2.3", "1.2.3-rc.1"),
            (">=2.7.0, <2.9", "2.8.7", "2.9.0"),
        ]:
            self.assertTrue(lockcheck.satisfies(good, req), req)
            self.assertFalse(lockcheck.satisfies(bad, req), req)

    def test_inherited_alias_and_optional_path(self):
        manifests = {
            ".": {"workspace": {"members": ["app"], "exclude": ["lib"], "package": {"version": "1.0.0"},
                                "dependencies": {"other": {"path": "lib", "package": "lib"}}}},
            "app": {"package": {"name": "app", "version": {"workspace": True}},
                    "target": {"cfg(unix)": {"build-dependencies": {
                        "other": {"workspace": True, "optional": True, "features": ["enabled"]}}}}},
            "lib": {"package": {"name": "lib", "version": "0.2.0"},
                    "features": {"enabled": ["dep:x"]}, "dev-dependencies": {"test": "1"},
                    "dependencies": {"x": {"version": "1", "optional": True}, "off": {"optional": True}}},
        }
        packages = [{"name": "app", "version": "1.0.0", "dependencies": ["lib"]},
                    {"name": "lib", "version": "0.2.0", "dependencies": ["x 1.2.0"]},
                    {"name": "x", "version": "1.2.0", "source": "registry+example"},
                    {"name": "x", "version": "2.0.0", "source": "registry+example"}]

        def findings():
            return "\n".join(lockcheck.check_lock(".", manifests, {"package": packages}, set()))

        self.assertEqual(findings(), "")
        packages[1]["dependencies"] = ["x 2.0.0"]
        self.assertIn("x requires 1", findings())
        packages[1]["dependencies"] = []
        self.assertIn("missing in lock: x", findings())
        packages[0]["version"] = "1.0.1"
        self.assertIn("expected one local 1.0.0", findings())

    def test_history(self):
        def run(rc, *args):
            result = subprocess.run([sys.executable, "-B", str(Path(lockcheck.__file__)), *args],
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertEqual(result.returncode, rc, result.stdout)
            return result.stdout

        self.assertRegex(run(1, "--root-only", "1f406d016"),
                         r"Cargo.lock: solana2-names .*missing in lock: dsig-mldsa")
        run(0, "--root-only", "8d3fa2d2c2")
        self.assertRegex(run(1, "8d3fa2d2c2"), r"bank/Cargo.lock: dsig-agg .*missing in lock: dregg-belt")
        self.assertIn("inherited", run(0, "--pre-push", "8d3fa2d2c2"))
        mixed = run(1, "--pre-push", "ff719a77ec")
        self.assertRegex(mixed, r"(?m)^panzk/research/bank/Cargo.lock: dsig-agg .*missing in lock: dsig-solana-wire")
        self.assertRegex(mixed, r"inherited .*bank/Cargo.lock: dsig-agg .*missing in lock: dregg-belt")
        self.assertIn("39 active locks, 0 findings", run(0, "b219e8b045"))


if __name__ == "__main__":
    unittest.main()
