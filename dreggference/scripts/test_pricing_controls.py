"""Small offline input, publication and transcript checks. No Cargo or live services."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
NOTES = ROOT / "docs/notes"
SCRIPTS = ROOT / "dreggference/scripts"
sys.path.insert(0, str(SCRIPTS))
import inference_budget


def module(name):
    spec = importlib.util.spec_from_file_location(name, NOTES / (name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Controls(unittest.TestCase):
    def test_warm_incomplete_and_complete(self):
        with tempfile.TemporaryDirectory() as tmp:
            prefix = Path(tmp) / "control"
            warm = prefix.with_name("control-warm.bin")
            warm.write_bytes(inference_budget.synthetic())
            command = [sys.executable, "-B", SCRIPTS / "inference_budget.py",
                       "--floors-only", "--warm", warm]
            for name in ("context", "upload", "query", "response"):
                path = prefix.with_name(f"control-{name}.bin")
                path.touch()
                bad = subprocess.run(command, text=True, capture_output=True, timeout=10)
                self.assertEqual(bad.returncode, 2)
                self.assertIn(path.name, bad.stderr)
                self.assertNotIn("Raw payload", bad.stdout)
                path.write_bytes(b"sample")
            good = subprocess.check_output(command, text=True, timeout=10)
            self.assertIn("All four exports", good)
            self.assertNotIn("One expanded dot", good)

    def test_atomic_publication(self):
        publish = module("product-provenance").publish
        items = (("rows.bin", b"rows"), ("packet.bin", b"packet"), ("map.bin", b"map"))
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp) / "published"
            real = Path.open

            def broken(path, *args, **kwargs):
                if path.name == "packet.bin":
                    raise OSError("simulated interruption")
                return real(path, *args, **kwargs)

            with patch.object(Path, "open", broken), self.assertRaises(OSError):
                publish(dst, items)
            self.assertFalse(dst.exists())
            publish(dst, items)
            with self.assertRaises(FileExistsError):
                publish(dst, items)
            self.assertEqual({p.name: p.read_bytes() for p in dst.iterdir()}, dict(items))
            existing = Path(tmp) / "existing"
            existing.mkdir()
            with self.assertRaises(FileExistsError):
                publish(existing, items)

    def test_simulator_rejects_misleading_answers(self):
        sim = module("live-image-cut")
        checks = [("tell", "it = ()", "it = ()  : unit"),
                  ("ask", "it = True", "it = True  : bool"),
                  ("let f2", "f2 = <Ctl ", "f2 = <Ctl 42.21/17>  : ref Ctl"),
                  ("let cut", "cut = ", "cut = 153  : int"),
                  ("ask", sim.DELIVERY, "it = 1  : int\n" + sim.DELIVERY),
                  (":sound", "vat 0: typed", "  vat 0: typed\n  vat 0.34: typed")]
        for cmd, expect, valid in checks:
            self.assertTrue(sim.accepts(cmd, expect, valid))
            for wrong in ("refused: " + valid, valid + "\nerror", valid + " extra"):
                self.assertFalse(sim.accepts(cmd, expect, wrong))
        with patch.object(sim, "session", return_value=[("tell x", "it = ()")]), \
             patch.object(sim.subprocess, "run", return_value=subprocess.CompletedProcess(
                 [], 0, stdout="> tell x\nrefused: operation failed; it = ()\n")):
            with self.assertRaises(SystemExit):
                sim.run(Path("."), False, False)

    def test_missing_daemon_precedes_vite_startup(self):
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "docs/notes/provenance-retention.mjs"
            copy.parent.mkdir(parents=True)
            copy.write_bytes((NOTES / copy.name).read_bytes())
            result = subprocess.run(["node", copy], capture_output=True, text=True, timeout=5)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("ENOENT", result.stderr)
            self.assertIn("dreggfi-devnetd.rs", result.stderr)

    def test_dimension_rejected_before_allocation(self):
        # Exercise the Rust CLI independently of the expensive proof kernels.
        src = (SCRIPTS / "shared_openings.rs.in").read_text()
        main = src[src.index("fn main()"):src.index("// Isolated verifier-side arithmetic")]
        stubs = """
        enum SecurityTier { Everyday80, Standard128 }
        fn terminal_test() {}
        fn one_vs_many() {}
        fn compare(n: usize, s: usize, _: bool, _: SecurityTier) {
            println!("{} {}", n, s);
        }
        """
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            program = tmp / "check.rs"
            exe = tmp / "check"
            program.write_text(stubs + main)
            subprocess.run(["rustc", "--edition=2024", "-C", "codegen-units=1",
                            program, "-o", exe], check=True, timeout=30)
            for args in [[], ["7"], ["21"], ["64"], ["-1"], ["not-a-size"], ["14", "8"]]:
                bad = subprocess.run([exe, *args], capture_output=True, text=True, timeout=5)
                self.assertEqual(bad.returncode, 2)
                self.assertFalse(bad.stdout)
                self.assertIn("14..=20", bad.stderr)
            for n in ("14", "20"):
                good = subprocess.check_output([exe, n], text=True, timeout=5)
                self.assertEqual(good.splitlines(), [f"{n} {s}" for s in (0, 4, 6, 8, 6, 6)])


if __name__ == "__main__":
    unittest.main()
