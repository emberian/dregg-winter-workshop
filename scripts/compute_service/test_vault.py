"""Local-only custody controls. No host keys, public services or model required."""
import hashlib
import os
from pathlib import Path
import shutil
import socket
import stat
import subprocess
import time
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import vault
else:
    import vault


def flip(data):
    return data[:-1] + bytes([data[-1] ^ 1])


class ColdVault(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.base = Path(scratch.name)
        self.store = self.base / "disk"
        self.head = self.base / "pins/active"
        self.head.parent.mkdir(mode=0o700)
        self.key = os.urandom(32)
        self.secret = os.urandom(41)
        if sys.platform != "linux":
            # The Mac exercises the codec and crash protocol only.
            override = patch.object(vault, "_scratch", side_effect=tempfile.TemporaryDirectory)
            override.start()
            self.addCleanup(override.stop)

    def open(self, *, create=False, key=None, head=None, store=None):
        reader, writer = os.pipe()
        try:
            os.write(writer, self.key if key is None else key)
        finally:
            os.close(writer)
        try:
            return vault.Vault(store or self.store, head or self.head, reader, create=create)
        finally:
            os.close(reader)

    def init(self):
        with self.open(create=True) as v:
            self.assertEqual(v.generation, 1)
            (v.path / "wallet").mkdir(mode=0o700)
            (v.path / "wallet/prf").write_bytes(self.secret)
            (v.path / "wallet/prf").chmod(0o600)
            # Empty directories carry the actual operator admission markers.
            (v.path / "dpw1-admitted").mkdir(mode=0o700)
            self.assertEqual(v.checkpoint(), 2)

    def test_cold_restore_and_nonpersistent_socket(self):
        self.init()
        with self.open() as v:
            if sys.platform == "linux":
                self.assertEqual(v.path.parent, Path("/dev/shm"))
            self.assertEqual((v.path / "wallet/prf").read_bytes(), self.secret)
            self.assertTrue((v.path / "dpw1-admitted").is_dir())
            self.assertEqual(stat.S_IMODE((v.path / "wallet/prf").stat().st_mode), 0o600)
            with socket.socket(socket.AF_UNIX) as endpoint:
                endpoint.bind(str(v.path / "ipc"))
                self.assertEqual(v.checkpoint(), 3)
            prior = v.path
        self.assertFalse(prior.exists())
        for file in [*self.store.iterdir(), self.head]:
            data = file.read_bytes()
            for private in (b"dpw1-admitted", b"wallet/prf", self.secret, self.key):
                self.assertNotIn(private, data)
        with self.open() as v:
            self.assertFalse((v.path / "ipc").exists())
            self.assertEqual(v.generation, 3)
            self.assertEqual((v.path / "wallet/prf").read_bytes(), self.secret)
        with self.assertRaises(vault.VaultError):
            v.checkpoint()

    def test_wrong_master_and_invalid_fd_records(self):
        self.init()
        for key in (flip(self.key), self.key[:31], bytes(32)):
            with self.assertRaises(vault.VaultError), self.open(key=key):
                pass

    def test_rollback_even_after_both_slots_rotate(self):
        self.init()
        shutil.copytree(self.store, self.base / "past")
        old = self.head.read_bytes()
        with self.open() as v:
            v.checkpoint()
            v.checkpoint()
        with self.assertRaises(vault.VaultError), self.open(store=self.base / "past"):
            pass
        # A stored head without its corresponding snapshot is also unusable.
        self.head.write_bytes(old)
        with self.assertRaises(vault.VaultError), self.open():
            pass

    def test_recomputed_public_hash_is_not_authentication(self):
        self.init()
        file = self.store / "sealed-0"
        damaged = flip(file.read_bytes())
        file.write_bytes(damaged)
        self.head.write_bytes(vault._HEAD.pack(2, hashlib.sha256(damaged).digest()))
        with self.assertRaisesRegex(vault.VaultError, "authentication"), self.open():
            pass

    def test_never_falls_back_to_a_valid_older_snapshot(self):
        self.init()
        file = self.store / "sealed-0"
        data = file.read_bytes()
        for wrong in (flip(data), data[:-1], data + b"x"):
            file.write_bytes(wrong)
            with self.assertRaises(vault.VaultError), self.open():
                pass
        file.unlink()
        with self.assertRaises(OSError), self.open():
            pass

    def test_create_and_locks_do_not_clobber(self):
        self.init()
        with self.open() as v:
            for params in ({}, {"head": self.head.with_name("other")},
                           {"store": self.base / "other", "create": True}):
                with self.assertRaises(BlockingIOError), self.open(**params):
                    pass
            self.assertTrue(v.path.is_dir())
        with self.assertRaises(vault.VaultError), self.open(create=True):
            pass
        with self.assertRaises(vault.VaultError), self.open(head=self.store / "inside"):
            pass
        self.head.unlink()
        with self.assertRaises(OSError), self.open():
            pass
        with self.assertRaises(vault.VaultError), self.open(create=True):
            pass

    def test_cut_before_and_after_head_publication(self):
        self.init()
        write = vault._write
        for published in (False, True):
            def cut(path, data):
                if path != self.head or published:
                    write(path, data)
                if path == self.head:
                    raise OSError("lost commit reply")

            with self.assertRaisesRegex(OSError, "lost commit reply"), self.open() as v:
                (v.path / "wallet/prf").write_bytes(flip(self.secret))
                with patch.object(vault, "_write", cut):
                    v.checkpoint()
            with self.open() as v:
                self.assertEqual(v.generation, 3 if published else 2)
                self.assertEqual((v.path / "wallet/prf").read_bytes(),
                                 flip(self.secret) if published else self.secret)

    def test_nonquiescent_writer_refused(self):
        self.init()
        write = vault._write
        with self.open() as v:
            def race(path, data):
                write(path, data)
                (v.path / "wallet/prf").write_bytes(flip(self.secret))
            with patch.object(vault, "_write", race), self.assertRaises(vault.VaultError):
                v.checkpoint()
        with self.open() as v:
            self.assertEqual((v.path / "wallet/prf").read_bytes(), self.secret)

    @unittest.skipUnless(sys.platform == "linux" and "PRIVATE_PURCHASE" in os.environ,
                         "requires the Linux workshop private_purchase binary")
    def test_native_operator_reopens_with_identical_keys(self):
        exe = Path(os.environ["PRIVATE_PURCHASE"]).resolve(strict=True)
        env = {"DREGG_COMPACT_ORDER": "1", "RAYON_NUM_THREADS": "2"}

        def wallet(mode, worker, root):
            run = subprocess.run([exe, mode, worker, root], stdin=subprocess.DEVNULL,
                                 env=env, check=True, timeout=10, capture_output=True)
            self.assertEqual(run.stdout[:9], b"R1WAL001" + bytes([int(worker)]))
            return run.stdout

        def signer(root):
            sock = root / "43.sock"
            with tempfile.TemporaryFile(dir=root.parent) as pin:
                proc = subprocess.Popen(
                    [exe, "signer", "43", root / "signer", sock, "3"],
                    stdin=subprocess.DEVNULL, stdout=pin, stderr=subprocess.DEVNULL,
                    env=dict(env, DREGG_WALLET_ROSTER=str(self.base)))
                try:
                    deadline = time.monotonic() + 10
                    while os.fstat(pin.fileno()).st_size != 89:
                        self.assertIsNone(proc.poll())
                        self.assertLess(time.monotonic(), deadline)
                        time.sleep(.025)
                    pin.seek(0)
                    return pin.read()
                finally:
                    proc.terminate()
                    proc.wait(timeout=5)

        with self.open(create=True) as v:
            for worker in ("43", "45"):
                public = wallet("wallet-init", worker, v.path / worker)
                out = self.base / (worker + ".wallet")
                out.write_bytes(public)
                out.chmod(0o600)
            first_pin = signer(v.path)
            self.assertTrue((v.path / "43.sock").is_socket())
            secret = (v.path / "43/prf").read_bytes()
            master = (v.path / "signer/master").read_bytes()
            v.checkpoint()
        for path in self.store.iterdir():
            data = path.read_bytes()
            self.assertNotIn(secret, data)
            self.assertNotIn(master, data)
        with self.open() as v:
            self.assertFalse((v.path / "43.sock").exists())
            self.assertEqual(wallet("wallet-public", "43", v.path / "43"),
                             (self.base / "43.wallet").read_bytes())
            self.assertEqual(signer(v.path), first_pin)

    def test_path_and_file_boundaries(self):
        self.init()
        with self.open() as v:
            item = v.path / "outside"
            for create in (lambda: item.symlink_to(self.head),
                           lambda: os.link(v.path / "wallet/prf", item),
                           lambda: os.mkfifo(item, 0o600)):
                create()
                with self.assertRaises(vault.VaultError):
                    v.checkpoint()
                item.unlink()
            (v.path / "wallet/prf").chmod(0o644)
            with self.assertRaises(vault.VaultError):
                v.checkpoint()
            for name in (b".", b"../outside", b"/tmp/name", b"nested//name"):
                with self.assertRaises(vault.VaultError):
                    vault._restore(v.path, vault._ENTRY.pack(0, len(name), 0) + name)
        self.store.chmod(0o755)
        with self.assertRaises(vault.VaultError), self.open():
            pass


if __name__ == "__main__":
    unittest.main()
