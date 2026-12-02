"""Settled Q5 threshold service: three custodian daemons on TCP and the owner client, as separate processes.

Each daemon gets its own Ed25519 identity, its two pair keys, a registered PTQ1_0 weight and its own
state directory. The checks: exact release against the cleartext X W, rejection of a tampered product
before a nonce or a row is spent, replay rejection and the row cap across daemon restarts, and (with
--fault-injection) abort on a custodian that deviates inside the rounding protocol.

    cargo build --release -p dark-pouw --bin dark_custodiand --bin bonsai27b_full_layer0_3proc \
        --example threshold_q5_fixture
    python3 validation/threshold_service.py target/release [--shape ROWS K N] [--fault-injection]

Pass --fault-injection only for binaries built with `--features fault-injection`.
"""
import argparse
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

ROW_CAP = 1 << 16
NONCE = slice(68, 100)  # job, key id, nonce follow the 4-byte magic


def write_private(path, data):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)


class Cluster:
    def __init__(self, root, name, bins, fixture):
        self.dir = root / name
        self.dir.mkdir(mode=0o700)
        self.daemon_bins = [bins / "dark_custodiand", bins / "bonsai27b_full_layer0_3proc", bins / "dark_custodiand"]
        self.client_bin = bins / "bonsai27b_full_layer0_3proc"
        self.daemons = []
        self.runs = 0

        def identity(role):
            path = self.dir / f"identity-{role}.json"
            key = subprocess.run([self.daemon_bins[0], "--threshold-identity", path], check=True, capture_output=True)
            assert path.stat().st_mode & 0o077 == 0
            return json.loads(key.stdout)

        keys = [identity(i) for i in range(3)]
        owner = identity("owner")
        ports = []
        for _ in range(3):
            with socket.socket() as s:
                s.bind(("127.0.0.1", 0))
                ports.append(s.getsockname()[1])
        peers = [f"tcp://127.0.0.1:{port}" for port in ports]
        pair_keys = json.loads((fixture / "pair_keys.json").read_text())
        for i in range(3):
            write_private(self.dir / f"custodian-{i}.json", json.dumps(dict(
                custodian=i, listen=peers[i], peers=peers, identity=str(self.dir / f"identity-{i}.json"),
                custodian_keys=keys, owner_key=owner, pair_keys=pair_keys[i],
                key_id=json.loads((fixture / "key_id.json").read_text()),
                weights=str(fixture / "weights.q5w"), state_dir=str(self.dir / f"state-{i}"))).encode())
        write_private(self.dir / "client.json", json.dumps(dict(
            custodians=peers, identity=str(self.dir / "identity-owner.json"), custodian_keys=keys)).encode())

    def start(self, extra=((), (), ())):
        assert not self.daemons
        for i in range(3):
            log = open(self.dir / f"custodian-{i}.err", "ab")
            p = subprocess.Popen([self.daemon_bins[i], "--threshold-q5", "--config", self.dir / f"custodian-{i}.json",
                                  *extra[i]], stdout=subprocess.PIPE, stderr=log)
            self.daemons.append(p)
            assert p.stdout.readline() == b"READY\n", (self.dir / f"custodian-{i}.err").read_text()

    def stop(self):
        for p in self.daemons:
            p.terminate()
            p.wait()
        self.daemons = []

    def decrypt(self, job, product):
        """Run the owner client. Returns the plaintext list, or the client's error text."""
        self.runs += 1
        out = self.dir / f"plaintext-{self.runs}.bin"
        run = subprocess.run([self.client_bin, "--threshold-client", "--config", self.dir / "client.json",
                              "--job", job, "--product", product, "--out", out], capture_output=True, timeout=900)
        if run.returncode != 0:
            assert not out.exists()
            return run.stderr.decode()
        data = out.read_bytes()
        assert data[:4] == b"Q5M1"
        rows, n = struct.unpack_from("<II", data, 4)
        return list(struct.unpack_from(f"<{rows * n}q", data, 12))

    def journal(self, i):
        key_dir, = (self.dir / f"state-{i}").iterdir()
        return key_dir

    def ledger(self, i):
        path, = self.journal(i).glob("q5-rows-*")
        return path

    def charged(self):
        return [int.from_bytes(self.ledger(i).read_bytes(), "little") for i in range(3)]

    def set_charged(self, values):
        for i, value in enumerate(values):
            self.ledger(i).write_bytes(value.to_bytes(8, "little"))

    def burned(self, nonce):
        return [(self.journal(i) / nonce.hex()).exists() for i in range(3)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bin_dir", type=Path)
    ap.add_argument("--shape", nargs=3, type=int, default=[6, 5120, 384], metavar=("ROWS", "K", "N"))
    ap.add_argument("--fault-injection", action="store_true")
    args = ap.parse_args()
    bins = args.bin_dir.resolve()
    rows, k, n = args.shape
    with tempfile.TemporaryDirectory(prefix="q5-service-", dir="/tmp") as tmp:
        root = Path(tmp)
        fixture = root / "fixture"
        fixture.mkdir()
        subprocess.run([bins / "examples" / "threshold_q5_fixture", fixture, str(rows), str(k), str(n)], check=True)
        expected = json.loads((fixture / "expected.json").read_text())
        assert len(expected) == rows * n and max(map(abs, expected)) > 1000
        job_bytes = (fixture / "job.q5j").read_bytes()
        product = fixture / "product.q5p"

        def job(tag):
            """The fixture job under nonce `tag`."""
            path = root / f"job-{tag}.q5j"
            data = bytearray(job_bytes)
            data[NONCE] = bytes([tag]) * 32
            path.write_bytes(data)
            return path

        cluster = Cluster(root, "main", bins, fixture)
        try:
            cluster.start()
            start = time.time()
            released = cluster.decrypt(job(1), product)
            assert released == expected, released if isinstance(released, str) else "plaintext differs from X W"
            print(f"exact release of {rows} x {n} outputs over K = {k} ({time.time() - start:.1f} s)")
            assert cluster.charged() == [rows] * 3

            # The miner's bytes are untrusted: a changed Y or Z entry is rejected with nothing spent.
            raw = bytearray(product.read_bytes())
            for offset, fmt in [(4, "<q"), (4 + 12 * (rows * n - 1) + 8, "<i")]:
                forged = bytearray(raw)
                struct.pack_into(fmt, forged, offset, struct.unpack_from(fmt, raw, offset)[0] + 1)
                (root / "forged.q5p").write_bytes(forged)
                assert "SettledStatementMismatch" in cluster.decrypt(job(2), root / "forged.q5p")
            (root / "short.q5p").write_bytes(raw[:-12])
            assert "does not match the job" in cluster.decrypt(job(2), root / "short.q5p")
            assert cluster.charged() == [rows] * 3 and not any(cluster.burned(bytes([2]) * 32))
            assert cluster.decrypt(job(2), product) == expected
            assert cluster.charged() == [2 * rows] * 3
            print("tampered product rejected before the nonce or a row is spent")

            assert "SessionUnavailable" in cluster.decrypt(job(1), product)
            cluster.stop()
            cluster.start()
            assert "SessionUnavailable" in cluster.decrypt(job(1), product)
            assert cluster.charged() == [2 * rows] * 3
            print("replay rejected across a daemon restart")

            cluster.stop()
            cluster.set_charged([ROW_CAP - rows + 1] * 3)
            cluster.start()
            assert "RowBudgetExhausted" in cluster.decrypt(job(3), product)
            cluster.set_charged([ROW_CAP - rows, ROW_CAP - rows, ROW_CAP - rows + 1])
            assert "RowBudgetExhausted" in cluster.decrypt(job(3), product)
            assert not any(cluster.burned(bytes([3]) * 32))
            cluster.set_charged([ROW_CAP - rows] * 3)
            assert cluster.decrypt(job(3), product) == expected
            assert cluster.charged() == [ROW_CAP] * 3
            cluster.stop()
            cluster.start()
            assert "RowBudgetExhausted" in cluster.decrypt(job(4), product)
            assert cluster.charged() == [ROW_CAP] * 3
            print("row cap enforced across a daemon restart")
        except AssertionError:
            for i in range(3):
                print(f"custodian {i}: {(cluster.dir / f'custodian-{i}.err').read_text().strip()}")
            raise
        finally:
            cluster.stop()

        if not args.fault_injection:
            refused = subprocess.run([bins / "dark_custodiand", "--threshold-q5", "--config", "/nonexistent",
                                      "--tamper", "hint:0:1"], capture_output=True)
            assert refused.returncode != 0 and b"fault-injection" in refused.stderr
            print("default daemon refuses diagnostic deviations")
            return
        for case, (corrupt, spec) in enumerate([(1, "hint:5:1"), (2, "m61:0:3"), (0, "beaver:1:9"), (1, "final:2:1")]):
            cluster = Cluster(root, f"corrupt-{case}", bins, fixture)
            try:
                cluster.start([("--tamper", spec) if i == corrupt else () for i in range(3)])
                error = cluster.decrypt(job(1), product)
                assert isinstance(error, str) and ("MacCheckFailed" in error or "SacrificeCheckFailed" in error), error
                # Rows are spent and the key stays locked after an abort inside the protocol.
                assert cluster.charged() == [rows] * 3
                assert all((cluster.journal(i) / "in-flight").exists() for i in range(3))
                assert "SessionUnavailable" in cluster.decrypt(job(2), product)
                print(f"custodian {corrupt} deviation {spec}: {error.strip().split(': ', 1)[-1]}")
            finally:
                cluster.stop()


if __name__ == "__main__":
    main()
