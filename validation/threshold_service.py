"""Exercise settled terminal release, replay, inconsistent settlement and retry after rejected preflight."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def main(bin_dir):
    runner = bin_dir / "bonsai27b_full_layer0_3proc"
    daemon = bin_dir / "dark_custodiand"
    with tempfile.TemporaryDirectory(prefix="q5-service-", dir="/tmp") as tmp:
        root = Path(tmp)

        def put(name, obj):
            dest = root / name
            dest.write_text(json.dumps(obj))
            return str(dest)

        # Public known-answer keys for this fixture only. The body encrypts 1 with noise 7.
        # B_c = center(A*S + 2^18 + 7), with S the sum of the six co-held ternary components.
        q = 251 * 241 * 239 * 233 * 229
        mask = [(i * 27_347_833_721) % q - q // 2 for i in range(1, 2561)]
        body = -278_461_778_549
        pairs = {(0, 1): bytes([1])*32, (0, 2): bytes([2])*32, (1, 2): bytes([3])*32}
        keys = [put(f"keys-{i}", [list(pairs.get(tuple(sorted((i, j))), bytes(32)))
                                  for j in range(3)]) for i in range(3)]
        # Two rows and two weight columns. Each binary entry is (centered Y, lift Z).
        columns = [3, -2]
        raw = [body * weight for weight in columns] * 2
        y = [(v + q // 2) % q - q // 2 for v in raw]
        z = [(v - c) // q for v, c in zip(raw, y)]

        def binary_product(name, values):
            file = root / name
            file.write_bytes(b"Q5P1" + b"".join(struct.pack("<qi", v, w) for v, w in zip(values, z)))
            return str(file)

        good = binary_product("product", y)
        legacy = put("legacy", dict(y=y, z=z))
        bad = binary_product("invalid", [y[0] + 1, *y[1:]])
        for number, (nonce, products, success) in enumerate([
            (1, [good, legacy, good], True), (1, [good]*3, False),
            (2, [bad, good, good], False), (2, [good]*3, True),
            (3, [good]*3, False), (3, [good]*3, True)
        ]):
            sock = root / f"socket-{number}"
            sock.mkdir(mode=0o700)
            job = put("job", dict(job=[3]*32, key_id=[5]*32, nonce=[nonce]*32,
                      rows=2, k=1, n=2, delta_bits=18, m_bias=500000,
                      weights=columns, bc=[body]*2, a_pub=mask*2))
            base = ["--dir", str(sock), "--job", job]
            cmds = [[runner, "--threshold-client", *base]]
            for i in range(3):
                role_args = list(base)
                if number == 4 and i == 1:
                    # Identical output, different locally valid job statement.
                    conflicting = json.loads(Path(job).read_text())
                    conflicting["job"] = [9]*32
                    role_args[-1] = put("other-job", conflicting)
                cmds.append([runner if i == 1 else daemon, "--threshold-q5", "--custodian", str(i),
                             "--pair-keys", keys[i], "--state-dir", str(root / f"state-{i}"),
                             "--product", products[i], *role_args])
            processes = []
            try:
                for cmd in cmds:
                    processes.append(subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE))
                replies = [p.communicate(timeout=70) for p in processes]
                assert all((p.returncode == 0) == success for p in processes), replies
                if success:
                    assert json.loads(replies[0][0]) == columns * 2, replies
                elif number == 1:
                    assert all(b"SessionUnavailable" in err for _, err in replies[1:]), replies
                else:
                    assert b"SettledStatementMismatch" in replies[1][1], replies
                expected_rows = [2, 2, 2, 4, 4, 6][number]
                for i in range(3):
                    ledger, = (root / f"state-{i}").glob("*/q5-rows-*")
                    assert int.from_bytes(ledger.read_bytes(), "little") == expected_rows
                print(["settled release", "persisted replay rejection", "inconsistent settlement abort",
                       "same nonce succeeds after preflight rejection", "valid but conflicting statements rejected",
                       "same nonce succeeds after agreement rejection"][number])
            finally:
                for p in processes:
                    if p.poll() is None:
                        p.kill()
                    p.wait()


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
