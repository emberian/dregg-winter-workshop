"""Exercise settled terminal release, replay, inconsistent settlement and key retirement."""
import json
from pathlib import Path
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
        good = put("product", dict(y=[3 * body + q], z=[-1]))
        bad = put("invalid", dict(y=[3 * body + q + 1], z=[-1]))
        for number, (nonce, products, success) in enumerate([
            (1, [good]*3, True), (1, [good]*3, False),
            (2, [bad, good, good], False), (3, [good]*3, False)
        ]):
            sock = root / f"socket-{number}"
            sock.mkdir(mode=0o700)
            job = put("job", dict(job=[3]*32, key_id=[5]*32, nonce=[nonce]*32,
                      rows=1, k=1, n=1, delta_bits=18, m_bias=500000,
                      weights=[3], bc=[body], a_pub=mask))
            base = ["--dir", str(sock), "--job", job]
            cmds = [[runner, "--threshold-client", *base]]
            for i in range(3):
                cmds.append([runner if i == 1 else daemon, "--threshold-q5", "--custodian", str(i),
                             "--pair-keys", keys[i], "--state-dir", str(root / f"state-{i}"),
                             "--product", products[i], *base])
            processes = []
            try:
                for cmd in cmds:
                    processes.append(subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE))
                replies = [p.communicate(timeout=70) for p in processes]
                assert all((p.returncode == 0) == success for p in processes), replies
                if success:
                    assert json.loads(replies[0][0]) == [3], replies
                elif number in (1, 3):
                    assert all(b"SessionUnavailable" in err for _, err in replies[1:]), replies
                else:
                    assert b"SettledStatementMismatch" in replies[1][1], replies
                print(["settled release", "persisted replay rejection", "inconsistent settlement abort",
                       "retirement after restart"][number])
            finally:
                for p in processes:
                    if p.poll() is None:
                        p.kill()
                    p.wait()


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
