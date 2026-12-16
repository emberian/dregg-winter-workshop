"""Cold verification for the workshop's captured slot-30 checkpoint.

The schedule verifier and checked client are receiver software. Never import
a sender's writable state directory, a proposed stake file, or replay logs.
"""
import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "bank"))
import footer

# Receiver fixture policy. The archive digest covers the complete manifest,
# including the initial voting tables, block ID, clock and account commitment.
SNAPSHOT = "snapshot-30-4und4C1Zjzxe1zNCEYS9yPkK4ikYebZ538TpG17Y7k1F.tar.zst"
SHA256 = "db1a2496b6c6981790aafc1fbc1b4fe61fe6094ea24fca7837cbf3fbb32236c6"
VERSION = 19904
TARGETS = range(30, 65)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def b58(raw):
    alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    x = int.from_bytes(raw, "big")
    result = ""
    while x:
        x, n = divmod(x, 58)
        result = alphabet[n] + result
    return "1" * (len(raw) - len(raw.lstrip(b"\0"))) + result


def enroll(raw):
    require(hashlib.sha256(raw).hexdigest() == SHA256, "wrong snapshot")


def prior_opening(edge):
    """Bind the last FEC root to the manifest's already trusted BlockId."""
    require(edge["version"] == VERSION, "wrong shred version")
    proof, block = edge["footer"], bytes.fromhex(edge["block"])
    bank, tick, _ = footer.extract(30, VERSION, block, proof)
    last = (len(proof["prefix"]) + 2) * 32
    root, _ = footer.packet_root(30, VERSION, last, proof["shreds"][3])
    return struct.pack("<H", VERSION) + root + block + bank + tick


def derive(rows, replay, scheduled):
    """Tie every certified row to its execution. All three inputs are local outputs."""
    require(len(rows) == len(TARGETS), "incomplete certified prefix")
    executed = re.findall(r"^slot (\d+): .*\n  bank hash  (\w+)\n  the block's \2  MATCH · signatures valid$",
                          replay, re.M)
    require([int(k) for k, _ in executed] == list(range(31, 66)), "incomplete bank replay")
    banks = {int(k): bank for k, bank in executed}
    banks[30] = re.search(r"^state +slot 30, bank hash (\w+)$", replay, re.M)[1]
    authorities, certs = {}, {}
    for slot, line in zip(TARGETS, rows):
        k, block, bank, epoch, key, weight, vote, node, sig, bitmap = line.split()
        require(int(k) == slot and int(epoch) == slot // 32, "wrong target or epoch")
        require(b58(bytes.fromhex(bank)) == banks[slot], "certified bank differs from replay")
        rank = (key, int(weight), vote, node)
        require(authorities.setdefault(int(epoch), rank) == rank, "changing rank within epoch")
        certs[slot] = dict(slot=slot, block=block, signature=sig, bitmap=bitmap)
    key, weight, vote, node = authorities[2]
    require(authorities[0] == authorities[1] and authorities[1][0] == key
            and authorities[1][2:] == (vote, node), "unexpected rotation in this fixture")
    require(len(scheduled) == 176 and scheduled[:16] == struct.pack("<QQ", 2, weight)
            and scheduled[16:80].hex() == vote + node
            and scheduled[80:88] == struct.pack("<Q", weight)
            and scheduled[96:144].hex() == key, "wrong scheduled table")
    return (dict(version=VERSION, slots_per_epoch=32, first_epoch=0, keys=[key],
                 tables=[[authorities[e][1]] for e in range(3)]), certs)


def native(root, verifier, authority, cert, expected, target=None):
    a, c = root / "schedule.json", root / "certificate.json"
    a.write_text(json.dumps(authority))
    c.write_text(json.dumps(cert))
    slot, block = target or (cert["slot"], cert["block"])
    result = subprocess.run([verifier, "verify", a, c, str(slot), block], capture_output=True, timeout=10)
    require(result.returncode == expected, f"unexpected native verdict {result.returncode} at {cert['slot']}")


def check(args):
    snapshot = args.snapshot.read_bytes()
    enroll(snapshot)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / SNAPSHOT).write_bytes(snapshot)
        (root / "prior").write_bytes(prior_opening(json.loads((HERE / "slot30.json").read_text())))
        blocks = root / "blocks"
        blocks.mkdir()
        for i in range(31, 66):
            name = f"{i}.block"
            with (args.blocks / name).open("rb") as src:
                data = src.read(200001)
            require(104 < len(data) <= 200000, "unexpected block size")
            (blocks / name).write_bytes(data)

        def run(*command):
            return subprocess.check_output(command, cwd=root, text=True, timeout=60)

        run(args.client, "snapshot", "--file", SNAPSHOT, "--accounts", "state", "--workers", "2")
        computed = root / "state/replay/stakes-2.bin"
        require(not computed.exists(), "future table existed before replay")
        replay = run(args.client, "replay", "--state", "state", "--blocks", "blocks",
                     "--count", "35", "--signatures", "1", "--require-match")
        scheduled = computed.read_bytes()
        rows = run(args.schedule).splitlines()
        authority, certs = derive(rows, replay, scheduled)
        for cert in certs.values():
            native(root, args.native, authority, cert, 0)

        # Fixture comparison only. Neither sampled ranks nor the target bank
        # from boundary.json enter the derivation or target selection above.
        proof = json.loads(args.boundary.read_text())["proofs"]
        for k in (31, 32, 63, 64):
            observed = proof[str(k)]
            require(observed["bank"] == rows[k-30].split()[2]
                    and all(observed[f] == certs[k][f] for f in ("block", "signature", "bitmap")),
                    "different captured boundary")

        if args.controls:
            controls(root, args, run, snapshot, rows, replay, scheduled, authority, certs)
        # Only the host emits the verified observation. Carrier 65 is not a certified tip.
        return dict(authority=authority, slot=64, block=certs[64]["block"],
                    bank=rows[-1].split()[2], targets=len(certs), controls=args.controls)


def controls(root, args, run, snapshot, rows, replay, scheduled, authority, certs):
    def refuses(why, fn):
        try:
            fn()
        except ValueError as e:
            require(str(e) == why, f"unexpected refusal: {e}")
        else:
            raise AssertionError(why)

    refuses("wrong snapshot", lambda: enroll(snapshot[:-1]))
    refuses("incomplete certified prefix", lambda: derive(rows[:-1], replay, scheduled))
    wrong = rows[-1].split()
    wrong[2] = "00" * 32
    refuses("certified bank differs from replay", lambda: derive(rows[:-1] + [" ".join(wrong)], replay, scheduled))
    native(root, args.native, authority, dict(certs[64], slot=63), 1)
    native(root, args.native, authority, certs[64], 1, (63, certs[63]["block"]))
    # Sole-voter signatures also pass under the stale weight. The trusted
    # producer of the table is necessary even after native verification.
    stale = dict(authority, tables=[authority["tables"][1]] * 3)
    native(root, args.native, stale, certs[64], 0)
    wrong = rows[-1].split()
    wrong[5] = str(stale["tables"][2][0])
    refuses("wrong scheduled table", lambda: derive(rows[:-1] + [" ".join(wrong)], replay, scheduled))

    def rejected(path, start, why):
        original = path.read_bytes()
        try:
            damaged = bytearray(original)
            damaged[start] ^= 1
            path.write_bytes(damaged)
            result = run(args.schedule).splitlines()
            require(len(result) == 1 and result[0].startswith(why), f"wrong failure: {result[:1]}")
        finally:
            path.write_bytes(original)

    rejected(root / "prior", 2, "bad envelope 31")
    rejected(root / "prior", 34, "different prior")
    rejected(root / "blocks/43.block", 200, "bad ancestry or certificate 43")
    rejected(root / "blocks/65.block", 200, "bad ancestry or certificate 65")
    rejected(root / "state/replay/stakes-2.bin", 0, "missing scheduled table")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["client", "schedule", "native", "snapshot", "blocks"]:
        parser.add_argument(name, type=lambda x: Path(x).resolve())
    parser.add_argument("--boundary", type=Path, default=Path(__file__).resolve().parents[1] / "boundary.json")
    parser.add_argument("--controls", action="store_true")
    print(json.dumps(check(parser.parse_args()), sort_keys=True))
