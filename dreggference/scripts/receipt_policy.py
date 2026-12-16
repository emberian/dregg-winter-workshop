# /// script
# requires-python = ">=3.10"
# dependencies = ["pycryptodome>=3.19"]
# ///
"""Reconstruct the public SDG1/SDG2 diamond example offline. No proof decision."""

import argparse
import json
from hashlib import sha256
from pathlib import Path
from struct import pack

from Crypto.Hash import TurboSHAKE256, keccak

ROOT = Path(__file__).resolve().parents[2]
CHUNK = 96 * 1024
# Full StepStmt key fields observed in the four issued SSP1 headers.
BOTH = bytes.fromhex(
    "17bbfcbafc658af56469576d7dbfab2cb93193b3e6f40491e329cf52bcf84dcd"
    "b91de6cec85b20bf3e9d2693cdfb7913a902"
)
SINGLE = bytes.fromhex(
    "9117662e8791f754fa3aa0cb2295851f99267a5a8fbe1c0cc3544e58ef935e57"
    "64081f6328e2abff57bc76d503399e2a3740"
)


def check(ok, what):
    if not ok:
        raise ValueError(what)


def words(*xs):
    return pack(f"<{len(xs)}Q", *xs)


def digest(data):
    return keccak.new(data=data, digest_bits=256).digest()


def pair(a, b):
    check(len(a) == len(b) == 32, "pair inputs")
    return TurboSHAKE256.new(domain=0x1F, data=a + b).read(32)


def account(i, history):
    def root():
        return pair(
            words(0x4452475041590001, payer, recipient, fees), words(17 + i, 19, 23, 29)
        )

    payer, recipient, fees = 1000, 0, 0
    initial = root()
    frontier = pair(initial, history)
    for j in range(4):
        x = 17 + 4 * i + j
        y = 23 if i % 2 == 0 and j % 2 else 0
        entry = int(y != 0)
        payer -= x + y + 1 + entry
        recipient += x + y
        fees += 1 + entry
        history = pair(frontier, words(entry, x, y, 2))
        frontier = pair(root(), history)
    return initial, frontier


def diamond():
    seed = words(70, 9, 3, 1)
    a0, a = account(0, seed)
    b0, b = account(1, a)
    c0, c = account(2, a)
    bc = pair(b, c)
    d0, d = account(3, bc)
    approval = pair(a0, seed) + b0 + c0 + d0 + d
    outputs = [a, pair(b0, a), b, pair(c0, a), c, bc, pair(d0, bc), d]
    return approval, outputs


def statement(approval, outputs):
    """Graph::prepare uses raw 50-byte key digests, no word alignment."""
    check(len(approval) == 160 and len(outputs) == 7 * 32, "public input widths")

    def literal(i):
        return words(0) + approval[i * 32 : (i + 1) * 32]

    def ref(i):
        return words(1, i)

    def seal(key, source):
        return words(0) + key + source + words(4)

    nodes = [
        seal(BOTH, literal(0)),
        words(1) + literal(1) + ref(0),
        seal(SINGLE, ref(1)),
        words(1) + literal(2) + ref(0),
        seal(BOTH, ref(3)),
        words(1) + ref(2) + ref(4),
        words(1) + literal(3) + ref(5),
        seal(SINGLE, ref(6)),
    ]
    values = outputs + approval[128:]
    return words(8) + b"".join(
        values[32 * i : 32 * (i + 1)] + n for i, n in enumerate(nodes)
    )


def framing(raw, packed):
    magic = b"SDG2" if packed else b"SDG1"
    check(raw[:8] == magic + bytes(4), "DAG tag")
    i = 232
    for _ in range(7 if packed else 13):
        n = int.from_bytes(raw[i : i + 8], "little")
        i += 8
        check(0 < n <= len(raw) - i and n % 8 == 0, "part length")
        start = i
        i += n
    check(i == len(raw), "trailing bytes")
    check(n >= 56 and raw[start : start + 8] == b"SPO2" + bytes(4), "opening")
    return start + 8


def manifest(raw):
    check(0 < len(raw) <= 8 * CHUNK, "delivery bound")
    hashes = b"".join(digest(raw[i : i + CHUNK]) for i in range(0, len(raw), CHUNK))
    return digest(len(raw).to_bytes(32, "big") + hashes.ljust(256, b"\0"))


def flip(raw, i):
    return raw[:i] + bytes([raw[i] ^ 1]) + raw[i + 1 :]


def run(args):
    book = (
        ROOT / "panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook"
    ).read_bytes()
    check(
        sha256(book).hexdigest()
        == "2c864c4e4889e096e65c0b8b06e808376d4d71158655d5cc881dd56c957ef91a",
        "book",
    )
    approval, outputs = diamond()
    header = b"".join(outputs[:-1])
    stmt = statement(approval, header)
    check(
        digest(stmt).hex()
        == "4a69b3ff696c09551a2a3267b02a9a915cefa2dc64c13502ca384129afcf4bf8",
        "public statement",
    )
    for i in range(160):
        check(statement(flip(approval, i), header) != stmt, "missing approval byte")
    for i in range(224):
        check(statement(approval, flip(header, i)) != stmt, "missing header byte")
    report = {
        "proofChecked": False,
        "approvalKeccak": digest(approval).hex(),
        "statementBytes": len(stmt),
        "statementKeccak": digest(stmt).hex(),
    }
    if args.pin:
        check(args.pin.read_bytes() == approval, "approval differs from requests")
        raw = args.dag.read_bytes()
        check(raw[8:232] == header, "different intermediate outputs")
        offset = framing(raw, args.packed)
        if args.packed:
            expected = {
                "bytes": 590304,
                "root": "971ad835fde687f246e6b332c0cc147fc26375df7b480da53c1271e1a970583b",
            }
        else:
            saved = json.loads((ROOT / "docs/notes/receipt-parts.json").read_text())
            [expected] = [r for r in saved if r["kind"] == "diamond"]
        check(
            len(raw) == expected["bytes"] and manifest(raw).hex() == expected["root"],
            "manifest",
        )
        changed = flip(raw, offset)
        check(
            framing(changed, args.packed) == offset
            and manifest(changed) != manifest(raw),
            "root mutation",
        )
        report.update(
            manifest=expected["root"],
            commitmentOffset=offset,
            commitmentChunk=offset // CHUNK,
        )
        for broken in (raw[:-8], raw + bytes(8), flip(raw, 7), flip(raw, 239)):
            try:
                framing(broken, args.packed)
            except ValueError:
                continue
            raise ValueError("framing control")
        if args.control:
            other = args.control.read_bytes()
            check(
                framing(other, args.packed) == offset and other[:232] == raw[:232],
                "different control header",
            )
            check(manifest(other) != manifest(raw), "identical control manifest")
            report["sameStatementControlManifest"] = manifest(other).hex()
    if args.leaves:
        for i, (path, key, index) in enumerate(
            zip(args.leaves, [BOTH, SINGLE, BOTH, SINGLE], [0, 2, 4, 7], strict=True)
        ):
            start = outputs[index - 1] if i else approval[:32]
            expected = (
                b"SSP1"
                + bytes(4)
                + key
                + start
                + outputs[index]
                + words(0, 64)
                + bytes(6)
            )
            with path.open("rb") as f:
                check(f.read(144) == expected, f"SSP1 header {i}")
        report["leafHeaders"] = 4
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dag", type=Path)
    parser.add_argument("--packed", action="store_true", help="expect the SDG2 diamond")
    parser.add_argument(
        "--control", type=Path, help="different proof for the same statement"
    )
    parser.add_argument("--pin", type=Path)
    parser.add_argument("--leaves", nargs=4, type=Path)
    args = parser.parse_args()
    if bool(args.dag) != bool(args.pin) or (
        (args.packed or args.control) and not args.dag
    ):
        parser.error("provide --dag and --pin together")
    run(args)
