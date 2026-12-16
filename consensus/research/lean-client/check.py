"""Cross-check the independent Lean block reader with Run10's Agave openings."""

import gzip
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
AGAVE = HERE.parents[1] / "agave"
sys.path.insert(0, str(AGAVE))
from observe import open_edge
from verify import check, k, observe_credits


def read_chain(binary, anchor):
    src = HERE / "capture"
    pin = (src / "prior.bin").read_bytes()
    check(
        pin[138:186].hex() == anchor["key"]
        and pin[186:] == struct.pack("<Q", anchor["stake"])
        and pin[8:10] == struct.pack("<H", anchor["version"]),
        "rank policy",
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        prior = root / "prior.bin"
        prior.write_bytes(pin)
        for slot in range(10, 14):
            (root / f"{slot}.shreds").write_bytes(
                gzip.decompress((src / f"{slot}.gz").read_bytes())
            )

        def run():
            return subprocess.check_output(
                [binary], cwd=root, text=True, timeout=20
            ).splitlines()

        lines = run()
        check(len(lines) == 3, "incomplete chain")
        result = {}
        for expected, line in enumerate(lines, 10):
            slot, block, bank, last = line.split()
            check(
                int(slot) == expected
                and all(len(bytes.fromhex(x)) == 32 for x in (block, bank, last)),
                "bad handoff",
            )
            result[expected] = (block, bank, last)
        # Replace the trusted BLS key with a different valid workshop key.
        other = json.loads((AGAVE / "pins.json").read_text())["anchor"]
        for offset, replacement, refused in [
            (10, bytes(32), 10),
            (42, bytes(32), 10),
            (74, bytes(32), 10),
            (106, bytes(32), 10),
            (138, bytes.fromhex(other["key"]), 11),
        ]:
            prior.write_bytes(
                pin[:offset] + replacement + pin[offset + len(replacement) :]
            )
            check(run() == [f"rejected {refused}"], "changed prior accepted")
        prior.write_bytes(pin)
        carrier = root / "13.shreds"
        damaged = bytearray(carrier.read_bytes())
        damaged[100] ^= 1
        carrier.write_bytes(damaged)
        check(run() == ["rejected 13"], "damaged carrier or partial result")
        carrier.unlink()
        check(run() == ["rejected 13"], "missing carrier")
        return result


def main(binary):
    pins = json.loads((HERE.parent / "deployment/pins.json").read_text())
    tips = read_chain(binary, pins["anchor"])
    # Producer and agave-ledger-tool replay logs agree at the intermediate
    # creation slot. Only the following credit is used to recover its outcomes.
    check(
        tips[11][1:]
        == (
            "a89f745fa8b9bb7efed8a5f175f457af486116de29db1391916b47aa1f14b4e7",
            "541aa32da8d1f68aadfba136527c346596049621889f417518a3d1f1f358a5e4",
        ),
        "intermediate frozen bank",
    )
    source = json.loads(gzip.decompress((AGAVE / "code-opening.json.gz").read_bytes()))
    for names in [("credit",), ("expire", "second")]:
        requests = [pins["policy"][name] for name in names]
        edge = open_edge(source[names[0]], source["blobs"])
        check(
            tips[edge["slot"]] == (edge["block"], edge["bank"], edge["last"]),
            "Lean and Agave disagree",
        )
        records = observe_credits(pins["anchor"], requests, edge)
        for name, record in zip(names, records, strict=True):
            result = source["results"]["fill" if name == "credit" else name]
            check(
                record.hex() == result["checkpoint"]
                and k(b"JSP2REV1/ACCOUNT/v1" + record).hex() == result["root"],
                "EVM input",
            )
            print(name, edge["slot"], result["root"])
    print(
        "three certified tips, seven refusal controls and three settlement records passed"
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
