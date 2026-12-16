"""Local counterexample to inferring code continuity from the credited marker."""

import base64
import json
import struct
import subprocess
import sys
from pathlib import Path

from reverse_origin import reverse_origin

from capture import BUDGET, PROGRAM, Pubkey, dec, enc, h, run, submit
from export import CLOCK, LOADER, accounts, check, export, program_hash
from verify import authenticate

BUFFER = h(b"local upgrade buffer")
RENT = dec("SysvarRent111111111111111111111111111111111")
DATA = bytes(Pubkey.find_program_address([PROGRAM], Pubkey.from_bytes(LOADER))[0])


def deployment(directory, payer):
    body = struct.pack("<IB", 1, 1) + payer + Path("replacement.so").read_bytes()
    buffer = directory / "buffer.json"
    account = {
        "data": [base64.b64encode(body).decode(), "base64"],
        "executable": False,
        "lamports": 10**10,
        "owner": enc(LOADER),
        "rentEpoch": 0,
        "space": len(body),
    }
    buffer.write_text(json.dumps({"pubkey": enc(BUFFER), "account": account}))
    return [
        "--upgradeable-program",
        enc(PROGRAM),
        "program.so",
        enc(payer),
        "--account",
        enc(BUFFER),
        str(buffer),
    ]


def replace(sk, payer):
    ix = (
        LOADER,
        [DATA, PROGRAM, BUFFER, payer, RENT, CLOCK, payer],
        struct.pack("<IB", 3, 1),
    )
    return submit(
        sk, [DATA, PROGRAM, BUFFER], [ix], readonly=[LOADER, RENT, CLOCK, BUDGET]
    )


def demonstrate(d):
    anchor = export(d, upgrade_control=True)
    witness = json.loads((d / "after.json").read_text())
    check(anchor["elf"] != witness["elf"], "different code")
    # Substituting an unauthenticated ELF label does not change the bank.
    # This explicit counterexample must never be an admission path.
    witness["elf"] = anchor["elf"]
    _, changed, _ = authenticate(anchor, witness)
    record = bytes.fromhex(witness["record"])
    check(changed[record[64:96]].data == record[96:], "unchanged marker")
    print("Certified credit alone still opens identical bytes after upgrade.")


if __name__ == "__main__":
    d = Path(sys.argv[1])
    with reverse_origin() as origin:
        run(d, origin, upgrade=True)
        p = json.loads((d / "policy.json").read_text())
        subprocess.run(
            ["bash", "replay.sh", d, str(p["upgrade"] - 1), str(p["after"]["slot"])],
            check=True,
        )
        before = accounts(d / f"{p['upgrade'] - 1}.json")
        after = accounts(d / f"{p['after']['slot']}.json")
        check(before[DATA].data[45:] == Path("program.so").read_bytes(), "original")
        check(
            after[DATA].data[45:].startswith(Path("replacement.so").read_bytes()),
            "replacement",
        )
        marker = origin.account[64:]
        check(
            before[marker].data == after[marker].data
            and after[marker].lamports == before[marker].lamports + 1,
            "credit",
        )
        try:
            program_hash(after)
        except ValueError as e:
            print("upgrade refused", e, p["upgrade"], p["after"]["slot"])
        else:
            raise AssertionError("intervening upgrade accepted")
        demonstrate(d)
        origin.check(1)
