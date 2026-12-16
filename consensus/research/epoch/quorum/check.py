"""Replay generated and separately captured Votor boundary controls."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def check(binary, work):
    fixture = (HERE / "fixture.json").read_bytes()
    if subprocess.check_output([binary, "generate"]) != fixture:
        raise ValueError("deterministic native fixture changed")
    doc = json.loads(fixture)
    cases = doc.pop("cases")
    authority, packet = work / "authority.json", work / "certificate.json"

    def expect(schedule, cert, expected, target=None, reason=""):
        authority.write_text(json.dumps(schedule))
        packet.write_text(json.dumps(cert))
        args = [binary, "verify", authority, packet]
        if target is not None:
            args.extend([str(target["slot"]), target["block"]])
        run = subprocess.run(args, capture_output=True, text=True)
        if run.returncode != expected or reason not in run.stderr:
            raise ValueError((cert.get("name"), expected, reason, run.returncode, run.stderr))

    # Diagnostic epoch and carrier hints have no authority.
    for c in cases:
        all_signed = c["bitmap"] == "00030007"
        if c["accepted"] != (all_signed or c["epoch"] == 1):
            raise ValueError("incorrect forced-table verdict")
        if c["target_accepted"] != (all_signed or c["slot"] == 63):
            raise ValueError("incorrect target epoch decision")
        expect(doc, c, int(not c["target_accepted"]), c)
        forced = dict(doc, tables=[doc["tables"][c["epoch"] - 1]] * 2)
        expect(forced, c, int(not c["accepted"]), c,
               "" if c["accepted"] else "Not enough stake 79")
    first, second = cases[0], cases[4]
    expect(doc, first, 1, second, "wrong requested slot or block")
    expect(doc, dict(first, block="ff" * 32), 1, first, "wrong requested slot or block")
    expect(doc, dict(first, block="ff" * 32), 1)
    expect(doc, dict(first, slot=62), 1)
    expect(dict(doc, version=doc["version"] ^ 1), first, 1)
    expect(dict(doc, tables=doc["tables"][:1]), second, 2)

    # Preserve the signature and switch named ranks after the tie break.
    tied = dict(doc, tables=[[60, 20, 20]])
    if not doc["keys"][2] < doc["keys"][1]:
        raise ValueError("wrong fixture tie order")
    expect(tied, first, 1, reason="verify signature failed")
    expect(tied, dict(first, bitmap="00030005"), 0, first)

    expect(dict(doc, vote_accounts=doc["vote_accounts"][::-1]), first, 2)
    expect(dict(doc, account_bound_pops=doc["account_bound_pops"][::-1]), first, 2)
    expect(dict(doc, keys=[doc["keys"][0]] * 3), first, 2)
    for bad in ([50, 30, 0], [2**64 - 1, 1, 1], [50, 30]):
        expect(dict(doc, tables=[bad]), first, 2)

    # A sole signer still controls the whole denominator at weight one.
    actual = json.loads((HERE.parent / "boundary.json").read_text())
    rows = [sample[epoch]["value"]["validators"][0]
            for epoch, sample in enumerate(actual["samples"][:3])]
    key = 0
    for c in rows[0]["blsPubkeyCompressed"]:
        key = key * 58 + "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".index(c)
    single = dict(version=actual["version"], slots_per_epoch=32, first_epoch=0,
                  keys=[key.to_bytes(48, "big").hex()], tables=[[r["stake"]] for r in rows])
    for slot in [31, 32, 63, 64]:
        cert = dict(actual["proofs"][str(slot)], slot=slot)
        expect(single, cert, 0, cert)
        expect(dict(single, tables=[[1]] * 3), cert, 0, cert)
        expect(dict(single, keys=[doc["keys"][0]]), cert, 2)

    print("Native quorum passed eight target and eight forced-table trials, "
          "request, signature, rank, enrollment and stake controls, four captured boundaries.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(temp))
