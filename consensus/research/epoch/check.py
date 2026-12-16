"""Single-rank Votor schedule experiment. Rank tables here are local test pins."""

import base64
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
AGAVE = HERE.parents[1] / "agave"
sys.path.insert(0, str(AGAVE))
from capture import dec
from export import AccessType, Options, Rdict, check, footer, freezes, open_footer

CERT = Path(os.environ.get("FROZEN_CERT", AGAVE / "target/debug/frozen-cert"))
BOUNDARIES = (31, 32, 63, 64)


def extract(d):
    doc = json.loads((d / "samples.json").read_text())
    live = d / "ledger/validator.log"
    ids = {
        int(i): dec(b)
        for i, b in re.findall(
            r"Finalized Block \{ slot: (\d+), block_id: BlockId\((\w+)\)",
            live.read_text(),
        )
    }
    replay = d / "replay.log"
    banks = freezes(replay)
    producer = freezes(live)
    doc["replayed_totals"] = dict(
        re.findall(
            r"new epoch stakes, epoch: (\d+), total_stake: (\d+)", replay.read_text()
        )
    )

    def stake_images(file):
        return [
            {"key": row["pubkey"], "data": row["account"]["data"][0]}
            for row in json.loads(file.read_text())["accounts"]
            if row["account"]["owner"] == "Stake11111111111111111111111111111111111111"
        ]

    doc["stake_images"] = {
        "31": stake_images(d / "31.json"),
        "66": stake_images(d / "accounts.json"),
    }
    doc["version"] = int(
        subprocess.check_output(
            ["agave-ledger-tool", "-l", d / "ledger", "shred-version"]
        )
    )
    path = str(d / "ledger/rocksdb")
    opt = Options(raw_mode=True)
    db = Rdict(
        path,
        opt,
        {s: opt for s in Rdict.list_cf(path, opt)},
        access_type=AccessType.read_only(),
    )
    col = db.get_column_family("data_shred")
    proofs = {}
    for slot in BOUNDARIES:
        bank, tick, _, p = open_footer(col, slot, ids[slot])
        check(
            banks[slot] == producer[slot]
            and (bank, tick) == (banks[slot][0], banks[slot][2]),
            "replay",
        )
        _, _, parent, carrier = open_footer(col, slot + 1, ids[slot + 1])
        check(parent == (slot, ids[slot]), "carrier parent")
        marker = bytes.fromhex(carrier["footer"]["shreds"][1][1])
        pos = 55 + marker[54]
        aggregate = marker[pos + 1 :]
        end = 138 + int.from_bytes(aggregate[136:138], "little")
        check(marker[pos] == 1 and aggregate[end] == 0, "fast")
        check(aggregate[:40] == struct.pack("<Q", slot) + ids[slot], "target")
        proofs[str(slot)] = dict(
            p,
            bank=bank.hex(),
            signature=aggregate[40:136].hex(),
            bitmap=aggregate[138:end].hex(),
        )
    return dict(doc, proofs=proofs)


def verify(doc):
    s = doc["schedule"]
    check(
        not s["warmup"]
        and s["firstNormalSlot"] == s["firstNormalEpoch"] == 0
        and s["slotsPerEpoch"] == s["leaderScheduleSlotOffset"] == 32,
        "schedule",
    )
    check(doc["confirmed_by"] < 32, "late delegation")
    pins = {}
    for e, sample in enumerate(doc["samples"]):
        for requested, reply in enumerate(sample):
            check(reply["context"]["slot"] // 32 == e, "query epoch")
            val = reply["value"]
            if requested > e + 1:
                check(val is None, "future table")
                continue
            check(
                val["epoch"] == requested and pins.setdefault(requested, val) == val,
                "snapshot",
            )
            [rank] = val["validators"]
            check(rank["rank"] == 0 and val["totalStake"] == rank["stake"], "one rank")
    old = pins[1]["totalStake"]
    new = pins[2]["totalStake"]
    check(new - old == 100 * 10**9 - 2282880, "delegated stake after rent")
    [v] = pins[2]["validators"]
    check(
        all(
            t["validators"][0]["blsPubkeyCompressed"] == v["blsPubkeyCompressed"]
            for t in pins.values()
        ),
        "expected single key",
    )

    def delegated(slot):
        total = 0
        rows = doc["stake_images"][str(slot)]
        check(len({r["key"] for r in rows}) == len(rows) == 2, "two stakes")
        for row in rows:
            data = base64.b64decode(row["data"], validate=True)
            check(
                len(data) == 200
                and data[:4] == struct.pack("<I", 2)
                and data[124:156] == dec(v["votePubkey"]),
                "delegated stake",
            )
            total += int.from_bytes(data[156:164], "little")
        return total

    check(delegated(31) == new and delegated(66) != new, "fixture reward timing")
    print("stake fields", delegated(31), delegated(66))
    for i in (2, 3):
        check(
            int(doc["replayed_totals"][str(i)]) == pins[i]["totalStake"],
            "replayed total",
        )
    print("weights", old, new)
    for slot in BOUNDARIES:
        p = doc["proofs"][str(slot)]
        rank = pins[slot // 32]["validators"][0]
        key = dec(rank["blsPubkeyCompressed"]).hex()
        check(doc["version"] == p["version"], "version")

        def accepts(weight, number, pk=key, p=p):
            return (
                subprocess.run(
                    [
                        CERT,
                        pk,
                        str(weight),
                        str(doc["version"]),
                        str(number),
                        p["block"],
                        p["signature"],
                        p["bitmap"],
                    ],
                    check=False,
                ).returncode
                == 0
            )

        check(accepts(rank["stake"], slot), "certificate")
        check(not accepts(rank["stake"], slot + 1), "slot swap")
        other = "ac556b7e9d1018e0c7b3ec8f6623433ee96633705e1419fd3fcaa12e397f562ebf90e988f7af644d5c6a1a58509d46a8"
        check(not accepts(rank["stake"], slot, other), "foreign run7 key")
        check(accepts(1, slot), "weight invariance")
        check(accepts(new if slot < 64 else old, slot), "same-key stale/future weight")
        bank, _, parent = footer.extract(
            slot, doc["version"], bytes.fromhex(p["block"]), p["footer"]
        )
        check(bank.hex() == p["bank"], "bank")
        if slot % 32 == 0:
            check(
                parent
                == (slot - 1, bytes.fromhex(doc["proofs"][str(slot - 1)]["block"])),
                "parent",
            )
        print(
            "slot",
            slot,
            "epoch",
            slot // 32,
            "stake",
            rank["stake"],
            "bank",
            bank.hex(),
        )


if __name__ == "__main__":
    if len(sys.argv) == 2:
        doc = extract(Path(sys.argv[1]))
        verify(doc)
        (Path(sys.argv[1]) / "boundary.json").write_text(
            json.dumps(doc, separators=(",", ":"))
        )
    else:
        verify(json.loads((HERE / "boundary.json").read_text()))
