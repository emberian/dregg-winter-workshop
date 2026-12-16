"""Convert stopped Agave Run10 public shreds to Lean Client's offline block format."""

import json
import re
import struct
import sys
from pathlib import Path

from rocksdict import AccessType, Options, Rdict

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "agave"))
from export import dec, freezes, open_footer
from footer import packet_root


def spool(d, out, start=3, stop=13):
    out.mkdir(exist_ok=True)
    path = str(d / "ledger/rocksdb")
    opt = Options(raw_mode=True)
    db = Rdict(
        path,
        opt,
        {s: opt for s in Rdict.list_cf(path, opt)},
        access_type=AccessType.read_only(),
    )
    col = db.get_column_family("data_shred")
    live = d / "ledger/validator.log"
    ids = {
        int(i): dec(b)
        for i, b in re.findall(
            r"Finalized Block \{ slot: (\d+), block_id: BlockId\((\w+)\)",
            live.read_text(),
        )
    }
    if (d / "ranks.json").exists():
        ranks = json.loads((d / "ranks.json").read_text())
    else:
        ranks = json.loads((d / "samples.json").read_text())["samples"][0][0]["value"]
    [rank] = ranks["validators"]
    root = None
    native = freezes(live)
    for slot in range(start, stop + 1):
        bank, last, parent, edge = open_footer(col, slot, ids[slot])
        if (bank, last) != native[slot][::2] or parent != (slot - 1, ids[slot - 1]):
            raise ValueError("different fork")
        proof = edge["footer"]
        count = (len(proof["prefix"]) + 3) * 32
        if slot > start:
            shreds = b"".join(col[struct.pack(">QQ", slot, i)] for i in range(count))
            (out / f"{slot}.block").write_bytes(
                b"LSBLOCK1"
                + dec(rank["nodePubkey"])
                + native[slot - 1][2]
                + root
                + shreds
            )
        root, _ = packet_root(slot, edge["version"], count - 32, proof["shreds"][3])


if __name__ == "__main__":
    spool(Path(sys.argv[1]), Path(sys.argv[2]), *map(int, sys.argv[3:]))
