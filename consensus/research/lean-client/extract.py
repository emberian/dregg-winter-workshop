"""Extract public Run10 data shreds from an already stopped local ledger."""

import gzip
import json
import re
import struct
import sys
from pathlib import Path

from rocksdict import AccessType, Options, Rdict

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "agave"))
from export import dec, freezes, open_footer


def extract(d, out):
    out.mkdir()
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
    a = json.loads((d / "anchor.json").read_text())
    [rank] = json.loads((d / "ranks.json").read_text())["validators"]
    bank, last, _, proof = open_footer(col, 9, ids[9])
    assert (bank, last) == freezes(live)[9][::2]
    from footer import packet_root

    proof = proof["footer"]
    index = (len(proof["prefix"]) + 2) * 32
    root, _ = packet_root(9, a["version"], index, proof["shreds"][3])
    pin = (
        struct.pack("<QH", 9, a["version"])
        + ids[9]
        + last
        + root
        + dec(rank["nodePubkey"])
        + bytes.fromhex(a["key"])
        + struct.pack("<Q", a["stake"])
    )
    (out / "prior.bin").write_bytes(pin)
    for slot in range(10, 14):
        data = bytearray()
        for i in range(4096):
            shred = col.get(struct.pack(">QQ", slot, i))
            if not shred:
                break
            assert len(shred) == 1203
            data.extend(shred)
        (out / f"{slot}.gz").write_bytes(gzip.compress(data, mtime=0))


if __name__ == "__main__":
    extract(Path(sys.argv[1]), Path(sys.argv[2]))
