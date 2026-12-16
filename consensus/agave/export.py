"""Replay all accounts, comparing both native freezes and the same fork's shreds."""

import base64
import json
import re
import struct
import subprocess
import sys
from pathlib import Path

from rocksdict import AccessType, Options, Rdict

from capture import PROGRAM, Pubkey, dec, enc, h

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research/bank"))
from delta import Change, Edge, Image, Route, blake3, check, footer, update

FROZEN = r"bank frozen: (\d+) hash: (\w+) signature_count: (\d+) last_blockhash: (\w+).*?accounts_lt_hash checksum: (\w+)"
CLOCK = dec("SysvarC1ock11111111111111111111111111111111")
LOADER = dec("BPFLoaderUpgradeab1e11111111111111111111111")


def freezes(path):
    return {
        int(i): (dec(bank), int(n), dec(last), dec(checksum))
        for i, bank, n, last, checksum in re.findall(FROZEN, path.read_text())
    }


def accounts(path):
    out = {}
    for row in json.loads(path.read_text())["accounts"]:
        a = row["account"]
        key = dec(row["pubkey"])
        data = base64.b64decode(a["data"][0], validate=True)
        check(
            key not in out and len(data) == a["space"] and a["data"][1] == "base64",
            "account",
        )
        if a["lamports"]:
            out[key] = Image(a["lamports"], dec(a["owner"]), data, a["executable"])
    return out


def program_hash(state):
    prog = state[PROGRAM]
    check(
        prog.owner == LOADER
        and prog.executable
        and prog.data[:4] == struct.pack("<I", 2),
        "program",
    )
    address = bytes(
        Pubkey.find_program_address([PROGRAM], Pubkey.from_bytes(LOADER))[0]
    )
    check(prog.data[4:] == address, "ProgramData PDA")
    code = state[address]
    check(
        code.owner == LOADER
        and not code.executable
        and code.data[:45] == struct.pack("<IQB", 3, 0, 1) + bytes(32),
        "genesis ProgramData zero authority",
    )
    check(code.data[45:] == Path("program.so").read_bytes(), "ELF mismatch")
    return h(code.data[45:])


def open_footer(column, slot, block):
    raw = []
    for i in range(32768):
        data = column.get(struct.pack(">QQ", slot, i))
        if not data:
            break
        raw.append(data)
    n = len(raw)
    check(n >= 96 and n % 32 == 0, "FEC count")
    version = int.from_bytes(raw[0][77:79], "little")

    def shred(i):
        b = raw[i]
        size = int.from_bytes(b[86:88], "little")
        stop = 1203 if b[64] == 0x96 else 1139
        check(not any(b[size : stop - 152]), "padding")
        return [b[64:88].hex(), b[88:size].hex(), b[stop - 152 : stop].hex()]

    head = bytes.fromhex(shred(0)[1])
    proof = {
        "parent": [int.from_bytes(head[14:22], "little"), head[22:].hex()],
        "prefix": [
            footer.packet_root(slot, version, i, shred(i))[0][:20].hex()
            for i in range(0, n - 96, 32)
        ],
        "shreds": [shred(i) for i in [n - 65, n - 64, n - 33, n - 32, n - 1]],
    }
    bank, last, parent = footer.extract(slot, version, block, proof)
    return (
        bank,
        last,
        parent,
        {"footer": proof, "version": version, "block": block.hex()},
    )


def image(a):
    return (
        None
        if a is None
        else {
            "lamports": a.lamports,
            "owner": a.owner.hex(),
            "executable": a.executable,
            "data": a.data.hex(),
        }
    )


def export(d, *, upgrade_control=False):
    policy = json.loads((d / "policy.json").read_text())
    validator = d / "ledger/validator.log"
    live = freezes(validator)
    ids = {
        int(i): dec(b)
        for i, b in re.findall(
            r"Finalized Block \{ slot: (\d+), block_id: BlockId\((\w+)\)",
            validator.read_text(),
        )
    }
    path = str(d / "ledger/rocksdb")
    opt = Options(raw_mode=True)
    db = Rdict(
        path,
        opt,
        {s: opt for s in Rdict.list_cf(path, opt)},
        access_type=AccessType.read_only(),
    )
    col = db.get_column_family("data_shred")

    def ledger(field):
        return subprocess.check_output(
            ["agave-ledger-tool", "-l", d / "ledger", field], text=True
        ).strip()

    genesis = dec(ledger("genesis-hash")).hex()
    version = int(ledger("shred-version"))
    ranks = json.loads((d / "ranks.json").read_text())
    [validator_rank] = ranks["validators"]
    check(
        ranks["epoch"] == validator_rank["rank"] == 0
        and ranks["totalStake"] == validator_rank["stake"],
        "local ranks",
    )
    key = dec(validator_rank["blsPubkeyCompressed"])
    anchor = {
        "genesis": genesis,
        "version": version,
        "key": key.hex(),
        "stake": ranks["totalStake"],
        "elf": h(Path("program.so").read_bytes()).hex(),
        "program": PROGRAM.hex(),
    }
    if upgrade_control:
        start = policy["upgrade"]
        policy = {"after": policy["after"]}
        end = policy["after"]["slot"]
    else:
        start = policy["rollback"] - 1
        end = policy["expire"]["slot"]
    previous = prev_inner = prev_raw = None
    for slot in range(start, end + 1):
        bank, n, last, checksum = live[slot]
        check(freezes(d / f"{slot}.log")[slot] == live[slot], "replay freeze")
        fb, fl, parent, proof = open_footer(col, slot, ids[slot])
        check((fb, fl, parent) == (bank, last, (slot - 1, ids[slot - 1])), "fork")
        state = accounts(d / f"{slot}.json")
        if upgrade_control:
            # Diagnostic only. Never write an anchor or issue payment for this case.
            elf = h(state[state[PROGRAM].data[4:]].data[45:])
        else:
            elf = program_hash(state)
        check(key in state[dec(validator_rank["votePubkey"])].data, "registered key")
        check(proof["version"] == version, "shred version")
        raw = update(
            bytes(2048), [Change(key, None, state[key]) for key in sorted(state)]
        )
        inner = h(live[slot - 1][0] + struct.pack("<Q", n) + last)
        check(
            blake3(raw).digest() == checksum and h(inner + raw) == bank,
            "full-state bank",
        )
        print(slot, len(state), enc(bank), flush=True)
        if previous is not None:
            rows = [
                Change(key, previous.get(key), state.get(key))
                for key in sorted(previous.keys() | state.keys())
                if previous.get(key) != state.get(key)
            ]
            edge = Edge(prev_inner, prev_raw, n, rows)
            changed = edge.authenticate(bank, last)
            for name, case in policy.items():
                if (case if name == "rollback" else case["slot"]) != slot:
                    continue
                c = policy["fill"] if name == "rollback" else case
                route = Route(
                    bytes.fromhex(c["genesis"]),
                    PROGRAM,
                    c["tier"],
                    bytes.fromhex(c["terms"]),
                    bytes.fromhex(c["pin"]),
                )
                expected = bytes.fromhex(c["record"])
                if name == "rollback":
                    check(
                        expected[64:96] not in changed
                        and state[expected[64:96]].owner == bytes(32),
                        "rollback",
                    )
                else:
                    check(route.record(changed) == expected, "record")
                _, _, _, carrier = open_footer(col, slot + 1, ids[slot + 1])
                marker = bytes.fromhex(carrier["footer"]["shreds"][1][1])
                pos = 55 + marker[54]
                check(marker[pos] == 1, "missing successor certificate")
                aggregate = marker[pos + 1 :]
                check(
                    aggregate[:40] == struct.pack("<Q", slot) + ids[slot],
                    "certificate target",
                )
                end = 138 + int.from_bytes(aggregate[136:138], "little")
                check(aggregate[end] == 0, "requires fast certificate")
                proof["signature"] = aggregate[40:136].hex()
                proof["bitmap"] = aggregate[138:end].hex()
                changes = [
                    {"key": r.key.hex(), "old": image(r.old), "new": image(r.new)}
                    for r in rows
                ]
                out = dict(
                    c,
                    slot=slot,
                    program=PROGRAM.hex(),
                    elf=elf.hex(),
                    bank=bank.hex(),
                    last=last.hex(),
                    parent_inner=prev_inner.hex(),
                    parent_raw=prev_raw.hex(),
                    signatures=n,
                    changes=changes,
                    **proof,
                )
                if name == "rollback":
                    del out["record"]
                (d / f"{name}.json").write_text(json.dumps(out))
                print(
                    name,
                    len(rows),
                    [(enc(r.key)[:10], len(r.new.data) if r.new else 0) for r in rows],
                )
        previous, prev_inner, prev_raw = state, inner, raw
    if not upgrade_control:
        (d / "anchor.json").write_text(json.dumps(anchor))
    return anchor


if __name__ == "__main__":
    export(Path(sys.argv[1]))
