# /// script
# requires-python = ">=3.11"
# dependencies = ["blake3==1.0.12", "pycryptodome==4.8.0", "solders==0.29.0"]
# ///
"""Conditional changed-account model. No RPC, keys or chain operations.

PYTHONDONTWRITEBYTECODE=1 uv run --python 3.13 delta.py
The raw state fixtures are synthetic. The separate footer test uses archived
shreds under a pinned block ID. No claim that they describe the same bank.
"""
from dataclasses import dataclass, replace
import json
from pathlib import Path
import struct
import sys
from types import SimpleNamespace
import unittest

from blake3 import blake3
from Crypto.Hash import keccak
from solders.pubkey import Pubkey

import footer
from footer import check, h

VECTOR = struct.Struct("<1024H")
MAGIC = b"JSP2REV1"
ZERO = bytes(32)


def k(message):
    return keccak.new(digest_bits=256, data=message).digest()


def pda(program, *seeds):
    return bytes(Pubkey.find_program_address(list(seeds), Pubkey.from_bytes(program))[0])


@dataclass(frozen=True)
class Image:
    lamports: int
    owner: bytes
    data: bytes
    executable: bool = False

    def preimage(self, key):
        check(len(key) == len(self.owner) == 32 and type(self.executable) is bool, "fields")
        check(0 < self.lamports < 2**64, "zero is represented only by absence")
        return (struct.pack("<Q", self.lamports) + self.data + bytes([self.executable])
                + self.owner + key)


@dataclass(frozen=True)
class Change:
    key: bytes
    old: Image | None
    new: Image | None


def update(raw, rows):
    acc = list(VECTOR.unpack(raw))
    previous = b""
    for row in rows:
        check(row.key > previous, "keys must increase")
        previous = row.key
        check(row.old != row.new, "cancelled term")
        for sign, image in ((-1, row.old), (1, row.new)):
            if image is not None:
                buf = image.preimage(row.key)
                for i, word in enumerate(VECTOR.unpack(blake3(buf).digest(VECTOR.size))):
                    acc[i] = (acc[i] + sign * word) & 0xFFFF
    return VECTOR.pack(*acc)


@dataclass(frozen=True)
class Edge:
    parent_inner: bytes   # SHA256(grandparent bank hash || LE64(parent sigs) || parent last)
    parent_raw: bytes     # raw parent AccountsLtHash, not its checksum
    signatures: int
    rows: tuple[Change, ...]

    def authenticate(self, bank, last):
        # Both bank hashes must use the ordinary, no-hard-fork-suffix formula.
        check(len(self.parent_inner) == len(bank) == len(last) == 32, "digest size")
        check(len(self.rows) <= 1 << 16, "model row budget")
        parent = h(self.parent_inner + self.parent_raw)
        child = update(self.parent_raw, self.rows)
        check(h(h(parent + struct.pack("<Q", self.signatures) + last) + child) == bank,
              "bank hash")
        return {row.key: row.new for row in self.rows if row.new is not None}


@dataclass(frozen=True)
class Route:
    """Policy and independently approved packed EVM terms, fixed outside the witness."""
    genesis: bytes
    program: bytes
    tier: int
    terms: bytes
    pin: bytes

    def record(self, changed):
        check(len(self.genesis) == len(self.program) == 32 and self.tier in (1, 2), "policy")
        pool = pda(self.program, b"JSP2SOL1", self.genesis, bytes([self.tier]))
        scope = k(b"DRGPOOL5/SCOPE/v1" + self.program + self.genesis + pool)
        check(len(self.terms) == 376 and self.terms[32:64] == scope, "terms scope")
        intent = k(b"DRGXC/TERMS/v1" + self.terms)
        address = pda(self.program, MAGIC, intent)
        prefix = self.program + self.genesis + address
        check(k(prefix) == self.pin, "escrow pin")
        outcome = changed.get(address)
        check(outcome is not None and outcome.owner == self.program and not outcome.executable,
              "absent, wrong owner or executable")
        data = outcome.data
        check(len(data) == 101 and data[:40] == MAGIC + intent and data[49:81] != ZERO, "record")
        expiry = int.from_bytes(self.terms[288:296], "big")
        when = int.from_bytes(data[41:49], "big")
        check((data[40] == 1 and when <= expiry and data[81:] != bytes(20))
              or (data[40] == 2 and when > expiry and data[81:] == bytes(20)), "outcome")
        return prefix + data


def verify_order(slot, version, block_id, witness, edge, route):
    """The verifier supplies the accepted block and route, not the witness producer."""
    bank, last, _ = footer.extract(slot, version, block_id, witness)
    return route.record(edge.authenticate(bank, last))


def fixture(kind=1, when=23, touch=False):
    program, genesis = h(b"test deployment"), h(b"test network")
    pool = pda(program, b"JSP2SOL1", genesis, b"\1")
    scope = k(b"DRGPOOL5/SCOPE/v1" + program + genesis + pool)
    origin = k(b"DRGPOOL5/EVM/SCOPE/v1" + struct.pack(">Q", 31337) + h(b"vault")[-20:]
               + (123).to_bytes(32, "big"))
    bus = k(program + genesis + scope) + h(b"invoice")[:16]
    terms = (origin + scope + h(b"nf") + ZERO + (123).to_bytes(16, "big") + ZERO
             + (100).to_bytes(16, "big") + h(b"invoice") + bytes(12) + h(b"maker")[-20:]
             + h(b"note") + (23).to_bytes(8, "big") + bus + h(b"nonce"))
    intent = k(b"DRGXC/TERMS/v1" + terms)
    key = pda(program, MAGIC, intent)
    route = Route(genesis, program, 1, terms, k(program + genesis + key))
    payer = h(b"payer")
    payee = h(b"winner")[-20:] if kind == 1 else bytes(20)
    outcome = MAGIC + intent + struct.pack(">BQ", kind, when) + payer + payee
    result = Image(1_600_001, program, outcome)
    before = {payer: Image(4_000_000, ZERO, b""), h(b"unchanged"): Image(31, ZERO, b"")}
    if touch:
        before[key] = replace(result, lamports=result.lamports - 1)
    debit = 1 if touch else result.lamports
    after = {**before, key: result, payer: Image(4_000_000 - debit, ZERO, b"")}

    # Compute synthetic endpoints independently of delta ordering and subtraction.
    def total(state):
        vectors = [VECTOR.unpack(blake3(v.preimage(a)).digest(2048)) for a, v in state.items()]
        return VECTOR.pack(*(sum(col) % 65536 for col in zip(*vectors)))

    rows = tuple(Change(a, before.get(a), v) for a, v in sorted(after.items()) if before.get(a) != v)
    edge = Edge(h(bytes(72)), total(before), 1, rows)
    last = h(b"alpentick")
    parent = h(edge.parent_inner + total(before))
    bank = h(h(parent + (1).to_bytes(8, "little") + last) + total(after))
    return route, edge, bank, last, program + genesis + key + outcome


class BankTests(unittest.TestCase):
    def test_archived_footer(self):
        w = json.loads(footer.WITNESS.read_text())

        def open_witness():
            return footer.extract(footer.SLOT, footer.VERSION, footer.BLOCK, w)

        self.assertEqual(open_witness()[0].hex(),
                         "5a4ca2b36876faa97b904e3700da49a625feff293d056051f94a5a2849416620")
        route, edge, *_ = fixture()
        with self.assertRaisesRegex(ValueError, "bank hash"):
            verify_order(footer.SLOT, footer.VERSION, footer.BLOCK, w, edge, route)
        for part, i in [(w["shreds"][1], 1), (w["shreds"][0], 2), (w["parent"], 1),
                        (w["prefix"], 0), (w["shreds"][4], 0)]:
            saved = part[i]
            part[i] = saved[:-2] + f"{int(saved[-2:], 16) ^ 1:02x}"
            with self.assertRaises(ValueError):
                open_witness()
            part[i] = saved

    def test_agave_world_checksum(self):
        # lattice-hash/src/lt_hash.rs v4.5.0
        self.assertEqual(blake3(blake3(b"world!").digest(2048)).digest(),
                         bytes([171, 53, 185, 10, 179, 49, 48, 151, 87, 43, 141, 13, 43, 152, 121, 1,
                                144, 7, 120, 188, 115, 248, 214, 220, 229, 210, 175, 134, 215, 231, 18, 245]))

    def test_fill_expiry_and_later_top_up(self):
        # Exercise the actual local EVM adapter's pure tree builder without
        # starting Anvil, creating any keys or using the RPC-backed digest.
        sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "dreggference/scripts"))
        from reverse_origin import Origin

        for kind, when in [(1, 23), (2, 24)]:
            for touch in [False, True]:
                route, edge, bank, last, expected = fixture(kind, when, touch)
                record = route.record(edge.authenticate(bank, last))
                self.assertEqual(record, expected)
                self.assertEqual(len(record), 197)
                reader = SimpleNamespace(account=expected[:96], digest=k)
                self.assertEqual(Origin.bank_proof(reader, record, ()),
                                 (k(b"JSP2REV1/ACCOUNT/v1" + expected), 0, []))
        for args in [(1, 24), (2, 23)]:
            route, edge, bank, last, _ = fixture(*args)
            with self.assertRaisesRegex(ValueError, "outcome"):
                route.record(edge.authenticate(bank, last))

    def test_boundaries(self):
        route, edge, bank, last, record = fixture()
        a = record[64:96]
        image = edge.authenticate(bank, last)[a]
        for wrong in [replace(image, owner=ZERO), replace(image, executable=True),
                      replace(image, data=image.data+b"!"), replace(image, data=image.data[:-1]+b"!")]:
            rows = tuple(replace(r, new=wrong) if r.key == a else r for r in edge.rows)
            with self.assertRaisesRegex(ValueError, "bank hash"):
                replace(edge, rows=rows).authenticate(bank, last)
        for bad in [replace(edge, parent_inner=ZERO), replace(edge, parent_raw=bytes(2048)),
                    replace(edge, signatures=2), replace(edge, rows=edge.rows[:1])]:
            with self.assertRaisesRegex(ValueError, "bank hash"):
                bad.authenticate(bank, last)
        with self.assertRaisesRegex(ValueError, "bank hash"):
            edge.authenticate(bank, ZERO)
        with self.assertRaisesRegex(ValueError, "pin"):
            replace(route, pin=ZERO).record({a: image})
        with self.assertRaisesRegex(ValueError, "scope"):
            replace(route, genesis=ZERO).record({a: image})

    def test_spurious_change(self):
        route, edge, bank, last, record = fixture()
        a = record[64:96]
        image = edge.authenticate(bank, last)[a]
        for rows in [(Change(a, image, image),),
                     (Change(a, image, None), Change(a, None, image)),
                     (Change(a, None, replace(image, lamports=0)),)]:
            with self.assertRaisesRegex(ValueError, "cancelled|increase|zero"):
                update(edge.parent_raw, rows)
        with self.assertRaisesRegex(ValueError, "absent"):
            route.record({})


if __name__ == "__main__":
    unittest.main(verbosity=2)
