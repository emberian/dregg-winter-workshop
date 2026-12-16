#!/usr/bin/env python3
"""Audit the local earned_exit fixture's public effects without opening a wallet.

Supply --authority DIR with separately retained pin.bin (ledger pin, channel,
due LE64) and end.bin (terminal pin). A withdrawal record is required by
default. --allow-ledger-delta-only permits an older export without spend.bin.
Without independent pins and channel,
the supplied files establish internal consistency only. Proof bodies remain
opaque. This does not establish proof validity, decryption, finality, identity
of the withdrawn note or exclusivity across forks. Keep the directory private.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import struct
import sys


# dsig-solana-wire/src/wire.rs, max_proof_bytes_for_tier. The enclosing
# earned_exit process uses a looser 16 MiB transport ceiling per record.
PROOF_LIMIT = {1: 655_360, 2: 1_572_864}
FRAME_BYTES = 2136
# 26 claim words, VK and statements root, batch, tier, length-prefixed
# proof and two length-prefixed routing frames. A spend has five digests.
CLAIM_OVERHEAD = 26*8 + 2*32 + 2 + 1 + 4 + 2*(4 + FRAME_BYTES)
SPEND_OVERHEAD = 5*32


def check(ok, message):
    if not ok:
        raise ValueError(message)


def word(byte):
    return bytes([byte]) * 32


def u32(n):
    return struct.pack("<I", n)


def sha(data):
    return hashlib.sha256(data).digest()


# Keccak-256 (legacy 01 delimiter) and the Pool5 TurboSHAKE256 tree (1f).
# Both use the 136-byte rate. Only the latter uses the last twelve rounds.
RC = (
    1, 0x8082, 0x800000000000808A, 0x8000000080008000,
    0x808B, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8A, 0x88, 0x80008009, 0x8000000A,
    0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008,
)
ROT = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)


def rol(x, n):
    return ((x << n) | (x >> (64 - n))) & ((1 << 64) - 1)


def digest(data, tree=False):
    padded = bytearray(data)
    padded.append(31 if tree else 1)
    padded.extend(bytes(-len(padded) % 136))
    padded[-1] |= 128
    a = [0] * 25
    for block in struct.iter_unpack("<17Q", padded):
        for i, lane in enumerate(block):
            a[i] ^= lane
        for rc in RC[12 if tree else 0:]:
            c = [a[i] ^ a[i+5] ^ a[i+10] ^ a[i+15] ^ a[i+20] for i in range(5)]
            b = [0] * 25
            for x in range(5):
                d = c[x-1] ^ rol(c[(x+1) % 5], 1)
                for y in range(5):
                    i = x + 5*y
                    b[y + 5*((2*x + 3*y) % 5)] = rol(a[i] ^ d, ROT[i])
            for y in range(0, 25, 5):
                for x in range(5):
                    a[x+y] = b[x+y] ^ (~b[y+(x+1)%5] & b[y+(x+2)%5])
            a[0] ^= rc
    return struct.pack("<4Q", *a[:4])


def node(children):
    return digest(b"DRGPQN1" + b"".join(children), tree=True)


def history(leaves):
    """Yield root and ring commitment at each prefix including the empty tree."""
    zeros = [word(0)]
    for _ in range(12):
        zeros.append(node([zeros[-1]] * 4))
    recent, checkpoints = [zeros[12]], []
    levels = [[zeros[i]] * 4 for i in range(12)]
    root = zeros[12]
    for n in range(len(leaves) + 1):
        if n:
            idx, root = n - 1, leaves[n-1]
            for i, row in enumerate(levels):
                idx, slot = divmod(idx, 4)
                if slot == 0:
                    row[:] = [zeros[i]] * 4
                row[slot] = root
                root = node(row)
            if n < 208:
                recent.append(root)
            else:
                recent[n % 208] = root
            if n % 64 == 0:
                if len(checkpoints) < 64:
                    checkpoints.append(root)
                else:
                    checkpoints[(n//64 - 1) % 64] = root
        rings = u32(n % 208) + u32(len(recent)) + b"".join(recent)
        rings += u32(max(n//64 - 1, 0) % 64) + u32(len(checkpoints)) + b"".join(checkpoints)
        yield root, sha(b"DREGGFI/LEDGER/RINGS/v1" + rings)


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def take(self, n=32):
        end = self.pos + n
        check(end <= len(self.data), "truncated record")
        result, self.pos = self.data[self.pos:end], end
        return result

    def count(self, limit):
        n = int.from_bytes(self.take(4), "little")
        check(n <= limit, "record exceeds format limit")
        return n

    def ordered(self, limit, width):
        fields = {}
        last = None
        for _ in range(self.count(limit)):
            key = self.take()
            check(last is None or last < key, "duplicate or unordered ledger key")
            last = key
            fields[key] = self.take(width)
        return fields

    def finish(self):
        check(self.pos == len(self.data), "trailing record data")


def check_frame(raw, slot=None):
    prefix = b"" if slot is None else b"DRGJSM03" + bytes([0, slot])
    check(len(raw) == len(prefix)+2126 and raw.startswith(prefix+b"DRGDISC2")
          and raw[-516:-512] == u32(512), "wrong delivery framing")


def check_delivery(leaves, memos, refunds):
    i = 0
    while i < len(memos):
        if len(memos[i]) == 2126:
            check_frame(memos[i])
            i += 1
        else:
            check(i+1 < len(memos), "incomplete delivery pair")
            check_frame(memos[i], 0)
            check_frame(memos[i+1], 1)
            i += 2
    used_leaves, used_memos = set(), set()
    for raw in refunds.values():
        if raw == b"\xff"*8:
            continue
        leaf, memo = struct.unpack("<II", raw)
        check(leaf < len(leaves) and memo < len(memos), "refund position out of range")
        check(leaf not in used_leaves and memo not in used_memos, "duplicate refund position")
        if len(memos[memo]) != 2126:
            check(leaf > 0, "missing payment leaf")
            check_frame(memos[memo], 1)
        used_leaves.add(leaf)
        used_memos.add(memo)


def ledger(raw):
    r = Reader(raw)
    check(r.take(104) == b"DRGPLD01" + word(2) + word(1) + word(3), "unexpected pool")
    tip = r.take(), r.take()
    leaves = [r.take() for _ in range(r.count(8192))]
    spent = set(r.ordered(16384, 0))
    locks = set(r.ordered(len(leaves)//2, 0))
    check(word(0) not in spent | locks, "zero marker")
    # The Rust exporter iterates BTreeMap keys in byte order. Both
    # HashSet sections above use an explicit sorted serializer.
    assets = {k: int.from_bytes(v, "little") for k, v in r.ordered(1024, 8).items()}
    cap = min(2048, len(leaves))
    refunds = r.ordered(cap, 8)
    memos = [r.take(r.count(FRAME_BYTES)) for _ in range(r.count(cap))]
    r.finish()
    check(refunds.keys() <= spent and len(refunds) <= len(memos), "unbacked refund index")
    check_delivery(leaves, memos, refunds)
    return tip, leaves, spent, locks, assets, refunds, memos


def public_io(data):
    out = struct.pack("<H", len(data)//8)
    for i in range(0, len(data), 8):
        out += struct.pack("<H", i//8) + data[i:i+8]
    return out


def slab(proof, tier, statement):
    check(len(proof) <= PROOF_LIMIT[tier], "proof exceeds declared tier bound")
    io = public_io(statement)
    header = b"SLAB\x02" + bytes([tier, 14, 14, 0, 0]) + struct.pack("<H", len(io))
    off = {1: 44, 2: 60}[tier]
    check(proof.startswith(header) and proof[off:off+len(io)] == io and len(proof) > off+len(io),
          "D12 proof header or public words mismatch")
    return digest(b"\x01\x00" + digest(io))


def claim(raw, before, after, channel, tier):
    r = Reader(raw)
    stmt = r.take(208)
    nf, pay, refund = stmt[64:96], stmt[96:128], stmt[128:160]
    check(channel is None or channel == nf, "unexpected channel")
    check(len({pay, refund, word(0)}) == 3, "missing or repeated payment commitment")
    key, root = r.take(), r.take()
    # pool5_payword_d12_s16.wprg.gz encoded as a native VK (no extra rows).
    check(key.hex() == "bdccff1b0c29feb7aa792cda5f95b826f653efa9a1ec2ffd2566775ae5e4e579",
          "unexpected D12 PayWord key")
    check(r.take(3) == bytes([1, 0, tier]), "claim batch or tier mismatch")
    proof = r.take(r.count(PROOF_LIMIT[tier]))
    frames = [r.take(r.count(FRAME_BYTES)) for _ in range(2)]
    r.finish()
    for slot, frame in enumerate(frames):
        check_frame(frame, slot)
    memo = digest(b"DRGJS5/MEMO/v1" + u32(2) + b"".join(u32(len(f))+f for f in frames))
    scope = digest(b"DRGPOOL5/SCOPE/v1" + word(1) + word(2) + word(3))
    terms = struct.pack("<QQ", 500, 0)
    binding = digest(b"DRGPAYW/SETTLE/v1"+word(1)+word(3)+scope+terms+word(79)+word(80)+memo)
    check(stmt == before[0][0]+scope+nf+pay+refund+terms+binding, "claim terms or binding mismatch")
    check(root == slab(proof, tier, stmt), "claim statements root mismatch")
    _, leaves, spent, locks, assets, refunds, memos = before
    next_spent = consume(spent, [nf])
    pos = u32(len(leaves)+1) + u32(len(memos)+1)
    check(after[1:] == (leaves+[pay, refund], next_spent, locks, assets, refunds|{nf: pos}, memos+frames),
          "claim ledger delta mismatch")
    return scope, len(proof)


def consume(spent, markers):
    check(len(markers) == len(set(markers)) and word(0) not in markers, "invalid marker")
    check(spent.isdisjoint(markers), "replay")
    return spent.union(markers)


def exit_delta(before, after, scope, due, tier, raw):
    _, leaves, spent, locks, assets, refunds, memos = before
    new_markers = after[2] - spent
    outputs = after[1][len(leaves):]
    check(len(new_markers) == 2 and len(outputs) == 3, "expected two markers and three outputs")
    quote = word(9)
    check(assets.get(quote, 0) >= due, "insufficient quote")
    remaining = assets | {quote: assets[quote]-due}
    check(after[1:] == (leaves+outputs, consume(spent, new_markers), locks, remaining, refunds, memos),
          "withdrawal ledger delta mismatch")
    if raw is None:
        return None
    markers = [raw[:32], raw[32:64]]
    check(consume(spent, markers) == after[2] and raw[64:160] == b"".join(outputs),
          "spend record differs from withdrawal")
    binding = digest(b"DRGPOOL5/SPEND/v1"+word(1)+word(3)+word(81)+word(82)+bytes(33))
    stmt = before[0][0]+scope+raw[:160]+quote+struct.pack("<Q", due)+binding
    slab(raw[SPEND_OVERHEAD:], tier, stmt)
    return len(raw)-SPEND_OVERHEAD


def pin(data):
    return sha(b"DREGGFI/SOLANA-D12/LEDGER/v1"+data)


def audit(files, args):
    raw = [files[name] for name in ("ledger", "settled", "withdrawn")]
    pins = list(map(pin, raw))
    for expected, actual in zip((args.before_pin, args.settled_pin, args.terminal_pin), pins):
        check(expected is None or actual == expected, "checkpoint pin mismatch")
    initial, paid, final = map(ledger, raw)
    tier = {"Everyday80": 1, "Standard128": 2}[args.tier]
    scope, claim_size = claim(files["claim"], initial, paid, args.channel, tier)
    check(not args.require_spend or files["spend"] is not None, "missing spend.bin")
    spend_size = exit_delta(paid, final, scope, args.due, tier, files["spend"])
    # Earlier snapshots are exact prefixes, so one incremental tree suffices.
    targets = {len(s[1]): s[0] for s in (initial, paid, final)}
    for n, actual in enumerate(history(final[1])):
        if n in targets:
            check(actual == targets[n], "root or root history mismatch")
    snapshots = (initial, paid, final)
    return {
        "scope": "local D12 accounting only",
        "proof_bodies_verified": False,
        "tier": args.tier,
        "claim_proof_bytes": claim_size,
        "spend_proof_bytes": spend_size,
        "spend_public_io_checked": spend_size is not None,
        "channel_matched": args.channel is not None,
        "withdrawal_check": "ledger_delta_only" if spend_size is None else "spend_public_io_match",
        "vault_debit_quote": initial[4][word(9)] - final[4][word(9)],
        "vault_quote": [s[4][word(9)] for s in snapshots],
        "leaves": [len(s[1]) for s in snapshots],
        "spent": [len(s[2]) for s in snapshots],
        "memos": [len(s[6]) for s in snapshots],
        "history_pinned": args.before_pin is not None and args.terminal_pin is not None,
        "pins_matched": [label for label in ("before", "settled", "terminal")
                         if getattr(args, label+"_pin") is not None],
    }


def read_record(directory, name):
    limit = {
        "pin": 72, "end": 32,
        "claim": CLAIM_OVERHEAD + max(PROOF_LIMIT.values()),
        "spend": SPEND_OVERHEAD + max(PROOF_LIMIT.values()),
    }.get(name, 8 << 20)
    # Only the named immutable exports. Do not traverse the worker directory.
    try:
        fd = os.open(directory/(name+".bin"), os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except FileNotFoundError:
        if name == "spend":
            return None
        raise
    with os.fdopen(fd, "rb") as f:
        check(stat.S_ISREG(os.fstat(fd).st_mode), "expected regular export file")
        data = f.read(limit+1)
        check(len(data) <= limit, "oversized export")
        return data


def self_test(files, args):
    from copy import copy

    def rejects(test):
        try:
            test()
        except ValueError:
            return
        raise ValueError("negative control accepted")

    def corrupt(name, index):
        data = bytearray(files[name])
        data[index] ^= 1
        rejects(lambda: audit(files | {name: bytes(data)}, args))

    before, paid, final = (ledger(files[k]) for k in ("ledger", "settled", "withdrawn"))
    pinned = copy(args)
    pinned.before_pin, pinned.settled_pin, pinned.terminal_pin = (
        pin(files[k]) for k in ("ledger", "settled", "withdrawn"))
    pinned.channel = files["claim"][64:96]
    audit(files, pinned)
    pinned.channel = word(0)
    rejects(lambda: audit(files, pinned))
    pinned.channel = files["claim"][64:96]
    pinned.terminal_pin = pinned.before_pin
    rejects(lambda: audit(files, pinned))
    rejects(lambda: consume(paid[2], paid[2]-before[2]))
    rejects(lambda: consume(final[2], final[2]-paid[2]))
    rejects(lambda: audit(files | {"withdrawn": files["settled"]}, args))
    rejects(lambda: audit(files | {"withdrawn": files["withdrawn"]+b"!"}, args))
    corrupt("claim", 96)  # payment commitment
    corrupt("claim", -1)  # delivery frame
    corrupt("withdrawn", 136)  # ring commitment
    wrong = copy(args)
    wrong.tier = "Standard128" if args.tier == "Everyday80" else "Everyday80"
    rejects(lambda: audit(files, wrong))
    wrong = copy(args)
    wrong.due = 2 if args.due != 2 else 4
    rejects(lambda: audit(files, wrong))
    strict = copy(args)
    strict.require_spend = True
    rejects(lambda: audit(files | {"spend": None}, strict))
    legacy = copy(args)
    legacy.require_spend = False
    summary = audit(files | {"spend": None}, legacy)
    check(summary["withdrawal_check"] == "ledger_delta_only"
          and not summary["spend_public_io_checked"] and "earned_quote" not in summary,
          "mislabelled ledger delta")
    for a, b in ((2, 1), (1, 1)):
        keys = u32(2) + word(a) + bytes(8) + word(b) + bytes(8)
        rejects(lambda: Reader(keys).ordered(2, 8))
    if files["spend"] is not None:
        corrupt("spend", 0)  # marker
        corrupt("spend", 64)  # output commitment
        off = 44 if args.tier == "Everyday80" else 60
        corrupt("spend", 160+off+2+33*10+2)  # payout binding


def parse_word(s):
    if len(s) != 64 or any(c not in "0123456789abcdefABCDEF" for c in s):
        raise argparse.ArgumentTypeError("expected 64 hex digits")
    return bytes.fromhex(s)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    for name in ("before-pin", "settled-pin", "terminal-pin", "channel"):
        p.add_argument("--"+name, type=parse_word, metavar="HEX")
    p.add_argument("--authority", type=Path, help="directory containing separate pin.bin and end.bin")
    p.add_argument("--tier", choices=["Everyday80", "Standard128"], default="Everyday80")
    p.add_argument("--due", type=int, choices=[2, 4, 6, 8], help="expected quote, defaults to 4 without authority")
    records = p.add_mutually_exclusive_group()
    records.add_argument("--require-spend", action="store_true", default=True,
                         help="require spend.bin and compare its public inputs (default)")
    records.add_argument("--allow-ledger-delta-only", dest="require_spend", action="store_false",
                         help="allow missing spend.bin and report only the withdrawal ledger delta")
    p.add_argument("--self-test", action="store_true", help="check replay and altered copies in memory")
    args = p.parse_args()
    try:
        if args.authority is not None:
            check(not args.authority.samefile(args.directory), "keep authority separate from ledger exports")
            start = read_record(args.authority, "pin")
            end = read_record(args.authority, "end")
            check(len(start) == 72 and len(end) == 32, "wrong authority record lengths")
            due = int.from_bytes(start[64:], "little")
            check(due in (2, 4, 6, 8), "unexpected partial lease amount")
            for attr, trusted in (("before_pin", start[:32]), ("channel", start[32:64]),
                                  ("due", due), ("terminal_pin", end)):
                check(getattr(args, attr) in (None, trusted), "authority conflicts with supplied expectation")
                setattr(args, attr, trusted)
        if args.due is None:
            args.due = 4
        files = {k: read_record(args.directory, k)
                 for k in ("ledger", "claim", "settled", "withdrawn", "spend")}
        result = audit(files, args)
        if args.self_test:
            self_test(files, args)
            result["negative_controls"] = "passed"
        print(json.dumps(result, sort_keys=True))
    except (ValueError, OSError) as e:
        sys.exit(f"accounting check failed: {e}")


if __name__ == "__main__":
    main()
