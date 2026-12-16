# /// script
# requires-python = ">=3.10"
# dependencies = ["pycryptodome>=3.19", "solders"]
# ///
"""Offline byte checks on the saved Agave fill. See term-joins.md for scope."""

import gzip
import json
import sys
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

from Crypto.Hash import TurboSHAKE256, keccak
from solders.pubkey import Pubkey

ROOT = Path(__file__).resolve().parents[2]
FIX = ROOT / "panzk/research/bank/fixtures"
sys.path.insert(0, str(ROOT / "dreggference/scripts"))
import reverse_origin as legacy


def check(test, name):
    if not test:
        raise ValueError(name)


def k(b):
    return keccak.new(data=b, digest_bits=256).digest()


def h(b):
    return sha256(b).digest()


def le(n):
    return n.to_bytes(8, "little")


def pda(program, *seeds):
    return bytes(Pubkey.find_program_address(list(seeds), Pubkey.from_bytes(program))[0])


def intent(t):
    return k(b"DRGXC/TERMS/v1" + t)


def static_tuple(t):
    check(len(t) == 376, "terms width")
    # Map packed ranges to ABI body positions, leaving padding zero.
    abi = bytearray(448)
    for lo, hi, dst in [(0, 128, 0), (128, 176, 144), (176, 288, 208), (288, 344, 344), (344, 376, 416)]:
        abi[dst : dst + hi - lo] = t[lo:hi]
    return bytes(abi)


def escrow(t, wrapper):
    a = static_tuple(t)
    key = k(b"DRGXC/FILLKEY/v1" + intent(t) + t[32:64])
    return bytes(12) + wrapper + a[96:160] + a[320:352] + a[32:64] + key + a[256:288] + a[352:416]


def request(t, route, soon=7):
    """Synthetic zero-local-asset observation. The payload is a projection test only."""
    payload = b"JSP2REV1/terms-test/v1" + route + t[:296] + t[344:]
    parts = [
        b"DRG/POWERCALL/REQ/v1",
        le(soon),
        t[224:256],
        route[:32],
        h(b"observe"),
        payload,
        le(0),
        bytes(16),
        le(0),
        bytes(16),
        le(15),
        h(b"callback"),
    ]
    framed = b"".join(le(len(b)) + b for b in parts)
    digest = TurboSHAKE256.new(domain=0x28, data=framed).read(32)
    salt = bytes(range(32))  # public test vector
    schema = b"PWRCALL1"

    def ts(data):
        check(len(data) == 64, "port block")
        return TurboSHAKE256.new(domain=0x1F, data=data).read(32)

    first = ts(b"DRGLINK/BUS/v1\0\0" + schema + salt + le(6))
    low = ts(first + digest)
    mixed = bytes(x ^ y for x, y in zip(digest, salt, strict=True))
    return low + ts(b"ERGLINK/" + schema + mixed + low[:16])[:16]  # D xor 1 = E


def join(policy, edge):
    t = bytes.fromhex(policy["terms"])
    check(len(t) == 376 and t[224:236] == bytes(12), "packed maker")
    program, genesis = map(bytes.fromhex, (policy["program"], policy["genesis"]))
    tier = bytes([policy["tier"]])
    pool = pda(program, b"JSP2SOL1", genesis, tier)
    check(t[32:64] == k(b"DRGPOOL5/SCOPE/v1" + program + genesis + pool), "scope")
    marker = pda(program, b"JSP2REV1", intent(t))
    account = program + genesis + marker
    check(k(account).hex() == policy["pin"], "adapter pin")

    def data(key):
        [im] = [row["new"] for row in edge["changes"] if row["key"] == key.hex()]
        check(im["owner"] == program.hex() and not im["executable"], "owner")
        return bytes.fromhex(im["data"])

    outcome = data(marker)
    check(len(outcome) == 101 and outcome[:40] == b"JSP2REV1" + intent(t), "outcome")
    check((account + outcome).hex() == edge["record"], "record")
    check(outcome[49:81] != bytes(32), "payer")
    filled = outcome[40] == 1
    check(
        outcome[40] in (1, 2)
        and (outcome[41:49] <= t[288:296]) == filled
        and (outcome[81:] != bytes(20)) == filled,
        "branch",
    )
    check(filled and t[176:184] == bytes(8), "SOL width")
    amount = t[184:192][::-1]
    owner, salt, capsule = h(b"owner"), h(b"salt")[:24], h(b"capsule")
    leaf = k(b"DRGPN5K" + bytes(32) + t[176:192] + owner + bytes(32) + salt)
    invoice = b"DRGINV02" + tier + t[32:64] + amount + owner + salt + leaf + capsule
    check(leaf == t[256:288] and k(invoice) == t[192:224], "invoice")
    node, empty, frontier = leaf, bytes(32), b""
    for _ in range(16):
        frontier += node + bytes(64)
        node = k(b"DRGQN5K" + node + empty * 3)
        empty = k(b"DRGQN5K" + empty * 4)
    check(
        data(pool) == b"JSP2SOL1" + t[32:64] + tier + bytes(7) + le(1) + amount + frontier,
        "first pool append",
    )
    log = data(pda(program, b"JSP2LOG1", pool, le(0)))
    check(log == b"JSP2LOG1" + pool + node + le(0) + leaf + capsule, "log")
    return t, account + outcome


def prepare(t, route):
    """Exercise the real Python assembly with time, deployment and entropy stubbed."""

    class Offline(legacy.Origin):
        digest = staticmethod(k)
        scope, maker = t[:32], t[236:256]
        principal = int.from_bytes(t[128:144], "big")
        wrapper = b"W" * 20

        def timestamp(self):
            return 2**64 - 1

        def verify_route(self, *args):
            pass

        bridge = None

        def view(self, *args):
            return bytes(32)

    o = object.__new__(Offline)
    with patch.object(legacy, "token_bytes", side_effect=[t[64:96], t[344:]]):
        o.prepare(
            t[32:64],
            t[192:224],
            t[256:288],
            int.from_bytes(t[176:192], "big"),
            int.from_bytes(t[288:296], "big"),
            route[:32],
            route[32:64],
            lambda i: pda(route[:32], b"JSP2REV1", i),
        )
    check(o.abi == static_tuple(o.terms) and o.expected == escrow(o.terms, o.wrapper), "ABI")
    return o


def controls(t, record, tier):
    route = record[:64] + bytes([tier])
    a = prepare(t, route)
    check(a.terms == t and a.account == record[:96], "historical assembly")
    other = t[:-1] + bytes([t[-1] ^ 1])
    b = prepare(other, route)
    check(a.id != b.id and a.account != b.account and b.terms == other, "same bus, distinct orders")
    bus = request(t, route)
    # Frozen independently with AsyncPowercallRequest::request_port_commit48(7).
    check(
        bus.hex() == "c9b160450de07694ed66827a6a12e7965258d6ae6e24e25b0e86a3076c83ea58"
        "ba4535ffc9d21f159fa6da450ad62623",
        "Rust request vector",
    )
    check(
        bus != t[296:344] and request(other, route) != bus and request(t, route, 8) != bus,
        "request projection",
    )
    projected = t[:296] + bus + t[344:]
    check(request(projected, route) == bus and intent(projected) != a.id, "acyclic projection")
    for i in range(376):
        changed = bytearray(t)
        changed[i] ^= 1
        check((request(bytes(changed), route) == bus) == (296 <= i < 344), f"projection {i}")
        check(intent(changed) != a.id and static_tuple(changed) != a.abi, f"intent or ABI {i}")
    print("intent", a.id.hex(), "nonce variant", b.id.hex(), "same historical bus")
    print("test port", bus.hex(), "328 input bytes, 48 excluded, 376 ABI and intent checks")


if __name__ == "__main__":
    [policy] = json.loads((FIX / "fill.policy.json").read_text())["routes"]
    with gzip.open(FIX / "fill.json.gz") as f:
        terms, record = join(policy, json.load(f))
    controls(terms, record, policy["tier"])
