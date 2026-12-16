"""Run10 recovery from the later certified bank and its recent bank hashes."""

import json
import struct
import sys
from pathlib import Path

from capture import Pubkey, dec
from verify import CLOCK, _credits, _open_bank, authenticate, check

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "research/deployment"))
import compact

SLOT_HASHES = dec("SysvarS1otHashes111111111111111111111111111")
SYSVAR = dec("Sysvar1111111111111111111111111111111111111")
OLD_FIELDS = {"slot", "parent_inner", "parent_raw", "signatures", "changes", "last"}


def lookup(image, current, wanted):
    check(
        image is not None
        and image.owner == SYSVAR
        and not image.executable
        and len(image.data) == 20488,
        "SlotHashes image",
    )
    (count,) = struct.unpack_from("<Q", image.data)
    check(0 < count <= 512, "SlotHashes size")
    prior = current
    found = None
    for i in range(count):
        slot, bank = struct.unpack_from("<Q32s", image.data, 8 + 40 * i)
        check(slot < prior, "SlotHashes order")
        prior = slot
        if slot == wanted:
            found = bank
    check(found is not None, "missing historical bank")
    return found


def recover(packet, pins):
    """No old block ID, footer or certificate. Older tick checked by bank hash."""
    a = pins["anchor"]
    new, old = packet["expire"], packet["credit"]
    check(set(old) == OLD_FIELDS, "historical shape")
    latest = authenticate(a, new)
    p = pins["policy"]
    expiries = _credits(a, [p["expire"], p["second"]], new, latest)
    check(0 < old["slot"] == p["credit"]["slot"] < new["slot"], "historical slot")
    bank = lookup(latest[1].get(SLOT_HASHES), new["slot"], old["slot"])
    # Read the recorded nanoseconds from the same bank as Clock. No
    # separate claim about the historical footer or its producer.
    earlier = _open_bank(old, bank, bytes.fromhex(old["last"]), None)
    feature = Pubkey.from_string("A1pengvuM6JEcyNuTnMqepBKhwHE3N6PmUrdATGawhJS")
    address = bytes(Pubkey.find_program_address([b"alpenclock"], feature)[0])
    nano = earlier[1].get(address)
    check(
        nano is not None
        and nano.owner == bytes(32)
        and not nano.executable
        and len(nano.data) == 8
        and int.from_bytes(nano.data, "little") // 10**9
        == int.from_bytes(earlier[1][CLOCK].data[32:], "little"),
        "historical clock",
    )
    (credit,) = _credits(a, [p["credit"]], old, earlier)
    return [credit, *expiries]


def run(approved):
    pins = json.loads((compact.HERE / "pins.json").read_text())
    _, packet = compact.pack((HERE / "code-opening.json.gz").read_bytes())
    expected = compact.receive(packet, pins, approved)
    wire = compact.decode(packet)
    wire["credit"] = {k: v for k, v in wire["credit"].items() if k in OLD_FIELDS}
    shorter = compact.encode(wire)
    restored = compact.restore(shorter, pins, approved)
    records = recover(restored, pins)
    check(
        [x.hex() for x in records]
        == [expected[k] for k in ("credit", "expire", "second")],
        "receipt mismatch",
    )
    print(
        "two certificates",
        len(packet),
        "one certificate",
        len(shorter),
        "records",
        list(map(len, records)),
    )
    old = restored["credit"]
    for change, reason in [
        ({"last": restored["expire"]["last"]}, "bank hash"),
        ({"parent_inner": restored["expire"]["parent_inner"]}, "bank hash"),
        ({"slot": 11}, "historical slot"),
        ({"bank": "00" * 32}, "historical shape"),
    ]:
        try:
            recover(dict(restored, credit=dict(old, **change)), pins)
        except ValueError as err:
            check(str(err) == reason, str(err))
        else:
            raise AssertionError(reason)
    for slot, reason in [(11, "bank hash"), (120, "historical slot")]:
        policy = dict(
            pins,
            policy=dict(
                pins["policy"], credit=dict(pins["policy"]["credit"], slot=slot)
            ),
        )
        try:
            recover(dict(restored, credit=dict(old, slot=slot)), policy)
        except ValueError as err:
            check(str(err) == reason, str(err))
        else:
            raise AssertionError(reason)
    print("six refusals passed")


if __name__ == "__main__":
    run(Path(sys.argv[1]).read_bytes())
