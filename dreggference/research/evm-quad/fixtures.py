"""Extract public statements and independent per-level test vectors."""
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[3]
pricing = runpy.run_path(str(ROOT / "docs/notes/evm-read-pricing.py"))
check, digest = pricing["check"], pricing["digest"]


def sample(name, index, cm, siblings, root, before, out):
    t, reads, vault, _, _ = pricing["price"](index, cm, siblings, root, before)
    slot, value, carry = pricing["insertion"](index, cm, before)
    after = before | {slot: value}
    _, commit = pricing["commit"](index + 1, after)
    # The independent oracle is the two vault traces, including the separate zero chain.
    path = carry + commit[::2][t:]
    check(len(path) == 16 and all(len(m) == 135 for m in path), "path size")
    public = (index.to_bytes(4, "big") + (index + 1).to_bytes(8, "big")
              + bytes([slot]) + cm + value + root + siblings)
    (out / (name + ".public")).write_bytes(public)
    consumer = [m for pair in zip(path, commit[1::2], strict=True) for m in pair]
    for suffix, rows in ((".path", path), (".literal", carry + commit + consumer)):
        (out / (name + suffix)).write_bytes(b"".join(m + digest(m) for m in rows))
    print(f"{name:10} index={index} reads={reads} vault={vault} slot={slot} root={root.hex()}")


def extract(out):
    out.mkdir(exist_ok=True, parents=True)
    for prefix in ("", "five-", "v3-", "v4-", "high-", "large-"):
        index, cm, siblings, root = pricing["fixture"](prefix)
        sample(prefix + "fill", index, cm, siblings, root, pricing["prefill"](index), out)
    # Exercise digit 2, a nonzero carry landing in child 2, and the 33-bit count.
    for index in (2, 11, 2**32 - 1):
        slots = {s: digest(bytes([s])) for s in range(30, 78)}
        siblings = b"".join(slots[30 + 3*l + k] for l in range(16)
                            for k in range(pricing["digit"](index, l)))
        slot, value, _ = pricing["insertion"](index, cm, slots)
        root, _ = pricing["commit"](index + 1, slots | {slot: value})
        sample("synthetic-" + str(index), index, cm, siblings, root, slots, out)


if __name__ == "__main__":
    extract(Path(sys.argv[1]))
