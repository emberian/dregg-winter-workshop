"""Cold Run10 transport. Run from consensus/agave with frozen-cert built."""

import gzip
import io
import json
import sys
from pathlib import Path
from statistics import median
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "agave"))
from capture import PROGRAM_DATA, h, k
from verify import check, observe_credits

GROUPS = {"credit": ("credit",), "expire": ("expire", "second")}
CAP = 8 << 20
KEY = PROGRAM_DATA.hex()


def encode(doc):
    return gzip.compress(json.dumps(doc, separators=(",", ":")).encode(), mtime=0)


def decode(packet):
    with gzip.GzipFile(fileobj=io.BytesIO(packet)) as gz:
        raw = gz.read(CAP + 1)
    check(len(raw) <= CAP, "size")
    return json.loads(raw)


def references(doc):
    """Require a common data reference on both sides of every ProgramData row."""
    code = set()
    used = set()
    for name in GROUPS:
        rows = doc[name]["changes"]
        check(len(rows) <= 64, "row limit")
        check(sum(row["key"] == KEY for row in rows) == 1, "missing code row")
        for row in rows:
            for image in (row["old"], row["new"]):
                if row["key"] == KEY:
                    check(image is not None, "missing code side")
                    code.add(image["data_ref"])
                if image is not None:
                    check(
                        set(image) == {"lamports", "owner", "executable", "data_ref"},
                        "image",
                    )
                    used.add(image["data_ref"])
    check(len(code) == 1, "different ProgramData")
    check(used == doc["blobs"].keys(), "missing or unused blob")
    return code.pop()


def pack(archive):
    source = json.loads(gzip.decompress(archive))
    doc = {name: source[name] for name in (*GROUPS, "blobs")}
    for name in GROUPS:
        for label in ("terms", "pin", "payer", "payee", "record", "tier", "reobserved"):
            doc[name].pop(label, None)
    full = encode(doc)
    key = references(doc)
    # Keep the complete loader metadata and the original full-data digest.
    doc["blobs"][key] = doc["blobs"][key][:90]
    return full, encode(doc)


def receive(packet, pins, approved=None):
    """approved=None explicitly selects full transport. No policy from packet."""
    doc = restore(packet, pins, approved)
    records = {}
    for name, labels in GROUPS.items():
        requests = [pins["policy"][label] for label in labels]
        answers = observe_credits(pins["anchor"], requests, doc[name])
        for label, record in zip(labels, answers, strict=True):
            records[label] = record.hex()
    return records


def restore(packet, pins, approved):
    """Decode and reconstruct account images. No bank has been accepted yet."""
    doc = decode(packet)
    check(set(doc) == {*GROUPS, "blobs"}, "envelope")
    a = pins["anchor"]
    key = references(doc)
    if approved is not None:
        check(h(approved).hex() == a["elf"], "local ELF")
        check(len(doc["blobs"][key]) == 90, "metadata length")
        doc["blobs"][key] += approved.hex()
    for ref, hexdata in doc["blobs"].items():
        check(h(bytes.fromhex(hexdata)).hex() == ref, "blob digest")
    total = 0
    for name in GROUPS:
        w = doc[name]
        for row in w["changes"]:
            for image in (row["old"], row["new"]):
                if image is not None:
                    image["data"] = doc["blobs"][image.pop("data_ref")]
                    total += len(image["data"])
                    check(total <= 32 << 20, "expanded size")
    return doc


def test(approved):
    archive = Path("code-opening.json.gz").read_bytes()
    captured = json.loads(gzip.decompress(archive))
    pins = json.loads((HERE / "pins.json").read_text())
    full, compact = pack(archive)
    timings = {"full": [], "compact": []}
    for _ in range(7):
        for label, packet, elf in (
            ("full", full, None),
            ("compact", compact, approved),
        ):
            start = perf_counter()
            records = receive(packet, pins, elf)
            timings[label].append(1000 * (perf_counter() - start))
            for name, text in records.items():
                result = captured["results"]["fill" if name == "credit" else name]
                check(text == result["checkpoint"], "EVM input")
                check(
                    k(b"JSP2REV1/ACCOUNT/v1" + bytes.fromhex(text)).hex()
                    == result["root"],
                    "root",
                )
    print("original/full/compact bytes", len(archive), len(full), len(compact))
    print("median ms", {key: round(median(v), 2) for key, v in timings.items()})

    def refuse(doc, why, elf=approved):
        try:
            receive(encode(doc), pins, elf)
        except ValueError as e:
            check(str(e) == why, str(e))
            return
        raise AssertionError(why)

    doc = decode(compact)
    refuse(doc, "local ELF", approved[:-1] + bytes([approved[-1] ^ 1]))
    refuse(doc, "blob digest", None)
    refuse(dict(doc, anchor=pins["anchor"]), "envelope")
    ref = references(doc)
    doc["blobs"][ref] = "ff" + doc["blobs"][ref][2:]
    refuse(doc, "blob digest")
    # Even recomputing all references for the altered metadata cannot
    # change the independently certified bank.
    new = h(bytes.fromhex(doc["blobs"][ref]) + approved).hex()
    doc["blobs"][new] = doc["blobs"].pop(ref)
    for name in GROUPS:
        for row in doc[name]["changes"]:
            if row["key"] == KEY:
                for side in ("old", "new"):
                    row[side]["data_ref"] = new
    refuse(doc, "bank hash")
    doc = decode(compact)
    del doc["blobs"][ref]
    refuse(doc, "missing or unused blob")
    doc = decode(compact)
    rows = doc["credit"]["changes"]
    row = next(x for x in rows if x["key"] == KEY)
    row["old"]["lamports"] -= 1
    refuse(doc, "bank hash")
    row["old"] = None
    refuse(doc, "missing code side")
    rows.remove(row)
    refuse(doc, "missing code row")
    print("controls passed")


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["pack", archive, out]:
            Path(out).write_bytes(pack(Path(archive).read_bytes())[1])
        case ["receive", packet, pins, elf]:
            print(
                json.dumps(
                    receive(
                        Path(packet).read_bytes(),
                        json.loads(Path(pins).read_text()),
                        Path(elf).read_bytes(),
                    )
                )
            )
        case ["test", elf]:
            test(Path(elf).read_bytes())
        case _:
            raise SystemExit("pack ARCHIVE OUTPUT | receive PACKET PINS ELF | test ELF")
