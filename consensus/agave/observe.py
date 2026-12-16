"""Two funded requests using just one archived bank. Run from consensus/agave."""

import gzip
import json
from pathlib import Path

from capture import h, k
from verify import check, observe_credits


def open_edge(edge, blobs):
    # Only feed evidence to the verifier. Ignore labels, results and policy.
    witness = {
        name: edge[name]
        for name in (
            "genesis",
            "program",
            "elf",
            "version",
            "slot",
            "block",
            "signature",
            "bitmap",
            "footer",
            "bank",
            "last",
            "parent_inner",
            "parent_raw",
            "signatures",
            "changes",
        )
    }
    for row in witness["changes"]:
        for image in (row["old"], row["new"]):
            if image is not None:
                digest = image.pop("data_ref")
                check(digest in blobs, "missing blob")
                data = bytes.fromhex(blobs[digest])
                check(h(data).hex() == digest, "archive blob")
                image["data"] = data.hex()
    return witness


def run():
    here = Path(__file__).resolve().parent
    policy = json.loads((here.parent / "research/deployment/pins.json").read_text())
    anchor = policy["anchor"]
    first, second = policy["policy"]["expire"], policy["policy"]["second"]
    archive = json.loads(gzip.decompress((here / "code-opening.json.gz").read_bytes()))
    edge = open_edge(archive["expire"], archive["blobs"])
    # Keep the application receipts only as independent comparison outputs.
    results = archive["results"]
    paid = open_edge(archive["credit"], archive["blobs"])
    del archive
    records = observe_credits(anchor, [second, first, second], edge)
    for name, record in zip(("second", "expire", "second"), records, strict=True):
        check(record.hex() == results[name]["checkpoint"], "wrong EVM input")
        check(
            k(b"JSP2REV1/ACCOUNT/v1" + record).hex() == results[name]["root"],
            "wrong leaf",
        )
    check(records[0] != records[1] and records[0] == records[2], "projection order")

    fill = policy["policy"]["credit"]
    check(
        observe_credits(anchor, [fill], paid)[0].hex() == results["fill"]["checkpoint"],
        "fill",
    )
    try:
        observe_credits(anchor, [dict(fill, outcome="expiry")], paid)
    except ValueError as error:
        check(str(error) == "requested outcome", "wrong refusal")
    else:
        raise AssertionError("fill answered expiry")
    for bad, reason in [
        (dict(second, outcome="fill"), "requested outcome"),
        (dict(second, genesis="00" * 32), "requested network or slot"),
        (dict(second, pin=first["pin"]), "escrow pin"),
        (dict(second, payee="01" * 20), "record"),
        (dict(second, slot=first["slot"] - 1), "requested network or slot"),
    ]:
        try:
            observe_credits(anchor, [first, bad], edge)
        except ValueError as e:
            check(str(e) == reason, str(e))
        else:
            raise AssertionError("partly invalid batch accepted")
    print(
        "one bank, two funded expiry outcomes, three ordered reads, five rejected batches, fill vs expiry refused"
    )


if __name__ == "__main__":
    run()
