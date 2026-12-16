"""Freeze only public test inputs. Never package validator directories or keys."""

import gzip
import json
import sys
import tempfile
from copy import deepcopy
from pathlib import Path

from capture import h, k
from verify import CLOCK, accept, authenticate, check, verify

HERE = Path(__file__).resolve().parent


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def freeze(source, boundary):
    load = lambda d, n: json.loads((d / n).read_text())
    files = {
        name + ".json": load(source, name + ".json")
        for name in ("rollback", "fill", "credit", "expire", "second")
    }
    files["boundary.json"] = load(boundary, "fill.json")
    (HERE / "changes.json.gz").write_bytes(gzip.compress(encode(files), mtime=0))
    policy = load(source, "policy.json")
    for name, p in policy.items():
        if name != "rollback":
            del p["record"]
    boundary_order = load(boundary, "policy.json")["fill"]
    del boundary_order["record"]
    trusted = {
        "anchor": load(source, "anchor.json"),
        "policy": policy,
        "boundary_anchor": load(boundary, "anchor.json"),
        "boundary_order": boundary_order,
    }
    (HERE / "pins.json").write_text(json.dumps(trusted, indent=2) + "\n")
    results = {}
    for name in ("fill", "expire", "second"):
        result = load(source, name + ".result")
        results[name] = {
            field: result[field]
            for field in (
                "outcome",
                "solver_delta",
                "maker_delta",
                "root",
                "terms",
                "checkpoint",
                "terminal_pin",
                "rejected",
            )
        }
    (HERE / "results.json").write_text(json.dumps(results, indent=2) + "\n")


def reject(fn, reason):
    try:
        fn()
    except ValueError as e:
        check(str(e) == reason, f"expected {reason}, got {e}")
        return
    raise AssertionError(reason)


def controls():
    pins = json.loads((HERE / "pins.json").read_text())
    files = json.loads(gzip.decompress((HERE / "changes.json.gz").read_bytes()))
    results = json.loads((HERE / "results.json").read_text())
    a, p = pins["anchor"], pins["policy"]
    print("receiver policy sha256", h(encode(pins)).hex())
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        for key, data in {"anchor.json": a, "policy.json": p, **files}.items():
            (d / key).write_bytes(encode(data))
        all_records = verify(d)
        (d / "fill.json").unlink()
        (d / "rollback.json").unlink()
        del p["fill"], p["rollback"]
        (d / "policy.json").write_bytes(encode(p))
        recovered = verify(d, recovery=True)
        check(recovered["credit"] == all_records["fill"], "missed creation")
    for name, result in results.items():
        label = "credit" if name == "fill" else name
        record = recovered[label]
        check(
            record.hex() == result["checkpoint"]
            and p[label]["terms"] == result["terms"]
            and k(b"JSP2REV1/ACCOUNT/v1" + record).hex() == result["root"]
            and result["terminal_pin"] == "00" * 32,
            "EVM input",
        )
        check(
            (result["maker_delta"], result["solver_delta"])
            == ((0, 10**15) if name == "fill" else (10**15, 0)),
            "effect",
        )
    # This capture crosses a second boundary inside a single bank.
    w = files["boundary.json"]
    r = accept(pins["boundary_anchor"], pins["boundary_order"], w)
    check(
        int.from_bytes(r[137:145], "big") + 1
        == int.from_bytes(bytes.fromhex(w["footer"]["shreds"][1][1])[46:54], "little")
        // 10**9,
        "clock boundary",
    )
    w = files["credit.json"]

    def audit(x):
        return authenticate(a, x)

    reject(lambda: audit(dict(w, block="00" * 32)), "fast certificate")
    for bitmap in ["", "00", "01", "02", "ff"]:
        if bitmap != w["bitmap"]:
            reject(
                lambda bitmap=bitmap: audit(dict(w, bitmap=bitmap)), "fast certificate"
            )
    altered = deepcopy(w)
    altered["footer"]["parent"][1] = "00" * 32
    reject(lambda: audit(altered), "block ID")
    altered = deepcopy(a)
    altered["version"] ^= 1
    reject(
        lambda: authenticate(altered, dict(w, version=altered["version"])),
        "fast certificate",
    )
    reject(
        lambda: audit(dict(w, signature=files["fill.json"]["signature"])),
        "fast certificate",
    )
    reject(lambda: audit(dict(w, elf="00" * 32)), "deployment")
    reject(
        lambda: audit(dict(w, parent_raw=files["fill.json"]["parent_raw"])), "bank hash"
    )
    reject(lambda: audit(dict(w, signatures=w["signatures"] + 1)), "bank hash")
    rows = w["changes"]
    reject(
        lambda: audit(dict(w, changes=[x for x in rows if x["key"] != CLOCK.hex()])),
        "bank hash",
    )
    reject(lambda: audit(dict(w, changes=rows + [rows[-1]])), "keys must increase")
    marker = next(x for x in rows if x["key"] == w["record"][128:192])
    # The two identical terms would cancel while smuggling a live postimage.
    bad = files["rollback.json"]
    bogus = dict(marker, old=marker["new"])
    reject(
        lambda: audit(
            dict(bad, changes=sorted(bad["changes"] + [bogus], key=lambda x: x["key"]))
        ),
        "cancelled term",
    )
    for key, value in [
        ("owner", "00" * 32),
        ("data", "00" * 101),
        ("executable", True),
    ]:
        changed = deepcopy(w)
        changed["changes"][rows.index(marker)]["new"][key] = value
        reject(lambda changed=changed: audit(changed), "bank hash")
    reject(lambda: accept(a, p["credit"], w), "creation")
    reject(lambda: accept(a, dict(p["credit"], pin="00" * 32), w, True), "escrow pin")
    reject(lambda: accept(a, dict(p["credit"], payer="00" * 32), w, True), "record")
    reject(lambda: accept(a, p["credit"], dict(w, record="00" * 197), True), "record")
    reject(lambda: accept(a, p["expire"], files["second.json"]), "record")
    print("cold controls passed")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        freeze(Path(sys.argv[1]), Path(sys.argv[2]))
    controls()
