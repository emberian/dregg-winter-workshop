"""Cold authenticated code and marker under the same bank difference."""

import gzip
import json
import sys
from copy import deepcopy
from pathlib import Path

from capture import PROGRAM_DATA, h, k
from verify import accept, authenticate, check, deployment

HERE = Path(__file__).resolve().parent


def run():
    inputs = json.loads(gzip.decompress((HERE / "code-opening.json.gz").read_bytes()))
    blobs = inputs.pop("blobs", {})
    for name in ["credit", "expire", "second"]:
        for row in inputs[name]["changes"]:
            for image in [row["old"], row["new"]]:
                if image is not None and "data_ref" in image:
                    digest = image.pop("data_ref")
                    data = bytes.fromhex(blobs[digest])
                    check(h(data).hex() == digest, "archive blob")
                    image["data"] = data.hex()
    a = inputs["anchor"]
    for name in ["credit", "expire", "second"]:
        p, w = inputs["policy"][name], inputs[name]
        rows, changed, _ = authenticate(a, w)
        deployment(a, changed)
        record = accept(a, p, w, name == "credit" or p.get("reobserved", False))
        result = inputs["results"]["fill" if name == "credit" else name]
        check(
            result["terms"] == p["terms"]
            and result["checkpoint"] == record.hex()
            and result["root"] == k(b"JSP2REV1/ACCOUNT/v1" + record).hex(),
            "EVM binding",
        )
        assert result["solver_delta"] + result["maker_delta"] == 10**15
        # A witness label cannot replace the actual deployed bytes.
        altered = deepcopy(a)
        altered["elf"] = "00" * 32
        for bad, why in [(altered, "ELF")]:
            try:
                deployment(bad, changed)
            except ValueError as e:
                check(str(e) == why, "reason")
            else:
                raise AssertionError(why)
        without = dict(changed)
        del without[PROGRAM_DATA]
        try:
            deployment(a, without)
        except ValueError as e:
            check(str(e) == "missing code opening", "reason")
        else:
            raise AssertionError("missing program")
        total = sum(73 + len(x.data) for row in rows for x in [row.old, row.new] if x)
        print(name, len(rows), total, h(deployment(a, changed).data[45:]).hex())
    print("code and settlement openings passed")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        d = Path(sys.argv[1])
        load = lambda name: json.loads((d / name).read_text())
        policy = load("policy.json")
        for name, p in policy.items():
            if name != "rollback":
                p.pop("record", None)
        inputs = dict(
            anchor=load("anchor.json"),
            policy=policy,
            results={n: load(n + ".result") for n in ["fill", "expire", "second"]},
            **{n: load(n + ".json") for n in ["credit", "expire", "second"]},
        )
        blobs = {}
        for name in ["credit", "expire", "second"]:
            for row in inputs[name]["changes"]:
                for image in [row["old"], row["new"]]:
                    if image is not None:
                        data = bytes.fromhex(image.pop("data"))
                        digest = h(data).hex()
                        blobs[digest] = data.hex()
                        image["data_ref"] = digest
        inputs["blobs"] = blobs
        (HERE / "code-opening.json.gz").write_bytes(
            gzip.compress(json.dumps(inputs).encode(), mtime=0)
        )
    run()
