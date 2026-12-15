"""Use a Plonky3 word opening to prove the native masked-send dot.

Only public proof and bank bytes are read. The bank and masked sends
themselves must be derived or authenticated by the EVM before consumption.
"""

import json
import os
import sys
import time
from functools import reduce
from operator import xor
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_profile import WIDE
from p3_words import export
from row_program import sends
from row_word import mul


def prove(fixture, destination, exe, swap=False):
    proof = (fixture / "row-proof.bin").read_bytes()
    bind = (fixture / "row-bind.bin").read_bytes()
    assert len(bind) == 142312 and len(proof) >= 23392
    bank = [bind[p : p + 40] for p in range(1040, 139752, 240)]
    active = [
        b for i, b in enumerate(bank) if i not in (97, 521, 524, 527, 530, 533, 536)
    ]
    as_int = lambda b: int.from_bytes(b, "little")
    wire = lambda x: x.to_bytes(40, "little")
    rows = []
    for a, offset in zip(active, sends(), strict=True):
        b = proof[offset : offset + 40]
        rows.append((b + a if swap else a + b) + wire(mul(as_int(a), as_int(b))))
    assert len(rows) == 571
    total = reduce(xor, (as_int(r[80:]) for r in rows), 0)
    base = as_int(bind[984:1024]) ^ total
    packet = wire(base) + b"".join(bank) + proof[:23344] + wire(total)
    assert len(packet) == 46544
    with TemporaryDirectory() as tmp:
        raw = Path(tmp)
        (raw / "products.bin").write_bytes(b"".join(rows))
        (raw / "packet.bin").write_bytes(packet)
        export(exe, raw, destination, WIDE, dot=True)
    header = (destination / "point.bin").read_bytes()[:312]
    terms = (destination / "sumcheck.bin").read_bytes()[936 : 936 + 240]
    (destination / "inputs.bin").write_bytes(header + terms + packet[:-40])
    return wire(total)


def instrument(path):
    # Compiled into a distinct router. There is no run-time flag to
    # switch back to local computation under this verifier address.
    src = path.read_text()
    start = src.index("    constructor(")
    end = src.index(") {", start)
    src = (
        src[:end]
        + ",address productProof,address productInputs) {\n        dotProof=productProof; dotInputs=productInputs;"
        + src[end + 3 :]
    )
    src = (
        src[:start]
        + Path(__file__).with_name("RowP3.sol.in").read_text()
        + "\n"
        + src[start:]
    )
    assert src.count("consume(11,state);") == 2
    k = src.index("    function start(")
    src = src[:k] + src[k:].replace("consume(11,state);", "consume(12,state);", 1)
    a = src.index("        (bool reduced,bytes memory residual)")
    b = src.index("        bytes memory claims=", a)
    src = src[:a] + "        bytes memory residual=state[1080:1120];\n" + src[b:]
    assert src.count("consume(11,state);") == src.count("advance(12,updated);") == 1
    assert "rowResidual()" not in src
    path.write_text(src)


def prepare(root, env, driver, warm=None):
    import p3_inputs
    from p3_decision import modules, solc

    compiler = Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
    init = modules(root, compiler, warm, "words", WIDE, True)
    init.append(solc(p3_inputs.source(), compiler))
    path = root / "dot-kernels.json"
    path.write_text(json.dumps([("0x" + v.hex()) if v else None for v in init]))
    env.update(ROW_P3_BUNDLE=str(path), ROW_P3_DRIVER=str(driver.resolve()))


def certificate(fixture, swap=False):
    from p3_decision import encode

    with TemporaryDirectory() as td:
        path = Path(td) / "table"
        prove(fixture, path, os.environ["ROW_P3_DRIVER"], swap)
        # No selector or untrusted header. The router computes the subject.
        return encode(path, None, "words", WIDE, True)[0][36:].hex()


def decision(addresses):
    from p3_decision import emit

    assert len(addresses) == 6
    with TemporaryDirectory() as td:
        return emit(Path(td), addresses, "words", WIDE, True)[0]


if __name__ == "__main__":
    if sys.argv[1] == "--decision":
        print("0x" + decision(sys.argv[2:]).hex())
        sys.exit(0)
    before = time.monotonic()
    prove(
        Path(sys.argv[1]),
        Path(sys.argv[2]),
        Path(os.environ["P3_KERNEL"]),
        "--swap" in sys.argv,
    )
    print("public dot proof seconds", round(time.monotonic() - before, 3))
