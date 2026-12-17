"""Pack the local Agave block opening for BankFooter.verify and replay it on Osaka."""
import gzip
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def pack(witness):
    """Pack a full capture or its footer field. Verification happens on the EVM."""
    w = witness.get("footer", witness)
    slot, parent = w["parent"]
    parent = bytes.fromhex(parent)
    prefix = [bytes.fromhex(r) for r in w["prefix"]]
    if len(parent) != 32 or len(w["shreds"]) != 5 or any(len(r) != 20 for r in prefix):
        raise ValueError("bad footer layout")
    out = bytearray(struct.pack("<Q32sI", slot, parent, len(prefix)+3))
    out.extend(b"".join(prefix))
    for wire in w["shreds"]:
        header, body, tail = map(bytes.fromhex, wire)
        if len(header) != 24 or len(body)+88 != int.from_bytes(header[-2:], "little") or len(tail) != 152:
            raise ValueError("bad shred layout")
        out.extend(header + body + tail)
    return bytes(out)


def fixtures():
    with gzip.open(ROOT / "consensus/agave/changes.json.gz") as f:
        cases = json.load(f)
    archived = ROOT / "consensus/research/bank/footer-473100911.json"
    cases["archived"] = dict(slot=473_100_911, version=50093,
                             block="3edf18b21d8b10d336483fd39b8150434fb8b4e1a3b16e1530eb1fb85951f0f1",
                             footer=json.loads(archived.read_text()))
    return cases


def exercise():
    sys.path.insert(0, str(ROOT / "panzk/research/bank"))
    sys.path.insert(0, str(HERE.parent))
    from receive import opening
    from row_effects import compile_control, local_osaka, sig, transaction_sender, word

    if not __debug__:
        raise RuntimeError("Enable assertions")
    code = compile_control((HERE / "BankFooter.sol").read_text(), "BankFooter")
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        deployment = send(code)
        address = deployment["contractAddress"]
        selector = sig("verify(bytes32,uint64,uint16,bytes)")
        print("deployment", int(deployment["gasUsed"], 16), "gas")
        for name, case in fixtures().items():
            slot, version = case["slot"], case["version"]
            block = bytes.fromhex(case["block"])
            f = case["footer"]
            opened = opening(slot, version, block, f)
            bank, last = bytes.fromhex(opened["bank"]), bytes.fromhex(opened["last"])
            if "bank" in case:
                assert bank.hex() == case["bank"] and last.hex() == case["last"]
            stamp = opened["producer_ns"] // 10**9
            payload = pack(case)

            def call(b=payload, root=block, s=slot, v=version):
                return selector + root + word(s) + word(v) + word(128) + word(len(b)) + b + bytes(-len(b) % 32)

            raw = call()
            result = rpc("eth_call", {"to": address, "data": "0x"+raw.hex()}, "latest")
            assert bytes.fromhex(result[2:]) == bank + last + word(stamp)
            gas = int(send(raw, address)["gasUsed"], 16)
            changes = [call(root=bytes(32)), call(s=slot+1), call(v=version^1),
                       call(payload[:-1]), call(payload+b"\x00")]
            before = 44 + 20 * len(f["prefix"])
            offsets = [0, 8, 40, before+21]
            if f["prefix"]:
                offsets.append(44)
            for i, (header, body, _) in enumerate(f["shreds"]):
                offsets.extend([before, before+9, before+24+len(body)//2+32])
                if i == 1:
                    offsets.extend([before+24+14, before+24+46])
                if i == 3:
                    offsets.append(before+24+16)
                before += 176 + len(body)//2
            for i in offsets:
                b = bytearray(payload)
                b[i] ^= 1
                changes.append(call(bytes(b)))
            for bad in changes:
                send(bad, address, success=False)
            print(name, "slot", slot, "bytes", len(payload), "gas", gas,
                  "frozen", stamp, "rejections", len(changes))


if __name__ == "__main__":
    exercise()
