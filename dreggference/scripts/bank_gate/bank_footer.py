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


def exercise():
    sys.path.insert(0, str(ROOT / "consensus/research/bank"))
    sys.path.insert(0, str(HERE.parent))
    import footer
    from row_effects import compile_control, local_osaka, sig, transaction_sender, word

    if not __debug__:
        raise RuntimeError("Enable assertions")
    code = compile_control((HERE / "BankFooter.sol").read_text(), "BankFooter")
    with gzip.open(ROOT / "consensus/agave/changes.json.gz") as f:
        cases = json.load(f)
    cases["archived"] = dict(slot=footer.SLOT, version=footer.VERSION,
                             block=footer.BLOCK.hex(), footer=json.loads(footer.WITNESS.read_text()))
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        deployment = send(code)
        address = deployment["contractAddress"]
        selector = sig("verify(bytes32,uint64,uint16,bytes)")
        print("deployment", int(deployment["gasUsed"], 16), "gas")
        for name, case in cases.items():
            slot, version = case["slot"], case["version"]
            block = bytes.fromhex(case["block"])
            f = case["footer"]
            bank, last, _ = footer.extract(slot, version, block, f)
            if "bank" in case:
                assert bank.hex() == case["bank"] and last.hex() == case["last"]
            stamp = int.from_bytes(bytes.fromhex(f["shreds"][1][1])[46:54], "little") // 10**9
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
