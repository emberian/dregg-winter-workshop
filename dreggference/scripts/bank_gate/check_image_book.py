"""Differential tests for the independent content cache and multi-chunk XOF.

Use the same local prerequisites as check_account_xof.py. No external RPC.
"""
import gzip
import json
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

from check_account_xof import HERE, ROOT, reference
from image_book import _blob, commitment, prepare
from row_effects import compile_control, local_osaka, sig, transaction_sender, word

selector = lru_cache(None)(sig)


def image(row, side, blobs):
    x = row[side]
    data = bytes.fromhex(x["data"] if "data" in x else blobs[x["data_ref"]])
    return (x["lamports"].to_bytes(8, "little") + data + bytes([x["executable"]])
            + bytes.fromhex(x["owner"] + row["key"]))


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    codes = [compile_control((HERE / (name + ".sol")).read_text(), name)
             for name in ("AccountXof", "ImageBook")]
    with TemporaryDirectory() as work, local_osaka() as rpc:
        xof = reference(Path(work))
        sender = transaction_sender(rpc)
        engine = sender(codes[0])["contractAddress"]
        address = sender(codes[1] + word(int(engine, 16)))["contractAddress"]
        gas = []

        def send(name, data):
            receipt = sender(selector(name) + data, address)
            gas.append(int(receipt["gasUsed"], 16))
            return receipt

        def view(name, data):
            result = rpc("eth_call", dict(to=address, data="0x"+(selector(name)+data).hex()), "latest")
            return bytes.fromhex(result[2:])

        def test(b):
            gas.clear()
            actual = prepare(b, send, view)
            assert actual == xof(b)
            d = bytes.fromhex(rpc("web3_sha3", "0x"+actual.hex())[2:])
            args = b[-32:] + d
            assert view("known(bytes32,bytes32)", args) == word(1)
            assert view("known(bytes32,bytes32)", bytes(32)+d) == word(0)
            pin = view("body(bytes32,bytes32)", args)
            assert pin == commitment(b)
            print("image", len(b), "packets", len(gas), "gas", sum(gas), "peak", max(gas))
            return pin

        for n in [73, 1024, 1025, 1055, 1088, 1089, 2048, 2049, 4097, 8257]:
            test(bytes(i % 251 for i in range(n-65)) + bytes(1) + bytes(range(64)))

        # Refuse malformed positive images even bypassing the Python encoder.
        for bad in (bytes(73), bytes([1])*72, bytes([2])*73):
            sender(selector("prepare(bytes)") + word(32) + _blob(bad), address, False)
        head = bytes([1])*1024
        tail = bytes(65)
        finish = selector("finish(bytes,bytes,bytes)")
        for mid in [bytes(33), bytes([1])+bytes(32), bytes([2])+bytes(32), bytes(31)]:
            a, b = _blob(head), _blob(mid)
            sender(finish + word(96) + word(96+len(a)) + word(96+len(a)+len(b))
                   + a + b + _blob(tail), address, False)

        directory = ROOT / "consensus/agave"
        with gzip.open(directory / "changes.json.gz") as f:
            run7 = json.load(f)
        for row in run7["credit.json"]["changes"]:
            for side in ("old", "new"):
                test(image(row, side, {}))

        with gzip.open(directory / "code-opening.json.gz") as f:
            run10 = json.load(f)
        rows = run10["credit"]["changes"]
        old, new = [max((image(row, side, run10["blobs"]) for row in rows), key=len)
                    for side in ("old", "new")]
        assert old[8:] == new[8:] and old[:8] != new[:8] and len(new) > 2_000_000
        assert test(old) == test(new)
        assert len(gas) == 1
        print("All reconstructed bytes match BLAKE3, including warm ProgramData.")


if __name__ == "__main__":
    main()
