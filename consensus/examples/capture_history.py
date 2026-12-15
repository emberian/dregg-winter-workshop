"""Capture two independent questions on ONE ephemeral Osaka history."""
import argparse
from contextlib import nullcontext
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "dreggference/scripts"))
from solana_fill_evidence import generate, header, local_osaka, raw, rlp, word


def capture(out):
    # Independent local policy and orders stay with the reader. Only the
    # evidence and the parent walk are fetched from the archive.
    reader = out / "reader"
    archive = out / "archive"
    reader.mkdir(parents=True)
    archive.mkdir()
    with local_osaka() as rpc:
        def digest(data):
            return raw(rpc("web3_sha3", "0x" + data.hex()))

        generate(out / "run", position=5, delayed=True, osaka=lambda: nullcontext(rpc))
        first = (out / "run/order.bin").read_bytes()[:596]
        (reader / "paid").write_bytes(first)
        (archive / "fill").write_bytes((out / "run/fill.bin").read_bytes())
        publication = int(rpc("eth_blockNumber"), 16)
        assert publication == 10

        # A second, valid order with a different salt and matching nonce.
        # Its key stays empty. No origin escrow or refund is executed here.
        salt = digest(b"second local query")
        nonce = digest(b"DRGXC/SOLANA-EVM/OPEN/v1" + first[220:284] + salt)
        second = first[:188] + salt + first[220:564] + nonce
        (reader / "unfilled").write_bytes(second)
        terms = second[220:]
        intent = digest(b"DRGXC/TERMS/v1" + terms)
        key = digest(b"DRGXC/FILLKEY/v1" + intent + terms[32:64])
        vault = "0x" + first[104:124].hex()
        expiry = int.from_bytes(terms[288:296], "big")
        for n in range(1, 65):
            rpc("evm_setNextBlockTimestamp", expiry + n)
            rpc("evm_mine")
            block = rpc("eth_getBlockByNumber", "latest", False)
            h = header(block)
            assert int(block["number"], 16) == publication + n
            assert digest(h) == raw(block["hash"])
            (archive / str(publication + n)).write_bytes(h)
            if n == 16:
                proof = rpc("eth_getProof", vault, ["0x" + word(2).hex(), "0x" + digest(key + word(103)).hex()],
                            block["number"])
                scope, gap = proof["storageProof"]
                assert int(gap["value"], 16) == 0
                paths = [list(map(raw, path)) for path in
                         [proof["accountProof"], scope["proof"], gap["proof"]]]
                (archive / "gap").write_bytes(rlp([b"DRGNAE01", second, h, *paths]))

        # The pinned tip is read directly from the local execution node.
        # Its authenticity is an explicit assumption, independent of archive bytes.
        pin = (raw(block["hash"]) + first[96:124] + digest(raw(rpc("eth_getCode", vault, "latest"))))
        (reader / "tip").write_bytes(pin + (expiry + 64).to_bytes(8, "big"))
        print("Osaka: fill 9, publication 10, separate gap 26, trusted tip 74")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    capture(parser.parse_args().out)
