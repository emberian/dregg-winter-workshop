# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Check the Rust receipt exporter against the column dispute SBF program in LiteSVM.

Run export_bonsai_audit_receipt with an output directory, then pass the
dreggference checkout (with its built SBF program) and that directory here.
"""
import argparse
import struct
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program_checkout", type=Path)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.program_checkout.resolve() / "tests"))
    from sbf_client import BUFFER_HEADER, Client, Keypair, meta

    def load(name):
        return (args.fixture / (name + ".bin")).read_bytes()

    client = Client(args.program_checkout / "crates/dreggference-col-dispute")
    case, cache = Keypair(), Keypair()
    claimant = Keypair.from_seed(bytes([0xA5]) * 32)
    init = load("ptj1_ix0")
    assert len(init) == 137 and init[0] == 0 and bytes(claimant.pubkey()) == init[73:105]
    client.allocate(case, 198, client.program)
    client.call(init, [meta(case.pubkey(), True, True)], signers=[case])
    assert client.read(case.pubkey())[166:] == init[105:]
    client.call(load("ptj1_ix1"), [meta(case.pubkey(), True), meta(claimant.pubkey(), signer=True)], signers=[claimant])
    client.allocate(cache, 1205, client.program)
    client.call(load("ptc1_ix2"), [meta(cache.pubkey(), True, True)], signers=[cache])
    tiles = load("ptc1_tiles")
    tile_buffer = client.upload(tiles)
    stride, remainder = divmod(len(tiles), 40)
    assert remainder == 0
    for group in range(40):
        client.call(b"\x03" + struct.pack("<I", BUFFER_HEADER + group * stride),
                    [meta(cache.pubkey(), True), meta(tile_buffer)], budget=400_000)
    assert client.read(cache.pubkey()) == load("ptc1_cache_1205")
    expected = load("ptj1_job_198")
    row = struct.unpack_from("<I", expected, 142)[0]
    witness = client.upload(load("ptj1_resolve_witness"))
    units, _ = client.call(b"\x04" + struct.pack("<II", BUFFER_HEADER, row),
                           [meta(case.pubkey(), True), meta(cache.pubkey()), meta(witness)])
    assert client.read(case.pubkey()) == expected
    print(f"Matched all 198 job bytes and 1205 cache bytes, resolution used {units} CU")


if __name__ == "__main__":
    main()
