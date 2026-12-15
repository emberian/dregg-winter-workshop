"""Gas for confidential inference on Osaka. Run with Python 3 and Foundry.

Pass --warm PATH to replay encrypted_projection_settlement's 3,328-byte
matrix | mask | query | answer export. Context, query, upload and response exports in the same
directory are required for exact transport costs. The dot export is optional. The default is a synthetic arithmetic check.

    cargo run --locked --offline --profile test -j2 -p dark-pouw \
        --example encrypted_projection_settlement -- /tmp/stream-public
    python3 dreggference/scripts/inference_budget.py --warm /tmp/stream-public-warm.bin

A fresh local Anvil deploys an experiment with a pinned input. The EVM
checks one masked trit projection. The experiment assumes honest registration
of the matrix, query and session mask. No escrow, decryption or full model.
The warm packet sends the matrix and derived mask, replacing the key upload.
Neither the current Solana StreamReceipt nor its y_root is checked here.

Pricing rules https://eips.ethereum.org/EIPS/eip-7623 and
https://eips.ethereum.org/EIPS/eip-7825. Floors use bare raw data in one
ordinary transaction with no wrapping or access list. Large rows exceeding
the transaction gas cap require another approach.
"""
import argparse
import json
from pathlib import Path
import random
import socket
import subprocess
import time
import urllib.request

from settlement_budget import costs

EVM = Path(__file__).resolve().parents[1] / "evm"
Q = (1 << 58) - 9 * (1 << 28) + 1
CAP = 1 << 24


def words(entries):
    return b"".join(x.to_bytes(8, "big") for x in entries)


def synthetic(seed=43):
    rng = random.Random(seed)
    w = [rng.randrange(-1, 2) for _ in range(128 * 16)]
    # Three repeated columns stress every lane and the negative offset.
    for k in range(128):
        w[k*16:k*16+3] = [-1, 0, 1]
    query = [Q - 1 if k % 2 else rng.randrange(Q) for k in range(128)]
    mask = [rng.randrange(Q) for _ in range(16)]
    answer = [(mask[j] + sum(w[k*16+j] * x for k, x in enumerate(query))) % Q
              for j in range(16)]
    return bytes(v % 256 for v in w) + words(mask + query + answer)


def pack(raw):
    if len(raw) != 3328:
        raise ValueError("expected 128 x 16 trits and 160 BE64 residues")
    code = {255: 0, 0: 1, 1: 2}
    if not set(raw[:2048]).issubset(code):
        raise ValueError("expected signed trits")
    packed = bytearray()
    for start in range(0, 2048, 16):
        row = sum(code[raw[start+j]] << (2*j) for j in range(16))
        packed.extend(row.to_bytes(4, "big"))
    return bytes(packed) + raw[2048:]


def floor(label, data):
    intrinsic, minimum, _ = costs(data)
    warning = "  OVER CAP" if minimum > CAP else ""
    print(f"{label:34} {len(data):12,} {intrinsic:14,} {minimum:14,}{warning}")


def report(warm, proof):
    if warm:
        source = warm.read_bytes()
        prefix = warm.stem.removesuffix("-warm")
        paths = [warm.with_name(f"{prefix}-{key}.bin")
                 for key in ("context", "query", "upload", "response", "dot")]
        missing = [str(p) for p in paths[:4] if not p.is_file() or p.stat().st_size == 0]
        if missing:
            raise ValueError("missing or empty warm exports: " + ", ".join(missing))
        context, query, upload, response = [p.read_bytes() for p in paths[:4]]
    else:
        source = synthetic()
    payload = pack(source)
    print(f"{'Raw payload':34} {'Bytes':>12} {'Intrinsic':>14} {'Floor':>14}")
    if warm:
        floor("Exported context", context)
        floor("Exported query + key + answer", query + upload + response)
        floor("All four exports", context + query + upload + response)
        if paths[-1].exists():
            floor("One expanded dot product", paths[-1].read_bytes())
    else:
        print("Synthetic arithmetic control")
    floor("Warm signed bytes", source)
    floor("Warm two-bit trits", payload)
    if proof:
        floor("Supplied proof only", proof.read_bytes())
    print("Size examples below assume all bytes nonzero. No verification included.")
    floor("One batch root only", b"\xff" * 32)
    # dreggference-wire/src/receipt.rs StreamReceipt::LEN. Unsigned.
    floor("One receipt body", b"\xff" * 232)
    # README records 384 packed queries in four 2B inference passes.
    floor("96 receipt bodies", b"\xff" * (96 * 232))
    # README Bonsai FFN d and I. One ternary map, before group scales or glue.
    for label, k, n in (("2B", 2048, 6144), ("27B", 5120, 17408)):
        floor(f"{label} FFN query + answer, packed", b"\xff" * ((k+n)*58//8))
        floor(f"{label} FFN plus Standard128 key", b"\xff" * ((k+n+4096*8)*58//8))
        floor(f"{label} FFN two-bit weights alone", b"\xff" * (k*n//4))
    return payload


def trial(port, packet, init):
    def rpc(method, *params):
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
        req = urllib.request.Request(f"http://127.0.0.1:{port}", data=body,
                                     headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=5) as result:
            response = json.load(result)
        if "error" in response:
            raise RuntimeError(response["error"])
        return response["result"]

    for _ in range(100):
        try:
            sender = rpc("eth_accounts")[0]
            break
        except OSError:
            time.sleep(0.05)
    else:
        raise RuntimeError("Anvil did not start")

    def send(**fields):
        tx = rpc("eth_sendTransaction", {"from": sender, "gas": hex(CAP), **fields})
        for _ in range(100):
            receipt = rpc("eth_getTransactionReceipt", tx)
            if receipt:
                if receipt["status"] != "0x1":
                    raise RuntimeError("transaction reverted")
                return receipt
            time.sleep(0.01)
        raise RuntimeError("no receipt")

    anchor = rpc("web3_sha3", "0x" + packet[:1664].hex())
    deployment = send(data=init + anchor[2:])
    addr = deployment["contractAddress"]

    def call(data):
        return rpc("eth_call", {"to": addr, "data": "0x" + data.hex()}, "latest")

    if int(call(packet), 16) != 1:
        raise RuntimeError("wrong return word")
    def expect_revert(altered, label):
        try:
            call(altered)
        except RuntimeError as exc:
            if "revert" in str(exc):
                return
            raise
        raise RuntimeError(f"accepted {label}")

    for pos in (0, 512, 640, *(1671 + 8*j for j in range(16))):
        altered = bytearray(packet)
        altered[pos] ^= 1
        expect_revert(altered, f"byte change at {pos}")
    expect_revert(packet[:-1], "short packet")
    expect_revert(packet + bytes(1), "long packet")
    for j in range(4):
        position = 1664 + 8*j
        value = int.from_bytes(packet[position:position+8], "big")
        expect_revert(packet[:position] + words([value + Q]) + packet[position+8:],
                      f"noncanonical residue in lane {j}")
    receipt = send(to=addr, data="0x" + packet.hex())
    gas = int(receipt["gasUsed"], 16)
    intrinsic, minimum, _ = costs(packet)
    print(f"Osaka Anvil deployment {int(deployment['gasUsed'], 16):,} gas for this pinned instance")
    print(f"One warm projection {gas:,} gas, {gas-minimum:,} above floor,"
          f" execution {'<=' if gas == minimum else '='} {gas-intrinsic:,}")
    print("All 16 result mutations, input mutations, length and noncanonical cases reverted.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--warm", type=Path, help="warm export of encrypted_projection_settlement")
    parser.add_argument("--proof", type=Path, help="additional raw proof to price by bytes")
    parser.add_argument("--floors-only", action="store_true", help="skip Foundry and Anvil")
    args = parser.parse_args()
    try:
        packet = report(args.warm, args.proof)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.floors_only:
        return
    subprocess.run(["forge", "build", "--offline", "test/InferenceProbe.sol"],
                   cwd=EVM, check=True, stdout=subprocess.DEVNULL)
    artifact = json.loads((EVM / "out/InferenceProbe.sol/InferenceProbe.json").read_text())
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    with subprocess.Popen(["anvil", "--host", "127.0.0.1", "--port", str(port),
                           "--silent", "--hardfork", "osaka"], stdout=subprocess.DEVNULL) as node:
        try:
            trial(port, packet, artifact["bytecode"]["object"])
        finally:
            node.terminate()


if __name__ == "__main__":
    main()
