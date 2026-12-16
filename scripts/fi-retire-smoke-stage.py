#!/usr/bin/env python3
"""Retire only the expired first Dec 13 Devnet smoke fill stage.

Run on hbox before replacing the legacy verifier. Default is an unsigned
simulation. --apply signs one finalize-and-close with the original writer.
If interrupted after the signature is printed, use --verify SIGNATURE.
This returns proof rent only. It cannot fill, cancel or refund a pool order.

The first live-smoke.log ends in a timeout. The daemon log ties this
verified stage to the 0 -> 3 leaf run. The fresh 3 -> 7 run used FogdmS…
instead. At 9102c257b, cmd_smoke gives the fill 12,000 slots from before
stage initialization. No on-chain consumer followed the last crank.
"""
import argparse
import base64
import hashlib
import http.client
import json
import struct
import sys
import time
from pathlib import Path

GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
WRITER = "B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY"
STAGE = "4boAU6zf4kNPtLgCev1FTwEyCn5ZxqbJEgtwM6K6NM9u"
VERIFIER = "2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14"
PROGRAM_DATA = "59d6FdHQKsKsJBFryFuPoV5ZmFD7JmooG4tKth7McsEj"
LOADER = "BPFLoaderUpgradeab1e11111111111111111111111"
ELF_SHA256 = "8e166e921ddb94488df6ea9d8efd9e38cc6c6c8aebc7720add47e638e686e916"
VK = "8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X"
DIGEST = bytes.fromhex("9ad559dd5ef6031692a7c9d648092ccd3d5e610f9d3035eb0a227df42ab2e16b")
ROOT = bytes.fromhex("fa808f52e8b34d0bd38239f07aad0c347b6677018e9e63adc9233489447d1506")
CRANK = "26C6LUWaSFfDNASsquUVMWMehTrL2iyfPPQAwCR7rKeig2ySiPUxRz8C3xdMtfnTtnoC6f5BTWW1FmpF3iWf1Y4y"
LAST_SLOT, PROOF, RENT, FEE = 532687469, 226722, 1772120150, 5000
RECEIPT = b"PQVERF02" + DIGEST + ROOT + struct.pack("<HBBI", 1, 1, 0, PROOF)
STATE = Path("/tank/dreggfi/devnet")
FINAL = {"commitment": "finalized"}
B64 = dict(FINAL, encoding="base64")
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
KEYS = [WRITER, STAGE, VERIFIER]


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def b58(raw):
    n, out = int.from_bytes(raw, "big"), ""
    while n:
        n, digit = divmod(n, 58)
        out = ALPHABET[digit] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\0"))) + out


def decode(text, size=32):
    n = 0
    for char in text:
        n = n * 58 + ALPHABET.index(char)
    value = n.to_bytes(size, "big")
    check(b58(value) == text, "invalid base58 length")
    return value


def rpc(method, *params):
    # Fixed endpoint, no redirects or alternate clusters. Never resubmit.
    conn = http.client.HTTPSConnection("api.devnet.solana.com", timeout=20)
    try:
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params))
        conn.request("POST", "/", body, {"Content-Type": "application/json"})
        response = conn.getresponse()
        check(response.status == 200, f"{method} HTTP {response.status}")
        data = json.load(response)
        check(data["id"] == 1 and "result" in data, f"{method} failed, check the signature before retrying")
        return data["result"]
    finally:
        conn.close()


def header():
    # Exact PQSLAB02 metadata observed after the last verified crank.
    return (b"PQSLAB02" + decode(WRITER) + decode(VK) + DIGEST + ROOT
            + struct.pack("<BBBBIIIIHH", 1, 3, 13, 6, PROOF, PROOF, 0, PROOF, 32, 1)
            + bytes.fromhex("0090060000000000"))


def read_account(account, owner, executable=False):
    check(account and account["owner"] == owner and account["executable"] is executable
          and account["data"][1] == "base64", "missing or wrong account")
    return base64.b64decode(account["data"][0], validate=True)


def inspect():
    result = rpc("getMultipleAccounts", [STAGE, VERIFIER, PROGRAM_DATA], B64)
    slot = result["context"]["slot"]
    stage, program, code = result["value"]
    check(slot > LAST_SLOT + 12000, "smoke order expiry window still open")
    check(read_account(program, LOADER, True) == struct.pack("<I", 2) + decode(PROGRAM_DATA)
          and hashlib.sha256(read_account(code, LOADER)[45:]).hexdigest() == ELF_SHA256,
          "deployed verifier changed")
    data = read_account(stage, VERIFIER)
    check(stage["lamports"] == RENT and len(data) == 688074 and data[:168] == header(),
          "stage balance, shape, writer, proof or phase changed")
    latest = rpc("getSignaturesForAddress", STAGE, dict(FINAL, minContextSlot=slot, limit=1))
    check(latest and latest[0]["signature"] == CRANK and latest[0]["slot"] == LAST_SLOT
          and latest[0]["err"] is None, "stage history changed, reconcile before continuing")
    return slot


def message(blockhash):
    # Legacy message. One signer, one read-only program and no address lookup.
    # OP_FINALIZE_EPHEMERAL_CLOSE (7), accounts [writer, stage]. All compact
    # lengths fit a single byte. No RPC-supplied instructions or destinations.
    return (bytes([1, 0, 1, 3]) + b"".join(map(decode, KEYS)) + decode(blockhash)
            + bytes([1, 2, 2, 0, 1, 1, 7]))


def wire(msg, sig=bytes(64)):
    return base64.b64encode(b"\x01" + sig + msg).decode()


def compare(meta):
    check(meta["err"] is None, f"verifier failed {meta['err']}")
    ret = meta["returnData"]
    check(ret["programId"] == VERIFIER and ret["data"] == [base64.b64encode(RECEIPT).decode(), "base64"],
          "wrong verified proof receipt")
    pre, post = meta["preBalances"], meta["postBalances"]
    check(len(pre) == 3 and pre[1] == RENT and meta["fee"] == FEE
          and post == [pre[0] + RENT - FEE, 0, pre[2]], "unexpected refund or fee")


def verify(signature):
    decode(signature, 64)
    for _ in range(25):
        result = rpc("getTransaction", signature, B64)
        if result:
            blob, encoding = result["transaction"]
            raw = base64.b64decode(blob, validate=True)
            check(encoding == "base64" and raw[:65] == b"\x01" + decode(signature, 64)
                  and raw[65:] == message(b58(raw[165:197])), "unexpected transaction")
            compare(result["meta"])
            stage = rpc("getAccountInfo", STAGE, dict(B64, minContextSlot=result["slot"]))
            check(stage["value"] is None, "stage still exists")
            print(f"Finalized slot {result['slot']}, receipt matched, stage gone, net refund {RENT-FEE} lamports")
            return
        time.sleep(2)
    raise RuntimeError("not yet finalized, retry --verify with the same signature")


def apply(msg):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    for marker in ["pending-wibe-deposit.json", "reconciliation-required.json"]:
        check(not (STATE / marker).exists(), "pending relay recovery, reconcile first")
    try:
        key = bytes(json.loads((STATE / "relayer.json").read_bytes()))
        check(len(key) == 64 and key[32:] == decode(WRITER), "wrong key")
        signer = Ed25519PrivateKey.from_private_bytes(key[:32])
        check(signer.public_key().public_bytes_raw() == decode(WRITER), "wrong writer")
    except Exception:
        raise ValueError("could not validate the legacy hbox relayer") from None
    sig = signer.sign(msg)
    expected = b58(sig)
    print(f"Reconcile with --verify {expected}", flush=True)
    actual = rpc("sendTransaction", wire(msg, sig),
                 dict(encoding="base64", preflightCommitment="finalized", maxRetries=2))
    check(actual == expected, "signature mismatch")
    verify(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--apply", action="store_true")
    mode.add_argument("--dry-run", action="store_true", help="default, never reads a signer")
    mode.add_argument("--verify", metavar="SIGNATURE", help="read finalized receipt only")
    args = parser.parse_args()
    check(rpc("getGenesisHash") == GENESIS, "wrong cluster")
    if args.verify:
        return verify(args.verify)
    slot = inspect()
    block = rpc("getLatestBlockhash", dict(FINAL, minContextSlot=slot))
    msg = message(block["value"]["blockhash"])
    simulated = rpc("simulateTransaction", wire(msg), dict(B64, sigVerify=False, minContextSlot=slot))
    compare(simulated["value"])
    print(f"Unsigned simulation at {simulated['context']['slot']} matched receipt {RECEIPT.hex()}")
    print(f"Stage {STAGE} returns {RENT} lamports to {WRITER}, fee {FEE}", flush=True)
    if args.apply:
        apply(msg)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        sys.exit(str(exc))
