#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["solders==0.29.0"]
# ///
"""Recover rent from a stopped browser test's unfinished Devnet proof.

Run beside fi-provision-pool.py. Default is unsigned simulation only.
Check the named stage against relay logs, stop the test and exclude pending
recovery before using --apply PIN on hbox. Never use for a live sender.
For another JoinSplit supply --stage ADDRESS on both invocations. The pin
includes the entire stage and last crank. After an uncertain reply, use
--verify SIGNATURE with the original stage instead of submitting again.
For the second run's interrupted order funding use --failed-swap. This
first verifies that the relay already closed the paired fill stage.
"""
import argparse
import base64
import hashlib
import json
import runpy
import struct
import sys
import time
from pathlib import Path

from solders.hash import Hash
from solders.instruction import AccountMeta, Instruction
from solders.message import Message
from solders.pubkey import Pubkey
from solders.signature import Signature
from solders.transaction import VersionedTransaction

pool = runpy.run_path(str(Path(__file__).with_name("fi-provision-pool.py")))
check, encode = pool["check"], pool["encode"]
WRITER, VERIFIER, FEE = pool["WRITER"], pool["VERIFIER"], pool["FEE"]
FIRST = Pubkey.from_string("HfzgBan1Qf61coKjdQpZJKnsiX6kf48d77X29eqLFd47")
FIRST_HEADER = "b7b6a2dda2a64b6a10157cd04de1ef5e1e7fbfdc95181799880bb6aeaec32471"
FIRST_CRANK = "2DgVqWuSKY1ybUPo6njGktZ34cXeWGLEtoxcw8N1eVscfkwGDYZSf1xxvqyDuXHsgimzNBUsDdmRJAnQKBfLGdp"
# Order 4c3fc1aa055b591355a910fcaa21097e535f69f1f6f1d130e4ff05c6ce694fe5
# failed before dispatch at private spend crank 159. The relay closed the
# verified fill at slot 533569640, six slots after the last funding crank.
FILL = Pubkey.from_string("5aWRrwZKbn9pkQumGLimiWVC9Ud6Xxvu97V6SKAZbHBG")
FILL_CLOSE = "K9oyY4gdWVWq4rmDxoxkgnipDKrmqxJNzXyShQWVX9aGh1Mvm7YVBHxWTaZmANM2KDkYvtX8QZKoEQBmg8wYgdE"
SPEND = Pubkey.from_string("6VFQsyfsS3ZQbLFBDE712Mwdmx3UWx3NKGkSCSgtimpu")
SPEND_HEADER = "603c4b7df3835f49884399db392776d21385d1f6ca187f11432d0d15c2fd5b87"
SPEND_CRANK = "5ApsSafTjayUoypzEvmnz7q8hhN1KmQt15xwkUEKjg9Dvss9cwd5rGrSJUGE8mo9tAiCmfUEurZ3qa6ZjbigkShp"
ATTEMPTS = {FIRST: (FIRST_HEADER, FIRST_CRANK, 2451878950), SPEND: (SPEND_HEADER, SPEND_CRANK, 2355568800)}
FINAL = dict(commitment="finalized", encoding="base64")
STATE = Path("/tank/dreggfi/devnet-20261215/pool")


def inspect(rpc, stage):
    ids = [stage, VERIFIER, pool["program_data_address"](VERIFIER)]
    result = rpc.call("getMultipleAccounts", list(map(str, ids)), FINAL)
    slot = result["context"]["slot"]
    account, program, code = result["value"]
    pool["checked_program"](VERIFIER, program, code)
    data = pool["unpack"](account, VERIFIER)
    role = "spend" if stage == SPEND else "joinsplit"
    _, salt, digest = pool["ROLES"][role]
    vk = Pubkey.find_program_address([b"pq-wprg-vk", bytes(WRITER), bytes([salt])*32], VERIFIER)[0]
    check(data[:104] == b"PQSLAB02" + bytes(WRITER) + bytes(vk) + bytes.fromhex(digest),
          f"unexpected stage, writer or {role} key")
    # Slab, one statement, phase VERIFYING. No verified receipt can be spent.
    proof, written = struct.unpack_from("<II", data, 140)
    check(len(data) >= 168 and data[137] == 2 and data[158:160] == b"\1\0"
          and data[167] == 0 and proof == written and proof > 0,
          "expected a fully uploaded Slab proof still verifying")
    history = rpc.call("getSignaturesForAddress", str(stage),
                       dict(commitment="confirmed", minContextSlot=slot, limit=1))
    check(history and history[0]["err"] is None and history[0]["slot"] + 64 <= slot,
          "stage changed recently, check for live work")
    last = history[0]["signature"]
    if stage in ATTEMPTS:
        check((hashlib.sha256(data[:168]).hexdigest(), last, account["lamports"]) == ATTEMPTS[stage],
              "browser attempt changed")
    rent = account["lamports"]
    pin = hashlib.sha256(bytes(stage) + bytes(Signature.from_string(last))
                         + struct.pack("<Q", rent) + data).hexdigest()
    print(f"Stage {stage} at finalized slot {slot}, last activity {history[0]['slot']} {last}")
    print(f"{role} root {data[104:136].hex()}, phase 2, step {data[138]}, proof {proof} bytes")
    return slot, rent, pin


def message(stage, blockhash):
    # OP_CLOSE_STAGE (8) in dsig-solana-sbf. Returns rent exclusively to the
    # original writer. No pool accounts, consumer, token or system transfer.
    ix = Instruction(VERIFIER, b"\x08", [AccountMeta(WRITER, True, True), AccountMeta(stage, False, True)])
    return Message.new_with_blockhash([ix], WRITER, blockhash)


def compare(meta, expected=None):
    check(meta["err"] is None and not meta.get("returnData") and not meta.get("innerInstructions"),
          "unexpected verifier result")
    pre = meta["preBalances"]
    check(len(pre) == 3 and pre[1] > FEE and (expected is None or pre[1] == expected)
          and meta["fee"] == FEE and meta["postBalances"] == [pre[0] + pre[1] - FEE, 0, pre[2]],
          "wrong refund, recipient or fee")
    return pre[1] - FEE


def verify(rpc, stage, signature, rent=None):
    sig = Signature.from_string(signature)
    for _ in range(25):
        result = rpc.call("getTransaction", signature, FINAL)
        if not result:
            time.sleep(2)
            continue
        raw, encoding = result["transaction"]
        tx = VersionedTransaction.from_bytes(base64.b64decode(raw, validate=True))
        check(encoding == "base64" and tx.signatures == [sig]
              and tx.message == message(stage, tx.message.recent_blockhash)
              and tx.verify_with_results() == [True], "unexpected transaction or signature")
        net = compare(result["meta"], rent)
        after = rpc.call("getAccountInfo", str(stage), dict(FINAL, minContextSlot=result["slot"]))
        check(after["value"] is None, "stage still exists")
        print(f"Finalized slot {result['slot']}, stage gone, net refund {net} lamports to {WRITER}")
        return
    raise RuntimeError("not yet finalized, retry --verify with the original signature")


def apply(rpc, stage, slot, rent, msg):
    from solders.keypair import Keypair
    cfg = json.loads((STATE / "config.json").read_bytes())
    check(cfg["pool5_pda"] == str(pool["POOL"]) and cfg["relayer_pubkey"] == str(WRITER)
          and cfg["dsig_verifier_program_id"] == str(VERIFIER), "unexpected relay installation")
    for marker in ["pending-wibe-deposit.json", "reconciliation-required.json"]:
        check(not (STATE / marker).exists(), "pending relay recovery")
    try:
        signer = Keypair.from_bytes(bytes(json.loads(Path("/tank/dreggfi/devnet/relayer.json").read_bytes())))
    except Exception:
        raise RuntimeError("unable to load hbox relayer") from None
    check(signer.pubkey() == WRITER, "wrong writer")
    tx = VersionedTransaction(msg, [signer])
    sig = str(tx.signatures[0])
    print(f"Reconcile with --stage {stage} --verify {sig}", flush=True)
    sent = rpc.call("sendTransaction", encode(tx), dict(encoding="base64", minContextSlot=slot,
                    preflightCommitment="confirmed", maxRetries=2))
    check(sig == sent, "signature mismatch")
    verify(rpc, stage, sig, rent)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--helius", action="store_true", help="use ~/.helius-key for Devnet RPC")
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--stage", type=Pubkey.from_string, default=FIRST)
    target.add_argument("--failed-swap", dest="stage", action="store_const", const=SPEND,
                        help="second test, interrupted funding after successful fill verification")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="default, no signing key")
    mode.add_argument("--apply", metavar="PIN", help="exact pin of the abandoned test from dry run")
    mode.add_argument("--verify", metavar="SIGNATURE", help="read finalized refund only")
    args = parser.parse_args()
    rpc = pool["Devnet"](FEE, args.helius)
    if args.stage == SPEND:
        print(f"Checking paired fill {FILL}, already closed by relay")
        verify(rpc, FILL, FILL_CLOSE, 1738562750)
    if args.verify:
        return verify(rpc, args.stage, args.verify)
    slot, rent, pin = inspect(rpc, args.stage)
    block = rpc.call("getLatestBlockhash", dict(commitment="confirmed", minContextSlot=slot))
    msg = message(args.stage, Hash.from_string(block["value"]["blockhash"]))
    unsigned = VersionedTransaction.populate(msg, [Signature.default()])
    sim = rpc.call("simulateTransaction", encode(unsigned), dict(encoding="base64", sigVerify=False,
                   commitment="confirmed", minContextSlot=block["context"]["slot"]))
    net = compare(sim["value"], rent)
    print(f"Unsigned simulation at {sim['context']['slot']}, rent {rent}, fee {FEE}, net {net} to {WRITER}")
    print(f"Pin {pin}", flush=True)
    if args.apply:
        check(args.apply == pin, "stage has changed since dry run")
        apply(rpc, args.stage, sim["context"]["slot"], rent, msg)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        sys.exit(str(exc))
