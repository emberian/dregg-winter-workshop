#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["solders==0.29.0"]
# ///
"""Exercise two private Pool5 transfers. Never broadcast.

Run with --devnet for read-only program checks or --images DIR for cached,
hash-pinned public ELFs. Only --signed-local signs, using disposable LiteSVM keys.
"""
import argparse
import base64
import hashlib
import json
import runpy
import struct
import subprocess
import time
from pathlib import Path

from solders.account import Account
from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.message import Message, MessageV1, to_bytes_versioned
from solders.pubkey import Pubkey
from solders.rent import Rent
from solders.signature import Signature
from solders.system_program import ID as SYSTEM
from solders.transaction import VersionedTransaction
from solders.transaction_metadata import FailedTransactionMetadata

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / "fi-provision-pool.py"))
PROGRAM, WRITER, VERIFIER, POOL = (P[k] for k in ("PROGRAM", "WRITER", "VERIFIER", "POOL"))
REG = P["Registration"]("joinsplit", P["ARTIFACTS"])
VAULT = Pubkey.find_program_address([b"drgpool5_vault", P["POOL_ID"], bytes(32)], PROGRAM)[0]
CAPTURE = json.loads((HERE.parent / "dreggference/web/public/transfer-devnet.json").read_bytes())
HEADER = P["unpack"](CAPTURE["pool"]["value"], PROGRAM, 10096)
SCOPE = CAPTURE["status"]["pool_scope"]
check = P["check"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ro(k):
    return AccountMeta(k, False, False)


def writable(k):
    return AccountMeta(k, False, True)


def signer(k):
    return AccountMeta(k, True, True)


def marker(nf):
    return Pubkey.find_program_address([b"poolnull", P["POOL_ID"], nf], PROGRAM)[0]


def transfer(actor, stage, data):
    return Instruction(PROGRAM, data, [
        signer(actor), writable(stage), writable(POOL), writable(VAULT),
        writable(marker(data[33:65])), writable(marker(data[65:97])),
        writable(actor), ro(VERIFIER), ro(SYSTEM),
    ])


def unsigned(payer, ixs, blockhash):
    # LiteSVM 0.29 does not apply the inline v1 CU limit. Use legacy with
    # an explicit budget for the small compute-heavy crank packets.
    if ixs[0].program_id == set_compute_unit_limit(1).program_id:
        msg = Message.new_with_blockhash(ixs, payer, blockhash)
        cap = 1232
    else:
        msg = MessageV1.try_compile(payer, ixs, blockhash, P["V1"])
        msg.sanitize()
        cap = 4096
    tx = VersionedTransaction.populate(msg, [Signature.default()] * msg.header.num_required_signatures)
    check(len(bytes(tx)) <= cap, "packet exceeds its format limit")
    return tx


def shape(tx):
    return dict(bytes=len(bytes(tx)), accounts=len(tx.message.account_keys), signatures=len(tx.signatures))


def shape_checks(rpc):
    # Fixed public sizing controls, intentionally missing a stage. No user
    # bundle, proof, memo, writer, private term or real signature goes here.
    def key(n):
        return Pubkey.from_bytes(bytes([n]) * 32)

    count = struct.unpack_from("<I", HEADER, 236)[0]
    offset = 1392 + (count % 208) * 32
    root = HEADER[offset:offset + 32]

    def skeleton(n):
        data = b"\x67" + root + b"".join(bytes(key(n + k)) for k in range(1, 5)) + bytes(145)
        return transfer(key(n), key(n + 5), data)

    write = Instruction(VERIFIER, b"\x04" + bytes(3804), [signer(WRITER), writable(key(90))])
    checks = []
    for group in ([skeleton(61), skeleton(71)], [write]):
        opts = {"commitment": "finalized"}
        bank = rpc.call("getLatestBlockhash", opts)
        tx = unsigned(WRITER, group, P["Hash"].from_string(bank["value"]["blockhash"]))
        sim = rpc.call("simulateTransaction", P["encode"](tx), dict(
            opts, encoding="base64", sigVerify=False, minContextSlot=bank["context"]["slot"]))
        value = sim["value"]
        check(value["err"] == {"InstructionError": [0, "InvalidAccountData"]}
              and any(f"Program {VERIFIER} invoke" in line for line in value["logs"]),
              "network did not reach the expected absent-stage check")
        checks.append(dict(shape(tx), slot=sim["context"]["slot"], feeLamports=value["fee"],
                           error="InvalidAccountData"))
    return checks


def images(directory):
    if directory:
        core = (directory / "dreggference_program.so").read_bytes()
        verifier = (directory / "dsig_solana_sbf.so").read_bytes()
        check(sha(core) == P["CORE_SHA256"] and sha(verifier) == P["VERIFIER_SHA256"], "wrong ELF")
        return core, verifier, None, []
    rpc = P["Devnet"](0, False)
    keys = [PROGRAM, P["program_data_address"](PROGRAM), VERIFIER, P["program_data_address"](VERIFIER),
            POOL, REG.key]
    res = rpc.call("getMultipleAccounts", list(map(str, keys)), dict(P["B64"], commitment="finalized"))
    prog, p_data, ver, v_data, account, vk = res["value"]
    core = P["checked_program"](PROGRAM, prog, p_data)
    verifier = P["checked_program"](VERIFIER, ver, v_data)
    check(P["unpack"](account, PROGRAM, 10096)[:236] == HEADER[:236], "pool parameters changed")
    vk_data = P["unpack"](vk, VERIFIER)
    check(vk_data[40:72] == REG.digest and vk_data[72] == 1 and vk_data[84:] == REG.payload,
          "unexpected JoinSplit key")
    check(rpc.call("getMinimumBalanceForRentExemption", 168) == Rent(2575).minimum_balance(168),
          "network rent changed, refresh the local model")
    return core, verifier, res["context"]["slot"], shape_checks(rpc)


def setup(core, verifier, plan):
    # Synthetic funded state. Only immutable deployment fields come from
    # the capture. Never import real balances, signatures or private inputs.
    svm = LiteSVM().with_sigverify(False)
    svm.warp_to_slot(CAPTURE["pool"]["context"]["slot"])
    svm.set_rent(Rent(2575))
    svm.add_program(PROGRAM, core)
    svm.add_program(VERIFIER, verifier)
    svm.set_account(WRITER, Account(10_000_000_000, b"", SYSTEM))
    pool = bytearray(HEADER[:236]) + bytearray(len(HEADER) - 236)
    count = plan["count"]
    struct.pack_into("<I", pool, 236, count)
    pool[240:1392] = bytes.fromhex(plan["frontier"])
    pos = 1392 + (count % 208) * 32
    pool[pos:pos + 32] = bytes.fromhex(plan["before"])
    svm.set_account(POOL, Account(100_000_000, bytes(pool), PROGRAM))
    key = (b"WPRGVK01" + bytes(WRITER) + REG.digest + bytes([1, 0, 0, 0])
           + struct.pack("<II", REG.size, REG.size) + REG.payload)
    svm.set_account(REG.key, Account(20_000_000_000, key, VERIFIER))
    return svm


def simulate(svm, payer, ixs):
    tx = unsigned(payer, ixs, svm.latest_blockhash())
    result = svm.simulate_transaction(tx)
    if isinstance(result, FailedTransactionMetadata):
        raise RuntimeError(f"simulation failed {result.err()}, {result.meta().logs()[-5:]}")
    post = dict(result.post_accounts())
    return dict(shape(tx), cu=result.meta().compute_units_consumed(),
                feeLamports=result.meta().fee()), post


def refuse(svm, ixs, index, expected):
    tx = unsigned(WRITER, ixs, svm.latest_blockhash())
    result = svm.simulate_transaction(tx)
    check(isinstance(result, FailedTransactionMetadata), "expected refusal")
    error = json.loads(result.to_json())["err"]["InstructionError"]
    check(error == [index, expected], f"unexpected rejection {error}")
    if index:
        check(f"Program {PROGRAM} success" in result.meta().logs(), "first leg did not execute")
    label = f'Custom({expected["Custom"]})' if isinstance(expected, dict) else expected
    return dict(instruction=index, error=label, cu=result.meta().compute_units_consumed())


def dispatch(svm):
    # The installed ELF predates opcode 115. The current source checks the
    # system account, then rejects this full-sized expired body with error 21.
    results = {}
    for op in [103, 115, 255]:
        expected = "NotEnoughAccountKeys" if op == 103 else {"Custom": 1}
        results[str(op)] = refuse(svm, [Instruction(PROGRAM, bytes([op]), [])], 0, expected)
    accounts = [signer(WRITER)] + [writable(Pubkey.from_bytes(bytes([n]) * 32)) for n in (41, 42)]
    accounts += [writable(POOL)] + [writable(Pubkey.from_bytes(bytes([n]) * 32)) for n in range(43, 47)]
    accounts += [ro(VERIFIER), ro(SYSTEM)]
    expired = Instruction(PROGRAM, bytes([115]) + struct.pack("<Q", 1) + bytes(610), accounts)
    results["expired115"] = refuse(svm, [expired], 0, {"Custom": 1})
    return results


def stage_leg(svm, leg, prove_ms, keypair=None):
    start = time.perf_counter()
    actor = Pubkey.from_bytes(bytes.fromhex(leg["actor"]))
    check(actor != WRITER and actor.is_on_curve(), "need independent writers")
    check(bytes.fromhex(leg["wordsHex"])[32:64].hex() == SCOPE, "wrong pool scope")
    svm.set_account(actor, Account(6_000_000_000, b"", SYSTEM))
    data = bytes.fromhex(leg["data"])
    proof = base64.b64decode(leg["proof"], validate=True)
    check(len(proof) <= 512 * 1024 and bytes.fromhex(leg["key"]) == REG.digest
          and len(data) == 306 and data[0] == 103 and data[161:209] == bytes(48), "unexpected leg")
    salt = hashlib.sha256(proof).digest()
    stage = Pubkey.find_program_address([b"pq-zk-stage", bytes(actor), salt], VERIFIER)[0]
    packets = []

    def advance(ixs):
        if keypair is not None:
            check(keypair.pubkey() == actor, "unrelated signing key")
            # Identical consecutive cranks must sign different messages.
            svm.expire_blockhash()
            tx = VersionedTransaction(unsigned(actor, ixs, svm.latest_blockhash()).message, [keypair])
            result = svm.send_transaction(tx)
            if isinstance(result, FailedTransactionMetadata):
                raise RuntimeError(f"local staging failed {result.err()}, {result.meta().logs()[-3:]}")
            packets.append(dict(shape(tx), cu=result.compute_units_consumed(), feeLamports=result.fee()))
            return
        metric, changes = simulate(svm, actor, ixs)
        packets.append(metric)
        for key, acct in changes.items():
            svm.set_account(key, acct)

    init = b"\x03" + salt + bytes.fromhex(leg["sr"]) + struct.pack("<HBI", 1, 1, len(proof))
    staged = [signer(actor), writable(stage)]
    freeze = [signer(actor), ro(REG.key), writable(stage)]
    advance([Instruction(VERIFIER, init, [*freeze, ro(SYSTEM)])])
    rent = svm.get_account(stage).lamports
    # Three up-front grow packets leave space for the verifier's scratch
    # and payload. Deliberately use separate writes and a separate freeze.
    for group in range(3):
        advance([Instruction(VERIFIER, b"\x04" + struct.pack("<I", group * 12 + i), staged)
                 for i in range(12)])
    for pos in range(0, len(proof), 3800):
        advance([Instruction(VERIFIER, b"\x04" + struct.pack("<I", pos) + proof[pos:pos + 3800], staged)])
    advance([Instruction(VERIFIER, b"\x05", freeze)])
    # D12 Everyday80 policy from dreggference-sdk/src/pool_tab.rs.
    for _ in range(256):
        header = svm.get_account(stage).data[:168]
        if header[137] == 3:
            break
        step = header[138]
        crank = bytes([6, 2 if step in (5, 15) else 1]) + (struct.pack("<H", 260) if step == 4 else b"")
        advance([set_compute_unit_limit(1_400_000),
                 Instruction(VERIFIER, crank, [ro(REG.key), writable(stage)])])
    else:
        raise RuntimeError("verification never converged")
    advance([Instruction(VERIFIER, bytes([29]), staged)])
    retained = svm.get_account(stage)
    check(len(retained.data) == 168 and retained.data[137] == 3, "missing verified header")
    ms = round(1000 * (time.perf_counter() - start))
    summary = dict(writer=leg["actor"], proofSha256=sha(proof), statementsRoot=leg["sr"],
                   proofBytes=len(proof), wordsHex=leg["wordsHex"], proveMs=prove_ms, stageMs=ms,
                   packets=len(packets), bytes=sum(m["bytes"] for m in packets),
                   cu=sum(m["cu"] for m in packets), feeLamports=sum(m["feeLamports"] for m in packets),
                   maxPacketBytes=max(m["bytes"] for m in packets), maxPacketCu=max(m["cu"] for m in packets),
                   stageRentLamports=rent, retainedLamports=retained.lamports, memoHash=data[273:305].hex(),
                   commitments=[data[97:129].hex(), data[129:161].hex()],
                   nullifiers=[data[33:65].hex(), data[65:97].hex()])
    return transfer(actor, stage, data), summary


def exercise(svm, plan):
    legs, ixs = [], []
    for leg, ms in zip(plan["legs"], plan.get("timings", [None, None]), strict=True):
        ix, summary = stage_leg(svm, leg, ms)
        ixs.append(ix)
        legs.append(summary)
    # These standalones succeed if the leg writer authorizes them. A relay
    # must never be given both writer keys or a standalone authorization.
    for ix, leg in zip(ixs, legs, strict=True):
        leg["standalone"], _ = simulate(svm, WRITER, [ix])
        leg["singleLegAccepted"] = True
    first, second = ixs
    changed = bytearray(second.data)
    changed[97] ^= 1
    forged = Instruction(PROGRAM, bytes(changed), second.accounts)
    other = Instruction(PROGRAM, second.data, [signer(WRITER), *second.accounts[1:]])
    controls = dict(changedPayment=refuse(svm, [first, forged], 1, {"Custom": 35}),
                    changedWriter=refuse(svm, [first, other], 1, "InvalidAccountData"))
    start = time.perf_counter()
    result, post = simulate(svm, WRITER, ixs)
    count = plan["count"] + 4
    tree = post[POOL].data
    pos = 1392 + (count % 208) * 32
    check(struct.unpack_from("<I", tree, 236)[0] == count and tree[pos:pos + 32].hex() == plan["after"],
          "final root does not match wallet projection")
    stages = {ix.accounts[1].pubkey for ix in ixs}
    markers = {ix.accounts[n].pubkey for ix in ixs for n in (4, 5)}
    check(len(stages) == 2 and all(post[s].lamports == 0 and not post[s].data for s in stages),
          "failed to consume both stages")
    check(len(markers) == 4 and all(post[m].data[:8] == b"DRGPNUL1" for m in markers),
          "missing nullifier marker")
    totals = {k: result[k] + sum(leg[k] for leg in legs) for k in ("bytes", "cu", "feeLamports")}
    totals["packets"] = 1 + sum(leg["packets"] for leg in legs)
    result.update(settleMs=round(1000 * (time.perf_counter() - start)), beforeCount=plan["count"],
                  afterCount=count, beforeRoot=plan["before"], afterRoot=plan["after"],
                  markerLamports=sum(post[m].lamports for m in markers), outputs=plan["outputs"], totals=totals)
    # Fork the simulation after execution but retain both verified stages.
    # This isolates the permanent nullifier check from stage closure.
    for key in {POOL, *markers}:
        svm.set_account(key, post[key])
    controls["replay"] = refuse(svm, ixs, 0, {"Custom": 30})
    return legs, result, controls


def signed_local(svm, plan, writers):
    """Commit failures and success in one isolated bank with signature checks enabled."""
    payer = Keypair()
    svm = svm.with_sigverify(True)
    check(svm.get_sigverify(), "local signature checks disabled")
    svm.set_account(payer.pubkey(), Account(1_000_000_000, b"", SYSTEM))
    staged = [stage_leg(svm, leg, ms, actor) for leg, ms, actor in
              zip(plan["legs"], plan["timings"], writers, strict=True)]
    ixs = [leg[0] for leg in staged]
    actors = [w.pubkey() for w in writers]
    stages = [ix.accounts[1].pubkey for ix in ixs]
    markers = [ix.accounts[n].pubkey for ix in ixs for n in (4, 5)]
    tracked = [POOL, VAULT, *stages, *markers, *actors]
    check(len(set(tracked)) == len(tracked) and all(svm.get_account(k) is None for k in markers),
          "expected four fresh markers")
    for actor, stage, (_, leg) in zip(actors, stages, staged, strict=True):
        check(svm.get_balance(actor) + svm.get_balance(stage) + leg["feeLamports"] == 6_000_000_000,
              "stage funding or fee mismatch")

    def message(group):
        return unsigned(payer.pubkey(), group, svm.latest_blockhash()).message

    def snapshot():
        return [svm.get_account(key) for key in tracked]

    def authorization(tx):
        signers = [dict(key=bytes(key).hex(), signature=bytes(sig).hex())
                   for key, sig in zip(tx.message.account_keys, tx.signatures)]
        return dict(messageHex=to_bytes_versioned(tx.message).hex(), signers=signers)

    before = snapshot()
    balance = svm.get_balance(payer.pubkey())
    pair = VersionedTransaction(message(ixs), [payer, *writers])
    check(all(pair.verify_with_results()), "pair signature check failed")
    split_controls = []
    for ix, actor in zip(ixs, actors, strict=True):
        # The fee payer cannot isolate either leg with a signature on the pair.
        short = message([ix])
        signature = pair.signatures[pair.message.account_keys.index(actor)]
        split = VersionedTransaction.populate(short, [payer.sign_message(to_bytes_versioned(short)), signature])
        check(split.verify_with_results() == [True, False], "unexpected split signature result")
        refused = svm.send_transaction(split)
        check(isinstance(refused, FailedTransactionMetadata)
              and json.loads(refused.to_json())["err"] == "SignatureFailure", "accepted split")
        split_controls.append(authorization(split))
    check(svm.get_balance(payer.pubkey()) == balance and snapshot() == before, "signature refusal changed state")

    # Deliberately re-sign a bad commitment so that both signatures pass and
    # the second program invocation, rather than authentication, must fail.
    altered = bytearray(ixs[1].data)
    altered[97] ^= 1
    bad = Instruction(PROGRAM, bytes(altered), ixs[1].accounts)
    changed = VersionedTransaction(message([ixs[0], bad]), [payer, *writers])
    check(all(changed.verify_with_results()), "altered payment needs valid signatures")
    failed = svm.send_transaction(changed)
    check(isinstance(failed, FailedTransactionMetadata)
          and json.loads(failed.to_json())["err"] == {"InstructionError": [1, {"Custom": 35}]}
          and f"Program {PROGRAM} success" in failed.meta().logs(), "expected second-leg refusal")
    check(snapshot() == before, "failed pair left pool, vault, stage, writer or marker effects")
    check(balance - svm.get_balance(payer.pubkey()) == failed.meta().fee() == 15_000,
          "failed pair fee mismatch")
    rollback = dict(poolUnchanged=True, stagesUnchanged=True, markersAbsent=True, writersUnchanged=True,
                    failedInstruction=1, error="Custom(35)")

    accepted = svm.send_transaction(pair)
    if isinstance(accepted, FailedTransactionMetadata):
        raise RuntimeError(f"valid signed pair failed {accepted.err()}")
    check(balance - svm.get_balance(payer.pubkey()) == failed.meta().fee() + accepted.fee() == 30_000,
          "settlement fee mismatch")
    pool = svm.get_account(POOL)
    pos = 1392 + 6 * 32
    check(pool.data[236:240] == struct.pack("<I", 6) and pool.data[pos:pos + 32].hex() == plan["after"],
          "unexpected paid tree")
    check(pool.lamports == before[0].lamports and svm.get_account(VAULT) == before[1],
          "public pool or vault balance changed")
    for actor, stage, ix, (_, leg) in zip(actors, stages, ixs, staged, strict=True):
        accounts = [svm.get_account(ix.accounts[i].pubkey) for i in (4, 5)]
        check(svm.get_account(stage) is None and all(a.data[:8] == b"DRGPNUL1" for a in accounts),
              "stage or marker mismatch")
        check(svm.get_balance(actor) + sum(a.lamports for a in accounts) + leg["feeLamports"]
              == 6_000_000_000, "stage refund or marker rent mismatch")
    return dict(mode="signed-local", network=False, splitSignaturesRejected=2, committedRollbacks=1,
                failedFeeLamports=failed.meta().fee(), successFeeLamports=accepted.fee(),
                markers=len(markers), closedStages=len(stages), afterRoot=plan["after"],
                beforeRoot=plan["before"], fixture=plan["fixture"], legs=[item[1] for item in staged],
                rollback=rollback, markerLamports=sum(svm.get_balance(m) for m in markers),
                recoveredBalances=plan["balances"], settlementCu=accepted.compute_units_consumed(),
                coreSha256=P["CORE_SHA256"], verifierSha256=P["VERIFIER_SHA256"],
                unrelatedWalletOpenings=0, inflationRejected=True,
                authorization=dict(pair=authorization(pair), changedPayment=authorization(changed),
                                   split=split_controls))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--images", type=Path, help="directory of pinned Devnet ELFs, offline")
    group.add_argument("--devnet", action="store_true", help="read public ELFs and simulate empty packet shapes")
    parser.add_argument("--bundle", type=Path, help="public browser fixture in place of fresh WASM proofs")
    parser.add_argument("--signed-local", action="store_true", help="offline LiteSVM, fresh disposable signers")
    args = parser.parse_args()
    if args.signed_local and (args.devnet or args.bundle):
        parser.error("--signed-local requires --images and a fresh local fixture")
    core, verifier, slot, checks = images(args.images)
    cmd = ["node", str(HERE / "fi-private-exchange.mjs")]
    raw = b""
    if args.signed_local:
        writers = [Keypair(), Keypair()]
        cmd.extend(["--writers", *(bytes(w.pubkey()).hex() for w in writers)])
    if args.bundle:
        check(args.bundle.stat().st_size <= 3_000_000, "bundle too large")
        cmd.append("--bundle")
        raw = args.bundle.read_bytes()
    plan = json.loads(subprocess.check_output(cmd, input=raw))
    svm = setup(core, verifier, plan)
    if args.signed_local:
        print(json.dumps(signed_local(svm, plan, writers), indent=2))
        return
    probes = dispatch(svm)
    legs, settlement, controls = exercise(svm, plan)
    chain = dict(program=str(PROGRAM), verifier=str(VERIFIER), pool=str(POOL), scope=SCOPE, slot=slot,
                 coreSha256=sha(core), verifierSha256=sha(verifier), joinSplitVkDigest=REG.digest.hex(),
                 opcode115=False, dispatch=probes, shapeChecks=checks)
    report = dict(format="fi-private-exchange/report-v1", signed=False, submitted=False,
                  simulation="LiteSVM", chain=chain, fixture=plan.get("fixture"),
                  legs=legs, settlement=settlement, controls=controls)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
