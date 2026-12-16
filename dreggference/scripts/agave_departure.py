"""Two real, local, funded wallet jobs. Start with an exclusive rescue purse."""

import hashlib
import json
import os
import struct
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

from agave_recovery import Recovery
from agave_rescue import Rescue
from agave_wallet import (
    AMOUNT,
    NET,
    PROGRAM,
    _exercise,
    account,
    balance,
    child,
    dec,
    enc,
    message,
    post_signed,
    reverse_origin,
    rpc,
    send,
    validator,
)
from Crypto.Hash import keccak
from solders.pubkey import Pubkey

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "consensus/recovery"))
import subprocess

from exit import quote
from leave import assess
from reserve import Book

FEE = 5000
FLOOR = 890880
RENT = 946560
# One complete attempt (36 turns) and one sweep, each funded once.
# Budget excludes the rescue authority's nonspendable floor.
BUDGET = 2_073_120 + 895_880 + 2 * FEE


def slot():
    return rpc("getSlot", {"commitment": "confirmed"})


def job_id(job):
    return hashlib.sha256(
        b"recovery/agave/v1" + bytes.fromhex(job["intent"]) + dec(job["stage"])
    ).hexdigest()


def commitment(job):
    return hashlib.sha256(
        json.dumps(job, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def guard(job):
    """Bind to the live stage generation and signed outcome before funding."""
    terms = bytes.fromhex(job["terms"])
    assert (
        len(terms) == 376
        and keccak.new(digest_bits=256, data=b"DRGXC/TERMS/v1" + terms).hexdigest()
        == job["intent"]
    )
    assert (
        str(
            Pubkey.find_program_address(
                [b"JSP2REV1", bytes.fromhex(job["intent"])], Pubkey.from_bytes(PROGRAM)
            )[0]
        )
        == job["marker"]
    )
    assert rpc("getGenesisHash") == job["genesis"] and job["program"] == enc(PROGRAM)
    image = account(job["stage"])
    assert image != "-" and image[:32] == PROGRAM
    data = image[32:]
    assert data[:8] == b"DRGROW01" and data[8:40] == dec(job["writer"])
    assert data[73] == 0 and data[75] == 2
    assert (
        data[88:120] == dec(job["reserve"])
        and struct.unpack_from("<Q", data, 120)[0] == job["deadline"]
    )
    assert balance(job["stage"]) == job["line"] + 25000 and balance(job["reserve"]) == 0
    marker = account(job["marker"], "finalized")
    assert marker[:40] == PROGRAM + b"JSP2REV1" and marker[40:72].hex() == job["intent"]
    assert marker[72] == 1 and marker[81:113] == dec(job["sponsor"])
    length, written = struct.unpack_from("<II", data, 76)
    assert 509 <= written <= length
    return written == length


def observe_wallet(wallet, job, ready):
    def spent(query):
        address = Pubkey.find_program_address(
            [b"JSP2NUL1", dec(job["pool"]), bytes.fromhex(query[1:])],
            Pubkey.from_bytes(PROGRAM),
        )[0]
        return "0" if account(str(address)) == "-" else "1"

    if not ready:
        assert wallet._answer("recovered-unspent", spent) == "unspent"
        return
    payer, onward = map(dec, [job["recipient"], job["onward"]])
    block = dec(
        rpc("getLatestBlockhash", {"commitment": "confirmed"})["value"]["blockhash"]
    )
    signature = bytes.fromhex(wallet._answer(block.hex()))
    msg = (
        bytes([1, 0, 1, 3])
        + payer
        + onward
        + bytes(32)
        + block
        + bytes([1, 2, 2, 0, 1, 12])
        + struct.pack("<IQ", 2, 1_000_000)
    )
    post_signed((b"\1" + signature + msg).hex(), [])
    assert (
        balance(job["onward"]) == 1_000_000
        and balance(job["recipient"]) == NET - 1_005_000
    )
    assert wallet._answer("spent", spent) == "unavailable"


def lean_quote(job, ready, payment=False):
    binary = os.environ.get("RECOVERY_LEAN")
    if not binary:
        return None
    mode = (
        "guarantee"
        if ready is None and payment
        else "reserve"
        if ready is None
        else "pay"
        if payment
        else "sweep"
    )
    response = subprocess.run(
        [
            binary,
            mode,
            str(int(bool(ready))),
            str(slot()),
            str(job["deadline"]),
            "36",
            "2",
            str(BUDGET),
        ],
        text=True,
        timeout=10,
        stdout=subprocess.PIPE,
        check=False,
    )
    reply = response.stdout.strip()
    if response.returncode not in (0, 1):
        raise ValueError("Lean receiver failed")
    if reply.startswith("blocked "):
        raise ValueError(reply)
    tag, amount = reply.split()
    if tag != "accepted":
        raise ValueError(reply)
    return int(amount)


def need(job, ready, *, payment=False):
    compiled = lean_quote(job, ready, payment)
    if compiled is not None:
        return compiled - FEE
    return quote(
        job_id(job),
        complete=ready,
        now=slot(),
        deadline=job["deadline"],
        fee=FEE,
        floor=FLOOR,
        rent=RENT,
        payment=payment,
    )


def execute(job, backup, amount):
    ready = guard(job)
    assert amount == need(job, ready, payment=ready) + FEE
    stage, sponsor = job["stage"], job["sponsor"]
    pre = balance(sponsor)
    backing = balance(job["pool"])
    assert balance(job["recipient"]) == 0
    stats = []
    signatures = []
    paid = False
    with child(
        os.environ["ROW_STAGE_TEST_BINARY"], "agave_wallet::recovery::actor"
    ) as actor:
        key = message(actor, "key")
        send(
            actor,
            "detached",
            job["program"],
            dec(job["genesis"]),
            stage,
            job["writer"],
            sponsor,
            job["deadline"],
            job["recipient"],
            str(not ready).lower(),
        )
        for line in actor.stdout:
            if not line.startswith("@"):
                continue
            op, _, arg = line[1:].strip().partition(" ")
            if op == "account":
                send(actor, account(arg))
            elif op == "checked":
                assert not paid and guard(job) == ready
                assert need(job, ready, payment=ready) + FEE == amount
                uid = job_id(job)
                try:
                    sig = backup.fund(uid, key, amount - FEE, probe=False)
                except LostAck:
                    # The signed transfer may already have landed. Keep
                    # the hold, poll for the same signature and retry it.
                    sig = backup.fund(uid, key, amount - FEE, probe=False)
                    print("reconciled lost funding ACK", uid[:12], flush=True)
                assert backup.fund(uid, key, amount - FEE, probe=False) == sig
                assert balance(key) == amount - FEE
                paid = True
                send(actor, "funded")
            elif op == "hash":
                send(
                    actor,
                    rpc("getLatestBlockhash", {"commitment": "confirmed"})["value"][
                        "blockhash"
                    ],
                )
            elif op == "post":
                assert paid
                send(actor, post_signed(arg, stats))
                signatures.append(enc(bytes.fromhex(arg)[1:65]))
            elif op == "probe":
                send(actor, "ok")
            elif op == "slot":
                send(actor, slot())
            elif op == "wait":
                assert int(arg) == job["deadline"]
                limit = time.monotonic() + max(30, int(arg) - slot() + 10)
                while slot() < int(arg):
                    if time.monotonic() > limit:
                        raise TimeoutError("expired lease not reached")
                    time.sleep(0.25)
                send(actor, slot())
            elif op == "finished":
                assert len(stats) == int(arg) + (1 if ready else 0)
                break
            else:
                raise RuntimeError(op)
        else:
            raise RuntimeError("missing completion")
    assert all(fee == FEE for _, _, fee in stats)
    assert balance(stage) == balance(job["reserve"]) == 0
    assert balance(sponsor) == pre + job["line"] + (54_000 if ready else 10_000)
    assert balance(job["pool"]) == backing - (AMOUNT if ready else 0)
    assert balance(job["recipient"]) == (NET if ready else 0)
    print(
        "closed",
        uid[:12],
        "paid" if ready else "cleanup only",
        len(stats),
        "packets",
        amount,
        "consumed",
        flush=True,
    )
    # Bind the release to the funded request, confirmed funding and the
    # actual last two operations (sweep or spend followed by recall).
    receipt = hashlib.sha256(
        b"exit/terminal/v1"
        + bytes.fromhex(commitment(job))
        + dec(sig)
        + dec(signatures[-2])
        + dec(signatures[-1])
    ).hexdigest()
    return sig, receipt


def prepare(stack, bank, mint, mode, offer):
    service = Recovery(mode, rpc, balance, account)
    try:
        with reverse_origin() as origin:
            result = _exercise(bank, origin, mint, service, retain=stack, offer=offer)
            assert service.actor is None and bank.poll() == 0
            return result
    finally:
        service.stop()


class LostAck(TimeoutError):
    pass


def run(work, stack):
    binary = os.environ["ROW_STAGE_TEST_BINARY"]
    os.environ["AGAVE_DETACH"] = "1"
    os.environ["AGAVE_RECOVERY"] = "partial"
    first = stack.enter_context(child(binary, "agave_wallet::bank"))
    mint = message(first, "mint")
    os.environ["AGAVE_RECOVERY"] = "detached"
    second = stack.enter_context(child(binary, "agave_wallet::bank"))
    other = message(second, "mint")
    purse = Rescue(work, BUDGET + FLOOR)
    stack.callback(purse.close)
    genesis_account = Path(work) / "other.json"
    genesis_account.write_text(
        json.dumps(
            {
                "pubkey": other,
                "account": {
                    "lamports": 5_000_000_000,
                    "data": ["", "base64"],
                    "owner": "1" * 32,
                    "executable": False,
                    "rentEpoch": 0,
                    "space": 0,
                },
            }
        )
    )
    stack.enter_context(
        validator(
            work,
            mint,
            [*purse.validator_args, "--account", other, str(genesis_account)],
        )
    )
    assert rpc("getMinimumBalanceForRentExemption", 0) == FLOOR
    assert rpc("getMinimumBalanceForRentExemption", 8) == RENT
    dropped = []

    def transport(method, *args):
        result = rpc(method, *args)
        if method == "sendTransaction" and not dropped:
            dropped.append(result)
            raise LostAck()
        return result

    purse.bind(transport, dec(rpc("getGenesisHash")))
    scope = rpc("getGenesisHash") + ":" + purse.address
    path = Path(work) / "book.sqlite"
    book = Book(path, scope=scope, capacity=BUDGET)
    offered = {}

    def offer(job):
        maximum = need(job, None) + FEE
        offered[job_id(job)] = maximum
        if len(offered) == 1:
            assert book.reserve(job_id(job), commitment(job), maximum) == "reserved"
        else:
            try:
                book.reserve(job_id(job), commitment(job), maximum)
            except ValueError as e:
                assert str(e) == "insufficient capacity", e
            else:
                raise AssertionError("double allocation")
            print(
                "second worst-case reservation refused",
                book.available(),
                "left",
                flush=True,
            )

    wa, a = prepare(stack, first, mint, "partial", offer)
    wb, b = prepare(stack, second, other, "detached", offer)
    assert first.poll() == second.poll() == 0 and a["pool"] == b["pool"]
    print("both sponsors exited, both writers gone", flush=True)
    assert not guard(a) and guard(b)
    book = Book.open_existing(path, scope=scope, capacity=BUDGET)
    assert book.reserve(job_id(a), commitment(a), offered[job_id(a)]) == "replay"
    for wallet, job in [(wa, a), (wb, b)]:
        maximum = offered[job_id(job)]
        complete = guard(job)
        if complete:
            assert book.reserve(job_id(job), commitment(job), maximum) == "reserved"
        else:
            try:
                need(job, False, payment=True)
            except ValueError:
                pass
            else:
                raise AssertionError("cleanup represented as payment")
        pay, clean = assess(
            job_id(job),
            complete=complete,
            slot=slot(),
            deadline=job["deadline"],
            available=maximum,
            held=("stage", "operator", "fund"),
        )
        decision = pay if complete else clean
        assert decision.outcome == "possible"
        print(
            "recovery plan",
            decision.obligation,
            decision.backup,
            "pay blockers",
            pay.missing,
            flush=True,
        )
        amount = need(job, complete, payment=complete) + FEE
        assert amount == decision.backup
        assert (
            amount <= maximum and amount == need(job, complete, payment=complete) + FEE
        )
        before = purse.remaining
        sig, receipt = execute(job, purse, amount)
        assert before - purse.remaining == amount
        if not complete:
            assert dropped == [sig]
        assert (
            book.release(job_id(job), commitment(job), receipt, retired=amount)
            == "released"
        )
        book = Book.open_existing(path, scope=scope, capacity=BUDGET)
        assert (
            book.release(job_id(job), commitment(job), receipt, retired=amount)
            == "replay"
        )
        assert book.available() == purse.remaining - FLOOR
        observe_wallet(wallet, job, complete)
    assert purse.remaining == FLOOR and book.available() == 0
    print(
        "reconciled",
        purse.spent,
        "spent, floor",
        purse.remaining,
        "two wallets reopened",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    with tempfile.TemporaryDirectory(prefix="departure-") as work, ExitStack() as stack:
        run(work, stack)
