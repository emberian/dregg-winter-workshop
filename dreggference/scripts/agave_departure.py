"""Two real, local, funded wallet jobs. Start with an exclusive rescue purse."""

import hashlib
import json
import os
import signal
import struct
import subprocess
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


def prepare_actor(stack, job):
    """Require both operators to validate their assigned stage before signing."""
    ready = guard(job)
    stage, sponsor = job["stage"], job["sponsor"]
    actor = stack.enter_context(child(
        os.environ["ROW_STAGE_TEST_BINARY"], "agave_wallet::recovery::actor"
    ))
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
            assert guard(job) == ready
            return actor, key
        else:
            raise RuntimeError(op)
    raise RuntimeError("actor did not check the assigned stage")


def execute(job, backup, amount, restart, latest_start, prepared):
    ready = guard(job)
    assert amount == need(job, ready, payment=ready) + FEE
    stage, sponsor = job["stage"], job["sponsor"]
    pre = balance(sponsor)
    backing = balance(job["pool"])
    assert balance(job["recipient"]) == 0
    stats = []
    signatures = []
    actor, key = prepared
    assert guard(job) == ready
    assert need(job, ready, payment=ready) + FEE == amount
    uid = job_id(job)
    dispatch = slot()
    if ready:
        assert dispatch <= latest_start
    try:
        sig = backup.fund(uid, key, amount - FEE, probe=False)
    except LostAck:
        backup, sig = restart(job, key, amount)
        assert guard(job) == ready
        assert need(job, ready, payment=ready) + FEE == amount
    assert backup.fund(uid, key, amount - FEE, probe=False) == sig
    assert balance(key) == amount - FEE
    send(actor, "funded")
    for line in actor.stdout:
        if not line.startswith("@"):
            continue
        op, _, arg = line[1:].strip().partition(" ")
        if op == "account":
            send(actor, account(arg))
        elif op == "hash":
            send(
                actor,
                rpc("getLatestBlockhash", {"commitment": "confirmed"})["value"][
                    "blockhash"
                ],
            )
        elif op == "post":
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
    statuses = rpc("getSignatureStatuses", [sig, *signatures])["value"]
    assert len(statuses) == len(signatures) + 1
    assert all(s and s["err"] is None for s in statuses)
    slots = [s["slot"] for s in statuses]
    assert slots == sorted(slots) and slots[-1] >= job["deadline"]
    if ready:
        assert slots[-2] < job["deadline"]
    return backup, sig, receipt, (dispatch, slots)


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


def reconcile(work, address, genesis, head, uid, digest, key, amount):
    """Cold reconciliation with no payer key, original wire or ACK in the input."""
    book = Book.open_existing(
        Path(work) / "book.sqlite", scope=genesis + ":" + address, capacity=BUDGET
    )
    assert book.reserve(uid, digest, amount) == "replay" and book.available() == 0
    backup = Rescue.reopen(
        work, address=address, capital=BUDGET + FLOOR,
        genesis=dec(genesis), head=head, rpc=rpc,
    )
    assert backup.process is None
    try:
        backup.fund(uid, key, amount - FEE + 1, probe=False)
    except ValueError as e:
        assert str(e) == "changed assignment"
    else:
        raise AssertionError("changed recovery amount accepted")
    sig = backup.fund(uid, key, amount - FEE, probe=False)
    assert head != backup.head and backup.remaining >= FLOOR
    assert book.reserve(uid, digest, amount) == "replay"
    return backup.head, sig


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
    prior_address = purse.address
    prior_genesis = rpc("getGenesisHash")
    pending_head = None
    cut_index = int(os.environ.get("RESCUE_CUT", "0"))
    assert cut_index in (0, 1)

    def transport(method, *args):
        nonlocal pending_head
        cut = method == "sendTransaction" and len(purse.receipts) == cut_index and not dropped
        if cut:
            # Receiver pin is captured synchronously before network dispatch.
            pending_head = purse.head
        result = rpc(method, *args)
        if cut:
            dropped.append(result)
            raise LostAck()
        return result

    def restart(job, key, amount):
        assert pending_head and len(dropped) == 1
        purse.process.kill()
        assert purse.process.wait(timeout=5) == -signal.SIGKILL
        purse.close()
        pins = [work, prior_address, prior_genesis, pending_head,
                job_id(job), commitment(job), key, amount]
        # This subprocess neither inherits signer descriptors nor receives
        # the wire from the surviving test controller.
        reply = subprocess.check_output(
            [sys.executable, "-B", str(Path(__file__).resolve()), "--reconcile"],
            input=json.dumps(pins), text=True, timeout=30, env={},
        )
        head, sig = json.loads(reply)
        assert dropped == [sig]
        recovered = Rescue.reopen(
            work, address=prior_address, capital=BUDGET + FLOOR,
            genesis=dec(prior_genesis), head=head, rpc=rpc,
        )
        stack.callback(recovered.close)
        assert recovered.process is None
        assert recovered.remaining == balance(prior_address) >= FLOOR
        print("lost funding ACK, signer killed, cold controller reconciled exact signature",
              job_id(job)[:12], flush=True)
        return recovered, sig

    purse.bind(transport, dec(prior_genesis))
    enrollment_head = purse.head
    scope = prior_genesis + ":" + prior_address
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
    snapshot = os.environ.get("DEPARTURE_SNAPSHOT")
    if os.environ.get("DEPARTURE_COMPILER") or snapshot:
        jobs = []
        for job in (a, b):
            ready = guard(job)
            jobs.append((
                job_id(job), commitment(job), ready, job["deadline"],
                need(job, ready, payment=ready) + FEE, offered[job_id(job)],
            ))
        args = (scope, purse.remaining, FLOOR, slot(), jobs, book.available())
        if snapshot:
            # Diagnostic inputs only. Never resume a reservation from a snapshot.
            with open(snapshot, "x") as f:
                json.dump(args, f)
        if os.environ.get("DEPARTURE_COMPILER"):
            from departure import decide

            decide(*args)
    # This controller commits to cleanup for the abandoned partial stage.
    # Fence the whole pair before the first irrevocable transfer, including
    # the funds only the second operator can use. A quote alone holds nothing.
    assert not guard(a) and guard(b)
    first_hold = (job_id(a), commitment(a), need(a, False) + FEE)
    second_hold = (job_id(b), commitment(b), need(b, True, payment=True) + FEE)
    prior = offered[job_id(a)]
    assert book.bind_pair(first_hold, second_hold, previous=prior) == "bound"
    book = Book.open_existing(path, scope=scope, capacity=BUDGET)
    assert book.bind_pair(first_hold, second_hold, previous=prior) == "replay"
    assert book.available() == 0
    try:
        book.reserve("competing", "other", 1)
    except ValueError as exc:
        assert str(exc) == "insufficient capacity"
    else:
        raise AssertionError("competing allocation after handoff")
    print("paired reservations recovered; competing lamport refused", flush=True)
    actors = [prepare_actor(stack, job) for job in (a, b)]
    assignments = [(hold[0], key, hold[2] - FEE)
                   for hold, (_, key) in zip((first_hold, second_hold), actors)]
    assert guard(b) and not guard(a)
    purse.precommit(*assignments)
    assert purse.pending and purse.queued and not purse.receipts
    print("two checked actors, both transfers durable before dispatch", flush=True)
    for index, (job, hold) in enumerate([(a, first_hold), (b, second_hold)]):
        maximum = hold[2]
        complete = guard(job)
        assert complete == (job is b) and hold[:2] == (job_id(job), commitment(job))
        assert book.reserve(*hold) == "replay"
        if not complete:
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
        purse, sig, receipt, timing = execute(job, purse, amount, restart, pay.latest_start, actors[index])
        dispatch, slots = timing
        assert before - purse.remaining == amount
        if index == cut_index:
            assert dropped == [sig] and purse.process is None
        if complete:
            print(
                "handoff slots",
                json.dumps(dict(
                    modeled_cleanup=forecast, cleanup_confirmed=closed,
                    handoff_delay=dispatch - closed, dispatched=dispatch,
                    latest_start=pay.latest_start, slack=pay.latest_start - dispatch,
                    funded=slots[0], spent=slots[-2], deadline=job["deadline"],
                    recalled=slots[-1],
                ), sort_keys=True),
                flush=True,
            )
        else:
            forecast, closed = clean.ready_by, slots[-1]
        assert (
            book.release(job_id(job), commitment(job), receipt, retired=amount)
            == "released"
        )
        book = Book.open_existing(path, scope=scope, capacity=BUDGET)
        assert (
            book.release(job_id(job), commitment(job), receipt, retired=amount)
            == "replay"
        )
        assert book.available() == purse.remaining - FLOOR - (0 if complete else second_hold[2])
    # Opening the first wallet can consume much of the second job's slack.
    # Both browsers can check the independently confirmed effects later.
    observe_wallet(wa, a, False)
    observe_wallet(wb, b, True)
    assert purse.remaining == FLOOR and book.available() == 0
    landed = rpc("getSignaturesForAddress", prior_address, {"commitment": "confirmed"})
    assert len(landed) == 2 and all(tx["err"] is None for tx in landed)
    assert {tx["signature"] for tx in landed} == set(purse.receipts.values())
    try:
        Rescue.reopen(work, address=prior_address, capital=BUDGET + FLOOR,
                      genesis=dec(prior_genesis), head=enrollment_head, rpc=rpc)
    except ValueError as exc:
        assert "disagrees with live purse" in str(exc)
    else:
        raise AssertionError("stale enrollment recovered the original capital")
    print("pre-debit snapshot refused against confirmed purse", flush=True)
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
    if sys.argv[1:] == ["--reconcile"]:
        print(json.dumps(reconcile(*json.load(sys.stdin))))
        sys.exit(0)
    with tempfile.TemporaryDirectory(prefix="departure-") as work, ExitStack() as stack:
        run(work, stack)
