"""Private Agave validator, WebAuthn test wallet and funded Osaka vault.
The publisher trusts local finalized RPC reads, without a consensus proof.
"""

import base64
import hashlib
import http.client
import json
import os
import subprocess
import tempfile
import time
from contextlib import contextmanager, nullcontext
from pathlib import Path

from reverse_order import child, message, send
from reverse_origin import reverse_origin
from reverse_wallet import Recipient

PROGRAM = hashlib.sha256(b"dww/private/settlement/E").digest()
NET = 11_000_000
EXIT_FEE = 2_700_000
AMOUNT = NET + EXIT_FEE
alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def enc(data):
    n = int.from_bytes(data, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = alphabet[r] + s
    return "1" * (len(data) - len(data.lstrip(b"\0"))) + s


def dec(s):
    n = 0
    for char in s:
        n = 58 * n + alphabet.index(char)
    return bytes(len(s) - len(s.lstrip("1"))) + n.to_bytes(
        (n.bit_length() + 7) // 8, "big"
    )


def rpc(method, *params):
    conn = http.client.HTTPConnection("127.0.0.1", 18892, timeout=4)
    try:
        conn.request(
            "POST",
            "/",
            json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}),
            {"Content-Type": "application/json"},
        )
        reply = json.load(conn.getresponse())
        if "error" in reply:
            raise RuntimeError(reply["error"])
        return reply["result"]
    finally:
        conn.close()


def balance(key):
    return rpc("getBalance", key, {"commitment": "confirmed"})["value"]


def account(key, commitment="confirmed"):
    a = rpc("getAccountInfo", key, {"commitment": commitment, "encoding": "base64"})[
        "value"
    ]
    if not a:
        return "-"
    assert not a["executable"]
    return dec(a["owner"]) + base64.b64decode(a["data"][0], validate=True)


def run(bank, origin, mint):
    recovery = None
    if mode := os.environ.get("AGAVE_RECOVERY"):
        from agave_recovery import Recovery

        assert mode in ("partial", "last", "full", "handoff")
        recovery = Recovery(mode, rpc, balance, account)
    try:
        _exercise(bank, origin, mint, recovery)
    finally:
        if recovery:
            recovery.stop()


def post_signed(data, stats):
    wire = bytes.fromhex(data)

    sig = rpc(
        "sendTransaction",
        base64.b64encode(wire).decode(),
        {"encoding": "base64", "preflightCommitment": "confirmed"},
    )
    assert sig == enc(wire[1:65])
    for _ in range(300):
        status = rpc("getSignatureStatuses", [sig])["value"][0]
        if status and status["confirmationStatus"] in ("confirmed", "finalized"):
            assert not status["err"], status
            meta = rpc("getTransaction", sig, {"commitment": "confirmed"})["meta"]
            stats.append((len(wire), meta["computeUnitsConsumed"], meta["fee"]))
            if len(stats) % 25 == 0:
                print("confirmed", len(stats), flush=True)
            return "ok"
        time.sleep(0.05)
    raise TimeoutError("transaction not confirmed")


def _exercise(bank, origin, mint, recovery, *, retain=None, offer=None):
    genesis = dec(rpc("getGenesisHash"))
    rent = rpc("getMinimumBalanceForRentExemption", 8)
    send(bank, PROGRAM, genesis, rent)

    stats = []
    net = []
    stage = {}

    def post(data):
        return post_signed(data, stats)

    job = {}

    def handle(bank, tag):
        for line in bank.stdout:
            if not line.startswith("@"):
                continue
            op, _, arg = line[1:].strip().partition(" ")
            if op == tag:
                return arg
            if op == "account":
                image = account(arg)
                if (
                    "locked" not in stage
                    and image != "-"
                    and image[32:40] == b"DRGROW01"
                ):
                    if recovery and recovery.partial:
                        assert 32 < len(image) <= stage["bytes"] + 32
                    else:
                        assert len(image) == stage["bytes"] + 32
                    stage["locked"] = balance(arg)
                send(bank, image)
            elif op == "hash":
                send(
                    bank,
                    rpc("getLatestBlockhash", {"commitment": "confirmed"})["value"][
                        "blockhash"
                    ],
                )
            elif op == "slot":
                send(bank, rpc("getSlot", {"commitment": "confirmed"}))
            elif op == "rent":
                stage["line"] = rpc("getMinimumBalanceForRentExemption", int(arg))
                stage["bytes"] = int(arg)
                send(bank, stage["line"])
            elif op == "recall":
                reserve, writer, closer = arg.split()
                assert balance(reserve) == stage["line"]
                stage["writer_delta"] = balance(writer) - 10_000_000
                stage["closer_delta"] = balance(closer) - 10_000_000
                send(bank, "ok")
            elif op == "post":
                send(bank, post(arg))
            elif op == "net":
                net.extend(arg.split())
                assert balance(net[0]) == NET and balance(net[1]) == 0
            elif recovery:
                if op == "upload" and retain is not None:
                    # These fields are fixed before releasing the first upload.
                    job.update(
                        genesis=rpc("getGenesisHash"),
                        intent=origin.id.hex(),
                        marker=key,
                        pool=pool,
                        terms=terms.hex(),
                        line=stage["line"],
                        stage=recovery.addr,
                        writer=recovery.writer,
                        sponsor=mint,
                        deadline=recovery.deadline,
                        reserve=recovery.reserve,
                        program=enc(PROGRAM),
                    )
                    offer(job)
                recovery.dispatch(bank, op, arg, stage, handle, post)
            else:
                raise RuntimeError(op)
        raise RuntimeError("bank stopped before " + tag)

    scope = handle(bank, "scope")
    session = Recipient(scope, PROGRAM.hex(), AMOUNT, legacy_agave=True)
    with (
        session if retain is None else nullcontext(retain.enter_context(session))
    ) as wallet:
        wallet.issue(bank)
        invoice = bytes.fromhex(message(bank, "invoice"))
        assert len(invoice) == 169 and invoice[9:41] == bytes.fromhex(scope)
        assert int.from_bytes(invoice[41:49], "little") == AMOUNT

        def marker(intent):
            send(bank, intent)
            return bytes.fromhex(message(bank, "marker"))

        terms = origin.prepare(
            bytes.fromhex(scope),
            origin.digest(invoice),
            invoice[105:137],
            AMOUNT,
            int(time.time()) + 600,
            PROGRAM,
            genesis,
            marker,
        )
        origin.fund(terms)
        origin.check(1)
        send(bank, terms, origin.payout)
        record, pool, log = handle(bank, "filled").split()
        key = enc(origin.account[64:])
        for _ in range(300):
            a = account(key, "finalized")
            if a != "-":
                break
            time.sleep(0.1)
        assert a != "-" and a[:32] == PROGRAM
        cp = origin.account + a[32:]
        assert cp.hex() == record and cp[145:177] == dec(mint)
        assert account(log, "finalized")[-64:] == invoice[105:]
        backing = balance(pool)
        result = origin.finish(cp)
        assert result["solver_delta"] == origin.principal
        print("locally finalized fill paid", result["solver_delta"], flush=True)
        pre_service = balance(mint)
        send(bank, "paid")
        partial = recovery is not None and recovery.partial
        if retain is not None:
            recipient, onward = wallet.prepare(bank, send, handle)
            job.update(
                recipient=enc(bytes.fromhex(recipient)),
                onward=enc(bytes.fromhex(onward)),
            )
            assert handle(bank, "detached").split() == [job["recipient"], job["onward"]]
            assert bank.wait(timeout=8) == 0 and recovery.actor is None
            return wallet, job
        wallet.withdraw(bank, send, handle, interrupted=partial)
        if recovery:
            assert not balance(recovery.reserve) and not balance(recovery.addr)
            assert account(key) == a
            assert balance(pool) == backing - (0 if partial else AMOUNT)
            assert [probe[0] for probe in recovery.probes] == (
                ["keeper"] if partial else ["writer", "closer"]
            )
            assert all(fee == 5000 for _, _, fee in stats)
            if not partial:
                assert (
                    balance(net[1]) == 1_000_000 and balance(net[0]) == NET - 1_005_000
                )
            # Exclude service floats when calculating sponsor profit.
            expected = 25000 - 15000 - 3 * 5000 if partial else 54000 - 5 * 5000
            if recovery.handoff:
                expected -= 5000
            assert (
                balance(mint) - pre_service + sum(recovery.initial.values()) == expected
            )
            print(
                json.dumps(
                    {
                        "partial": partial,
                        "stage": stage,
                        "starting": recovery.initial,
                        "probes": recovery.probes,
                        "transactions": len(stats),
                        "limits": recovery.limits,
                        "pool_debit": backing - balance(pool),
                        "sponsor_change": balance(mint) - pre_service,
                    }
                )
            )
            return
        assert balance(pool) == backing - AMOUNT
        assert balance(net[1]) == 1000000 and balance(net[0]) == NET - 1005000
        assert account(key) == a
        # Exclude the 10M temporary float assigned to each service key.
        stage["sponsor_delta"] = balance(mint) - pre_service + 20_000_000
        writes = (int(net[2]) + 509 + 982) // 983
        assert stage["sponsor_delta"] == 54_000 - 2 * 5000
        assert stage["writer_delta"] == 540_000 - (1 + writes) * 5000
        assert stage["closer_delta"] == 2_106_000 - 2 * rent - int(net[3]) * 5000
        assert all(
            stage[role + "_delta"] >= 0 for role in ("sponsor", "writer", "closer")
        )
        assert len(stats) == 5 + writes + int(net[3])
        sizes, cu, fees = zip(*stats)
        print(
            json.dumps(
                {
                    "stage": stage,
                    "transactions": len(stats),
                    "bytes": sum(sizes),
                    "peak_bytes": max(sizes),
                    "cu": sum(cu),
                    "peak_cu": max(cu),
                    "fees": sum(fees),
                    "proof": int(net[2]),
                    "turns": int(net[3]),
                    "net": NET,
                    "exit_fee": EXIT_FEE,
                    "onward": 1000000,
                    "solver_wei": result["solver_delta"],
                    "controls": len(result["rejected"]),
                }
            )
        )


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    with (
        tempfile.TemporaryDirectory(prefix="agave-wallet-") as work,
        child(os.environ["ROW_STAGE_TEST_BINARY"], "agave_wallet::bank") as bank,
        reverse_origin() as origin,
    ):
        mint = message(bank, "mint")
        with validator(work, mint):
            run(bank, origin, mint)


@contextmanager
def validator(work, mint, extra=()):
    lib = Path(work) / "loopback.so"
    src = Path(__file__).resolve().parents[2] / "consensus/agave/loopback.c"
    subprocess.run(["gcc", "-shared", "-fPIC", src, "-ldl", "-o", lib], check=True)
    with (Path(work) / "run.log").open("w+") as log:
        validator = subprocess.Popen(
            [
                "solana-test-validator",
                "--alpenglow",
                "--quiet",
                "--ledger",
                work + "/ledger",
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                "18892",
                "--faucet-port",
                "19892",
                "--gossip-port",
                "21492",
                "--dynamic-port-range",
                "21000-21100",
                "--mint",
                mint,
                "--bpf-program",
                enc(PROGRAM),
                os.environ["DSIG_SOLANA_SBF_SO"],
                *extra,
            ],
            stdout=log,
            stderr=log,
            env=dict(os.environ, LD_PRELOAD=str(lib)),
        )
        try:
            for _ in range(180):
                if validator.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(
                        log.read()[-1000:]
                        + "".join(
                            p.read_text()[-1800:]
                            for p in (Path(work) / "ledger").glob("validator*.log")
                        )
                    )
                try:
                    if rpc("getSlot", {"commitment": "confirmed"}) > 1:
                        break
                except OSError:
                    pass
                time.sleep(0.2)
            assert balance(mint) > 0
            yield
        finally:
            validator.terminate()
            validator.wait(timeout=25)


if __name__ == "__main__":
    main()
