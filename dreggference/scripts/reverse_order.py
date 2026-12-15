"""Local EVM → JSP2 order. Run with DSIG_SOLANA_SBF_SO and a built row_stage test.

The local controller models a trusted chain reader. A separate maker exits
without the funding receipt. Each recovery uses only its encrypted payment
book, an independent book unlock, the invoice commitment and chain reads.
"""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import json
import os
from pathlib import Path
import secrets
import subprocess
import time

from reverse_origin import reverse_origin
from reverse_solver import solve, check_payment
from reverse_wallet import Recipient

EXIT_FEE = 2_000_000
FUND_GAS = 400_000


@dataclass(frozen=True)
class OrderPrice:
    """Illustrative private quote. All conversions are exact integer amounts."""
    net: int
    rate: int
    service: int
    cap: int

    @property
    def gross(self):
        return self.net + EXIT_FEE

    @property
    def escrow(self):
        return self.gross * self.rate + self.service

    def check(self):
        # The local solver starts with 100M. Onward proof of control
        # spends 1M, plus its signature and the address rent threshold.
        if not 2_000_000 <= self.net <= 80_000_000:
            raise ValueError("net outside local signer liquidity or onward spend range")
        if not (0 < self.rate < 2**64 and 0 < self.service < 2**64):
            raise ValueError("rate and solver payment must be positive u64 amounts")
        if self.gross + self.service // self.rate >= 2**64:
            raise ValueError("solver spending limit exceeds u64")
        if not self.escrow + FUND_GAS <= self.cap < 2**128:
            raise ValueError("debit cap cannot cover escrow and gas")



@contextmanager
def process(cmd, **kwargs):
    with subprocess.Popen(cmd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, **kwargs) as child:
        try:
            yield child
            child.stdin.close()
            if child.wait(timeout=30):
                raise RuntimeError(f"{cmd[0]} exited with {child.returncode}")
        finally:
            if child.poll() is None:
                child.kill()


def send(child, *items):
    for value in items:
        print(value.hex() if isinstance(value, bytes) else value, file=child.stdin)
    child.stdin.flush()


def message(bank, tag):
    # Ignore libtest progress, never infer success from its exit code alone.
    for line in bank.stdout:
        if line.startswith("@"):
            actual, _, data = line.strip().partition(" ")
            if actual != "@" + tag:
                raise RuntimeError(f"expected {tag}, got {actual}")
            return data
    raise RuntimeError(f"bank closed before {tag}")


def child(test, name):
    return process([test, "--ignored", "--exact", name, "--nocapture"])


def run(test, branches, price):
    price.check()
    with child(test, "reverse_order") as bank, reverse_origin() as deployment:
        scope, program, genesis, cold_cost = message(bank, "bank").split()
        if price.service // price.rate < int(cold_cost):
            raise ValueError("quote cannot cover the first solver's rent and signature")
        send(bank, len(branches))
        for i, branch in enumerate(branches):
            origin = deployment if not i else deployment.sibling(maker=5+i, solver=8)
            origin.price = price
            origin.principal = price.escrow
            with Recipient(scope, program, price.gross) as wallet:
                exercise(test, bank, origin, scope, program, genesis, branch, wallet)
            assert origin.wrapper == deployment.wrapper and not deployment.active


def fund(test, maker, origin, scope, program, genesis, wallet):
    price = origin.price
    billing = "row_reverse_order::named_fixture::billing"
    with child(test, billing) as issuer:
        send(maker, program, genesis, message(issuer, "issuer"))
        payer = message(maker, "payer")
        send(issuer, program, genesis, price.gross, payer)
        descriptor = wallet.issue(issuer)
        sealed = message(issuer, "sealed")
    send(maker, price.gross, descriptor, sealed)
    pin, cm = map(bytes.fromhex, message(maker, "approved").split())

    def pda(intent):
        send(maker, intent)
        return bytes.fromhex(message(maker, "pda"))

    now = max(int(time.time()), origin.timestamp())
    expiry = now + 3600
    terms = origin.prepare(bytes.fromhex(scope), pin, cm, price.gross, expiry,
                           bytes.fromhex(program), bytes.fromhex(genesis), pda)
    send(maker, terms, origin.chain_id, origin.vault, origin.pool_id, origin.maker,
         origin.wrapper, origin.spine, origin.grace, price.rate, price.service, price.cap, FUND_GAS,
         origin.payout, now, expiry, origin.escrow())
    approved, gas_price = message(maker, "authorize").split()
    gas_price = int(gas_price)
    if bytes.fromhex(approved) != terms or gas_price != (price.cap-price.escrow)//FUND_GAS:
        raise RuntimeError("wallet did not approve this escrow and funding ceiling")
    base_fee = int(origin.rpc("eth_getBlockByNumber", "pending", False)["baseFeePerGas"], 16)
    if base_fee > gas_price:
        raise ValueError("pending base fee exceeds approved funding price")
    origin.fund(terms, funding_limit=(FUND_GAS, gas_price))
    assert origin.costs["fund"]["debit_wei"] <= price.cap
    return cm


def exercise(test, bank, origin, scope, program, genesis, branch, wallet):
    unlock = secrets.token_bytes(32)
    with child(test, "row_reverse_order::maker") as maker:
        send(maker, unlock)
        book = message(maker, "book")
        cm = fund(test, maker, origin, scope, program, genesis, wallet)
    # No receipt or post-funding state ever reaches the maker.
    recovery = []

    def resume(block="latest", *, drop=False, terminal=False):
        with child(test, "row_reverse_order::resume") as payer:
            send(payer, book, unlock, program, genesis, cm)
            intent, saved = message(payer, "read").split()
            assert bytes.fromhex(intent) == origin.id
            assert saved == ("terminal" if terminal else "pending")
            header, escrow, deadline, pin = origin.observation(bytes.fromhex(intent), block)
            origin.verify_route(bytes.fromhex(scope), bytes.fromhex(program),
                                bytes.fromhex(genesis), block=header["number"])
            send(payer, origin.chain_id, origin.vault, origin.pool_id, origin.wrapper,
                 int(header["timestamp"], 16), escrow, deadline, pin)
            if drop:
                # No reply read or acknowledgement. Leave the book intact.
                send(payer, "lost")
                recovery.append("reply_lost")
                return
            action, *args = message(payer, "action").split()
            recovery.append(action)
            if terminal:
                send(payer, "ack")
            return action, args

    action, (terms, invoice, payout) = resume()
    assert action == "destination" and bytes.fromhex(terms) == origin.terms
    send(bank, terms, invoice, payout, branch)
    solver = solve(bank, origin, send, message)
    checkpoint, *others = map(bytes.fromhex, message(bank, "checkpoint").split())

    def before_collect():
        # Replay the pending timer from the exact request block, then
        # recover again while principal is still in the adapter.
        receipt = origin.rpc("eth_getTransactionReceipt", origin.costs["request"]["tx"])
        action, (deadline,) = resume(receipt["blockNumber"])
        assert action == "wait" and int(deadline) < origin.timestamp()
        action, (adapter, call) = resume()
        assert action == "collect" and bytes.fromhex(adapter) == origin.wrapper
        assert bytes.fromhex(call) == origin.collect()
        return bytes.fromhex(call)

    result = origin.finish(checkpoint, others, split_refund=True, before_collect=before_collect)
    assert len(result["siblings"]) == 2
    check_payment(origin, result, solver)
    resume(drop=True)
    recovered = resume(terminal=True)
    assert recovered == (result["outcome"], [])
    if branch == "fill":
        wallet.withdraw(bank, send, message)
    message(bank, "complete")
    print(json.dumps(dict(branch=branch, origin=result, solver=solver, recovery=recovery,
                          max_maker_debit_wei=origin.price.cap,
                          gross=origin.price.gross if branch == "fill" else 0,
                          net=origin.price.net if branch == "fill" else 0)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row-test", required=True, type=Path)
    parser.add_argument("--branch", choices=["fill", "expire"])
    parser.add_argument("--net-lamports", type=int, default=48_000_000)
    parser.add_argument("--wei-per-lamport", type=int, default=20_000_000)
    parser.add_argument("--solver-fee-wei", type=int, default=250_000_000_000_000)
    parser.add_argument("--max-debit-wei", type=int, default=3_000_000_000_000_000)
    args = parser.parse_args()
    os.environ["DSIG_THREADS"] = "2"
    run(args.row_test.resolve(strict=True), [args.branch] if args.branch else ["fill", "expire", "fill"],
        OrderPrice(args.net_lamports, args.wei_per_lamport, args.solver_fee_wei, args.max_debit_wei))
