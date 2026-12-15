"""Local EVM → JSP2 order. Run with DSIG_SOLANA_SBF_SO and a built row_stage test.

One private Osaka chain and one LiteSVM bank across independent orders. Only the fixture controller sees the test unlock. The
solver gets the public DRGINV02 deposit, never the recipient's spend key.
"""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import secrets
import subprocess
import tempfile
import time

from reverse_origin import reverse_origin

WEB = Path(__file__).resolve().parents[1] / "web"
LAMPORTS = 50_000_000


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


def wallet(scope, unlock, request, bank=None):
    # Browser sessions are always cold. The unlock is fixture PRF output, on
    # stdin to this process only. Marker requests stay on local pipes.
    cmd = ["node", "scripts/solana-rows.mjs", "invoice", scope, "quarter-everyday"]
    with process(cmd, cwd=WEB) as browser:
        if browser.stdout.readline().strip() != "ready":
            raise RuntimeError("wallet browser failed to start")
        send(browser, f"{unlock.hex()} {request}")
        for line in browser.stdout:
            if line.startswith("?") and bank is not None:
                send(bank, line.strip())
                send(browser, message(bank, "spent"))
            elif line.startswith("!"):
                return line[1:].strip()
            else:
                raise RuntimeError("unknown browser message")
        raise RuntimeError("missing wallet response")


def run(test, branches):
    cmd = [test, "--ignored", "--exact", "reverse_order", "--nocapture"]
    with tempfile.TemporaryDirectory() as directory, process(
        cmd, env=dict(os.environ, REVERSE_BOOK=directory)
    ) as bank, reverse_origin() as deployment:
        scope, program, genesis = message(bank, "bank").split()
        send(bank, len(branches))
        for i, branch in enumerate(branches):
            origin = deployment if not i else deployment.sibling(maker=4+2*i, solver=5+2*i)
            exercise(test, bank, origin, scope, program, genesis, branch)
            assert origin.wrapper == deployment.wrapper and not deployment.active


def exercise(test, bank, origin, scope, program, genesis, branch):
    unlock = secrets.token_bytes(32)
    # Pin the billing key before requesting an invoice. The signer
    # exits before the payer receives the encrypted response.
    billing = "row_reverse_order::named_fixture::billing"
    with process([test, "--ignored", "--exact", billing, "--nocapture"]) as issuer:
        send(bank, message(issuer, "issuer"))
        payer = message(bank, "payer")
        response = bytes.fromhex(wallet(scope, unlock, f"{LAMPORTS} descriptor"))
        send(issuer, program, genesis, LAMPORTS, payer, response)
        sealed = message(issuer, "sealed")
    send(bank, LAMPORTS, response[169:], sealed)
    del response
    pin, cm = map(bytes.fromhex, message(bank, "approved").split())

    def pda(intent):
        send(bank, intent)
        return bytes.fromhex(message(bank, "pda"))

    now = max(int(time.time()), origin.timestamp())
    expiry = now + 3600
    terms = origin.prepare(bytes.fromhex(scope), pin, cm, LAMPORTS, expiry,
                           bytes.fromhex(program), bytes.fromhex(genesis), pda)
    send(bank, terms, origin.chain_id, origin.vault, origin.pool_id, origin.maker,
         origin.wrapper, origin.spine, origin.grace, origin.principal,
         origin.payout, now, expiry, origin.escrow())
    if bytes.fromhex(message(bank, "authorize")) != terms:
        raise RuntimeError("wallet did not approve this escrow")
    origin.fund(terms)
    send(bank, origin.escrow(), origin.pin(), branch)
    checkpoint, *others = map(bytes.fromhex, message(bank, "checkpoint").split())
    result = origin.finish(checkpoint, others, split_refund=True)
    assert len(result["siblings"]) == 2
    if branch == "expire":
        send(bank, result["requested"], result["deadline"],
             result["uncollected"], result["uncollected_pin"])
    else:
        assert bytes.fromhex(result["payee"]) == origin.payout
    send(bank, result["escrow"], result["terminal_pin"])
    message(bank, "observed")

    if branch == "fill":
        request = message(bank, "withdraw")
        if wallet(scope, secrets.token_bytes(32), request, bank) != "unavailable":
            raise RuntimeError("different wallet recovered the note")
        proof = bytes.fromhex(wallet(scope, unlock, request, bank))
        send(bank, proof)
        message(bank, "withdrawn")
        if wallet(scope, unlock, request, bank) != "unavailable":
            raise RuntimeError("spent note still spendable")
        send(bank, "done")
    message(bank, "complete")
    print(json.dumps(dict(branch=branch, origin=result, gross=LAMPORTS if branch == "fill" else 0,
                          net=LAMPORTS-2_000_000 if branch == "fill" else 0)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row-test", required=True, type=Path)
    parser.add_argument("--branch", choices=["fill", "expire"])
    args = parser.parse_args()
    os.environ["DSIG_THREADS"] = "2"
    run(args.row_test.resolve(strict=True), [args.branch] if args.branch else ["fill", "expire", "fill"])
