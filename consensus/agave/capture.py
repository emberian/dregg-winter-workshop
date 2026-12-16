"""Signed JSP2 settlement in a new private Agave ledger. No RPC outside loopback."""

import base64
import hashlib
import http.client
import json
import os
import struct
import subprocess
import time
from pathlib import Path

from Crypto.Hash import keccak
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from solders.pubkey import Pubkey


def k(data):
    return keccak.new(digest_bits=256, data=data).digest()


def h(data):
    return hashlib.sha256(data).digest()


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


PROGRAM = h(b"dww/private/settlement/E")
LOADER = dec("BPFLoaderUpgradeab1e11111111111111111111111")
PROGRAM_DATA = bytes(
    Pubkey.find_program_address([PROGRAM], Pubkey.from_bytes(LOADER))[0]
)
SYSTEM = bytes(32)
BUDGET = dec("ComputeBudget111111111111111111111111111111")


def pda(*seeds):
    return bytes(
        Pubkey.find_program_address(list(seeds), Pubkey.from_bytes(PROGRAM))[0]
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


def vec(data):
    n = len(data)
    return (bytes([n]) if n < 128 else bytes([128 | (n & 127), n >> 7])) + data


def submit(sk, writable, calls, fail=False, readonly=(SYSTEM, PROGRAM, BUDGET)):
    signer = sk.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    keys = [signer, *writable, *readonly]
    calls = [(BUDGET, [], struct.pack("<BI", 2, 1200000)), *calls]
    block = dec(
        rpc("getLatestBlockhash", {"commitment": "confirmed"})["value"]["blockhash"]
    )
    msg = (
        bytes([1, 0, len(readonly), len(keys)])
        + b"".join(keys)
        + block
        + bytes([len(calls)])
    )
    for prog, accounts, data in calls:
        msg += (
            bytes([keys.index(prog)])
            + vec(bytes(map(keys.index, accounts)))
            + vec(data)
        )
    tx = b"\1" + sk.sign(msg) + msg
    sig = rpc(
        "sendTransaction",
        base64.b64encode(tx).decode(),
        {
            "encoding": "base64",
            "skipPreflight": fail,
            "preflightCommitment": "confirmed",
        },
    )
    for _ in range(100):
        s = rpc("getSignatureStatuses", [sig])["value"][0]
        if s and s["confirmationStatus"] in ("confirmed", "finalized"):
            print(s, flush=True)
            if (s["err"] is not None) != fail or (
                fail and s["err"]["InstructionError"][0] != 2
            ):
                raise ValueError(s)
            return s["slot"]
        time.sleep(0.1)
    raise TimeoutError(sig)


def transfer(payer, marker, n):
    return (SYSTEM, [payer, marker], struct.pack("<IQ", 2, n))


def exercise(sk, payer, directory, origin, upgrade, open_code):
    genesis = dec(rpc("getGenesisHash"))
    pool = pda(b"JSP2SOL1", genesis, b"\1")
    log = pda(b"JSP2LOG1", pool, bytes(8))
    scope = k(b"DRGPOOL5/SCOPE/v1" + PROGRAM + genesis + pool)
    amount = 13000000
    owner, salt = h(b"owner"), h(b"salt")[:24]
    leaf = k(
        b"DRGPN5K" + bytes(32) + amount.to_bytes(16, "big") + owner + bytes(32) + salt
    )
    invoice = (
        b"DRGINV02\1"
        + scope
        + struct.pack("<Q", amount)
        + owner
        + salt
        + leaf
        + h(b"capsule")
    )
    pin = k(invoice)
    ranks = rpc("getVatActiveSetRankMap", 0)["value"]
    (directory / "ranks.json").write_text(json.dumps(ranks))
    cases = {}
    orders = {}
    base = int(time.time())
    for name, expiry in [
        ("fill", base + 600),
        ("expire", base - 60),
        ("second", base - 60),
    ]:
        o = origin if name == "fill" else origin.sibling(6 if name == "expire" else 8)
        terms = o.prepare(
            scope,
            pin,
            leaf,
            amount,
            expiry,
            PROGRAM,
            genesis,
            lambda intent: pda(b"JSP2REV1", intent),
        )
        o.fund(terms)
        marker = o.account[64:]
        if o.pin() != k(PROGRAM + genesis + marker):
            raise ValueError("funding pin")
        orders[name] = o
        fill = name == "fill"
        payee = o.payout if fill else bytes(20)
        data = (
            bytes([30 if fill else 31])
            + genesis
            + b"\1"
            + terms
            + (invoice + payee if fill else b"")
        )
        targets = [pool, log] if fill else []
        settle = (PROGRAM, [payer, *targets, SYSTEM, marker], data)
        cases[name] = {
            "terms": terms.hex(),
            "pin": o.pin().hex(),
            "tier": 1,
            "genesis": genesis.hex(),
            "payer": payer.hex(),
            "payee": payee.hex(),
        }
        if fill:
            submit(sk, [marker], [transfer(payer, marker, 1500000)])
            cases["rollback"] = submit(
                sk,
                [*targets, marker],
                [settle, transfer(payer, marker, 2**64 - 1)],
                True,
            )
            cases[name]["slot"] = submit(sk, [*targets, marker], [settle])
            # Let the bank clock move independently of the immutable outcome.
            time.sleep(1.3)
            targets = [marker]
            if open_code:
                targets += [PROGRAM, PROGRAM_DATA]
            credit = submit(
                sk,
                targets,
                [transfer(payer, key, 1) for key in targets],
                readonly=[SYSTEM, BUDGET],
            )
            cases["credit"] = dict(cases[name], slot=credit)
        elif name == "expire":
            first = settle
        else:
            markers = [orders["expire"].account[64:], marker]
            slot = submit(sk, markers, [first, settle])
            if open_code:
                targets = markers + [PROGRAM, PROGRAM_DATA]
                slot = submit(
                    sk,
                    targets,
                    [transfer(payer, key, 1) for key in targets],
                    readonly=[SYSTEM, BUDGET],
                )
                cases["expire"]["reobserved"] = cases["second"]["reobserved"] = True
            cases["expire"]["slot"] = cases["second"]["slot"] = slot
    if upgrade:
        import upgrade_test

        cases["upgrade"] = upgrade_test.replace(sk, payer)
        marker = origin.account[64:]
        slot = submit(sk, [marker], [transfer(payer, marker, 1)])
        cases["after"] = dict(cases["credit"], slot=slot)
    for name, o in orders.items():
        a = rpc(
            "getAccountInfo",
            enc(o.account[64:]),
            {"commitment": "confirmed", "encoding": "base64"},
        )["value"]
        if dec(a["owner"]) != PROGRAM or a["executable"]:
            raise ValueError("marker")
        cases[name]["record"] = (o.account + base64.b64decode(a["data"][0])).hex()
    cases["credit"]["record"] = cases["fill"]["record"]
    if upgrade:
        cases["after"]["record"] = cases["fill"]["record"]
    (directory / "policy.json").write_text(json.dumps(cases, indent=2))
    for _ in range(180):
        if rpc("getSlot", {"commitment": "finalized"}) >= slot + 2:
            return orders
        time.sleep(0.2)
    raise TimeoutError("root")


def run(directory, origin, upgrade=False, open_code=False):
    directory.mkdir(mode=0o700)
    sk = Ed25519PrivateKey.generate()
    payer = sk.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    deployment = ["--bpf-program", enc(PROGRAM), "program.so"]
    if upgrade:
        import upgrade_test

        deployment = upgrade_test.deployment(directory, payer)
    with (directory / "run.log").open("w") as log:
        validator = subprocess.Popen(
            [
                "solana-test-validator",
                "--alpenglow",
                "--quiet",
                "--ledger",
                str(directory / "ledger"),
                "--bind-address",
                "127.0.0.1",
                "--rpc-port",
                "18892",
                "--faucet-port",
                "19892",
                "--dynamic-port-range",
                "21000-21100",
                "--mint",
                enc(payer),
                *deployment,
            ],
            stdout=log,
            stderr=log,
            env=dict(os.environ, LD_PRELOAD=str(Path("loopback.so").resolve())),
        )
        try:
            for _ in range(150):
                if validator.poll() is not None:
                    raise RuntimeError(log.name)
                try:
                    if rpc("getSlot", {"commitment": "confirmed"}) > 1:
                        break
                except (OSError, RuntimeError):
                    pass
                time.sleep(0.2)
            else:
                raise TimeoutError("validator")
            if rpc("getBalance", enc(payer), {"commitment": "confirmed"})["value"] == 0:
                raise ValueError("wrong instance")
            return exercise(sk, payer, directory, origin, upgrade, open_code)
        finally:
            validator.terminate()
            validator.wait(timeout=15)
