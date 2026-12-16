"""Ephemeral funding for the private Agave harness. One live book per test bank.

The signer has its own genesis balance and sees no wallet or sponsor key.
Trust the controller's first assignment of each role, its credit cap and
loopback RPC. A lost submission reply never permits a replacement signature.
Process loss requires reconciliation outside this ephemeral harness.
"""

import base64
import json
import struct
import subprocess
import sys
import threading
import time
from pathlib import Path

FEE = 5000
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def _encode(data):
    n = int.from_bytes(data, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = ALPHABET[r] + s
    return "1" * (len(data) - len(data.lstrip(b"\0"))) + s


def _key(text):
    if not isinstance(text, str) or not 32 <= len(text) <= 44:
        raise ValueError("invalid key length")
    n = 0
    for c in text:
        n = n * 58 + ALPHABET.index(c)
    if n.bit_length() > 256 or _encode(n.to_bytes(32, "big")) != text:
        raise ValueError("invalid key")
    return n.to_bytes(32, "big")


def _signer():
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    key = Ed25519PrivateKey.generate()
    sender = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    print(_encode(sender), flush=True)
    for line in sys.stdin:
        to, amount, block = json.loads(line)
        # One legacy SystemProgram::Transfer, one writable signed payer.
        msg = (
            bytes([1, 0, 1, 3])
            + sender
            + _key(to)
            + bytes(32)
            + _key(block)
            + bytes([1, 2, 2, 0, 1, 12])
            + struct.pack("<IQ", 2, amount)
        )
        print(base64.b64encode(b"\x01" + key.sign(msg) + msg).decode(), flush=True)


class Rescue:
    def __init__(self, work, capital):
        if type(capital) is not int or not 0 < capital < 2**64:
            raise ValueError("invalid rescue capital")
        self.lock = threading.Lock()
        self.rpc = None
        self.capital = self.remaining = capital
        self.roles = {}
        self.receipts = {}
        self.pending = None
        self.process = subprocess.Popen(
            [sys.executable, "-I", "-B", str(Path(__file__).resolve())],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            env={},
        )
        try:
            self.address = self.process.stdout.readline().strip()
            _key(self.address)
            path = Path(work) / f"rescue-{self.address}.json"
            account = {
                "lamports": capital,
                "data": ["", "base64"],
                "owner": "1" * 32,
                "executable": False,
                "rentEpoch": 0,
                "space": 0,
            }
            with path.open("x") as f:
                json.dump({"pubkey": self.address, "account": account}, f)
            self.validator_args = ["--account", self.address, str(path)]
        except BaseException:
            self.close()
            raise

    def close(self):
        self.process.stdin.close()
        try:
            self.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()

    @property
    def spent(self):
        return self.capital - self.remaining

    def bind(self, rpc, genesis):
        if (
            self.rpc is not None
            or len(genesis) != 32
            or rpc("getGenesisHash") != _encode(genesis)
        ):
            raise ValueError("wrong or already bound bank")
        self.floor = rpc("getMinimumBalanceForRentExemption", 0)
        account = rpc(
            "getAccountInfo",
            self.address,
            {"commitment": "confirmed", "encoding": "base64"},
        )["value"]
        if (
            not account
            or account["owner"] != "1" * 32
            or account["executable"]
            or account["data"][0]
            or account["lamports"] != self.capital
        ):
            raise ValueError("wrong genesis rescue account")
        self.rpc, self.genesis = rpc, _encode(genesis)

    def fund(self, role, pubkey, amount, probe=True):
        with self.lock:
            if (
                not isinstance(role, str)
                or not role.strip()
                or type(amount) is not int
                or type(probe) is not bool
            ):
                raise ValueError("invalid assignment")
            if role in self.roles:
                if self.roles[role] != (pubkey, amount, probe):
                    raise ValueError("changed assignment")
            else:
                _key(pubkey)
                if pubkey in (self.address, "1" * 32) or any(
                    r[0] == pubkey for r in self.roles.values()
                ):
                    raise ValueError("destination reused")
                if self.rpc is None or amount - int(probe) < self.floor:
                    raise ValueError("unbound or below rent floor")
                # Count every promised amount, even if its first blockhash
                # lookup failed or the final top-up has not been requested.
                held = sum(
                    n + (1 + int(short)) * FEE for _, n, short in self.roles.values()
                )
                if self.capital < self.floor + held + amount + (1 + int(probe)) * FEE:
                    raise ValueError("rescue capital exhausted")
                if (
                    self.pending
                    or self.rpc("getBalance", pubkey, {"commitment": "confirmed"})[
                        "value"
                    ]
                ):
                    raise ValueError("pending payment or nonempty destination")
                self.roles[role] = pubkey, amount, probe
            return self._transfer(role, False)

    def topup(self, role, pubkey):
        with self.lock:
            if (
                (role, False) not in self.receipts
                or self.roles[role][0] != pubkey
                or not self.roles[role][2]
            ):
                raise ValueError("no authorized top-up")
            return self._transfer(role, True)

    def _transfer(self, role, top):
        token = role, top
        if token in self.receipts:
            return self.receipts[token]
        if self.rpc("getGenesisHash") != self.genesis:
            raise ValueError("rescue network changed")
        dest, total, probe = self.roles[role]
        amount = 1 if top else total - int(probe)
        if self.pending is None:
            block = self.rpc("getLatestBlockhash", {"commitment": "confirmed"})[
                "value"
            ]["blockhash"]
            print(
                json.dumps([dest, amount, block]), file=self.process.stdin, flush=True
            )
            wire = self.process.stdout.readline().strip()
            if not wire:
                raise RuntimeError("signer stopped")
            self.pending = token, wire, _encode(base64.b64decode(wire)[1:65])
        active, wire, sig = self.pending
        if active != token:
            raise ValueError("reconcile pending payment first")
        for attempt in range(250):
            tx = self.rpc("getTransaction", sig, {"commitment": "confirmed"})
            if tx:
                meta = tx["meta"]
                pre, post = meta["preBalances"], meta["postBalances"]
                if (
                    meta["err"]
                    or meta["fee"] != FEE
                    or pre[0] != self.remaining
                    or post[0] != pre[0] - amount - FEE
                    or post[1] != pre[1] + amount
                    or tx["transaction"]["message"]["accountKeys"]
                    != [self.address, dest, "1" * 32]
                ):
                    raise RuntimeError("unexpected rescue settlement")
                self.receipts[token] = sig
                self.remaining = post[0]
                self.pending = None
                return sig
            if attempt == 0:
                actual = self.rpc(
                    "sendTransaction",
                    wire,
                    {"encoding": "base64", "preflightCommitment": "confirmed"},
                )
                if actual != sig:
                    raise RuntimeError("wrong signature")
            time.sleep(0.05)
        raise TimeoutError("unresolved rescue transfer")


if __name__ == "__main__":
    _signer()
