"""Private Agave funding with signerless replay. One live book per test bank.

The signer has its own genesis balance and sees no wallet or sponsor key.
Trust the controller's first assignment of each role, its credit cap and
loopback RPC. Keep the receiver's address, capital, genesis and snapshot head
independently. A recovered snapshot cannot make a new assignment or sign.
The signer key never leaves its ephemeral process. Confirmed RPC results
are trusted here, including the transaction history used for reconciliation.
"""

import base64
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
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


def _message(sender, to, amount, block):
    # One legacy SystemProgram::Transfer, one writable signed payer.
    return (
        bytes([1, 0, 1, 3])
        + sender
        + _key(to)
        + bytes(32)
        + _key(block)
        + bytes([1, 2, 2, 0, 1, 12])
        + struct.pack("<IQ", 2, amount)
    )


def _signer():
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    key = Ed25519PrivateKey.generate()
    sender = key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    print(_encode(sender), flush=True)
    for line in sys.stdin:
        to, amount, block = json.loads(line)
        msg = _message(sender, to, amount, block)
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
        self.pending = self.queued = None
        self.work = Path(work)
        self.head = None
        self.closed = False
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
        if self.closed:
            return
        self.closed = True
        if self.process is None:
            return
        self.process.stdin.close()
        try:
            self.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()

    @staticmethod
    def _digest(data):
        return hashlib.sha256(b"dww/rescue/snapshot/v1\0" + data).hexdigest()

    def _save(self, *, confirmed_balance=None):
        """Retain prior heads too. A crash can lose the final receipt acknowledgment."""
        remaining, pending, receipts = self.remaining, self.pending, self.receipts
        queued = self.queued
        if confirmed_balance is not None:
            token, _, sig = pending
            receipts = {**receipts, token: sig}
            remaining, pending, queued = confirmed_balance, queued, None
        data = json.dumps(
            {
                "address": self.address,
                "genesis": self.genesis,
                "capital": self.capital,
                "remaining": remaining,
                "floor": self.floor,
                "roles": self.roles,
                "pending": pending,
                "queued": queued,
                "receipts": [[r, top, sig] for (r, top), sig in receipts.items()],
            },
            sort_keys=True,
            separators=(",", ":"),
        ).encode()
        head = self._digest(data)
        path = self.work / f"rescue-{head}.snapshot"
        with tempfile.NamedTemporaryFile(dir=self.work) as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
            try:
                os.link(f.name, path)
            except FileExistsError:
                if path.read_bytes() != data:
                    raise ValueError("changed rescue snapshot")
        fd = os.open(self.work, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
        # Do not acknowledge a new receipt, even in memory, before the sync.
        self.remaining, self.pending, self.receipts = remaining, pending, receipts
        self.queued = queued
        self.head = head

    @classmethod
    def reopen(cls, work, *, address, capital, genesis, head, rpc):
        """Reconcile only what the receiver previously pinned. No key is restored."""
        if (
            not isinstance(head, str)
            or len(head) != 64
            or any(c not in "0123456789abcdef" for c in head)
        ):
            raise ValueError("invalid rescue snapshot head")
        work = Path(work)
        data = (work / f"rescue-{head}.snapshot").read_bytes()
        if cls._digest(data) != head:
            raise ValueError("changed rescue snapshot")
        state = json.loads(data)
        if (
            len(genesis) != 32
            or state["genesis"] != _encode(genesis)
            or type(capital) is not int
            or state["capital"] != capital
            or state["address"] != address
            or rpc("getGenesisHash") != state["genesis"]
            or rpc("getMinimumBalanceForRentExemption", 0) != state["floor"]
        ):
            raise ValueError("wrong rescue enrollment")
        self = cls.__new__(cls)
        self.process = None
        self.closed = False
        self.lock = threading.Lock()
        self.work, self.head, self.address = work, head, address
        self.rpc, self.genesis = rpc, state["genesis"]
        self.capital = capital
        self.remaining, self.floor = state["remaining"], state["floor"]
        self.roles = {r: tuple(value) for r, value in state["roles"].items()}
        self.receipts = {(r, top): sig for r, top, sig in state["receipts"]}
        self.pending = None
        self.queued = None
        if state.get("queued") is not None:
            token, wire, sig = state["queued"]
            self.queued = (tuple(token), wire, sig)
            self._check_wire(self.queued)
            if not state["pending"] or state["pending"][0] == token:
                raise ValueError("inconsistent future transfer")
        possible = {self.remaining}
        if state["pending"] is not None:
            token, wire, sig = state["pending"]
            self.pending = (tuple(token), wire, sig)
            possible.add(self.remaining - self._check_wire() - FEE)
        # This is an exclusive, non-replenished test purse. A stale snapshot
        # may still carry the original digest. Reject a conflicting live
        # balance before reporting spendable capacity. The pending signature
        # still needs reconciliation even when the post-balance matches.
        account = rpc("getAccountInfo", address, {"commitment": "confirmed", "encoding": "base64"})["value"]
        if (not account or account["owner"] != "1" * 32 or account["executable"]
                or account["data"][0] or account["lamports"] not in possible):
            raise ValueError("rescue snapshot disagrees with live purse")
        return self

    def _check_wire(self, entry=None):
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

        (role, top), wire, sig = self.pending if entry is None else entry
        dest, total, probe = self.roles[role]
        amount = 1 if top else total - int(probe)
        raw = base64.b64decode(wire, validate=True)
        if len(raw) != 215 or raw[0] != 1 or sig != _encode(raw[1:65]):
            raise ValueError("invalid rescue wire")
        sender = _key(self.address)
        if raw[65:] != _message(sender, dest, amount, _encode(raw[165:197])):
            raise ValueError("wrong rescue transfer")
        Ed25519PublicKey.from_public_bytes(sender).verify(raw[1:65], raw[65:])
        return amount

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
        self._save()

    def _assign(self, role, pubkey, amount, probe):
        if self.closed:
            raise ValueError("closed rescue")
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
            if self.process is None:
                raise ValueError("signerless recovery cannot assign a new role")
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

    def precommit(self, first, second):
        """Sign two fixed, ordered payments into one durable snapshot.

        Local controller only. Neither transfer is broadcast here. Both
        signed wires are spend-capable and subject to blockhash expiry.
        """
        with self.lock:
            if self.roles or self.process is None or first[0] == second[0]:
                raise ValueError("expected two fresh roles")
            try:
                for assignment in (first, second):
                    self._assign(*assignment, probe=False)
                pending, queued = (self._sign(role, False) for role in (first[0], second[0]))
                self._check_wire(pending)
                self._check_wire(queued)
            except BaseException:
                self.roles.clear()
                raise
            self.pending, self.queued = pending, queued
            self._save()
            return self.head

    def fund(self, role, pubkey, amount, probe=True):
        with self.lock:
            self._assign(role, pubkey, amount, probe)
            return self._transfer(role, False)

    def topup(self, role, pubkey):
        with self.lock:
            if self.closed:
                raise ValueError("closed rescue")
            if (
                (role, False) not in self.receipts
                or self.roles[role][0] != pubkey
                or not self.roles[role][2]
            ):
                raise ValueError("no authorized top-up")
            return self._transfer(role, True)

    def _sign(self, role, top):
        dest, total, probe = self.roles[role]
        amount = 1 if top else total - int(probe)
        if self.process is None:
            raise ValueError("signerless recovery requires an existing wire")
        block = self.rpc("getLatestBlockhash", {"commitment": "confirmed"})[
            "value"
        ]["blockhash"]
        print(
            json.dumps([dest, amount, block]), file=self.process.stdin, flush=True
        )
        wire = self.process.stdout.readline().strip()
        if not wire:
            raise RuntimeError("signer stopped")
        return (role, top), wire, _encode(base64.b64decode(wire)[1:65])

    def _transfer(self, role, top):
        token = role, top
        if self.rpc("getGenesisHash") != self.genesis:
            raise ValueError("rescue network changed")
        if token in self.receipts:
            return self.receipts[token]
        dest, total, probe = self.roles[role]
        amount = 1 if top else total - int(probe)
        if self.pending is None:
            self.pending = self._sign(role, top)
        active, wire, sig = self.pending
        if active != token:
            raise ValueError("reconcile pending payment first")
        self._check_wire()
        # Retry this barrier too if persistence failed before the first submission.
        self._save()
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
                    or tx["transaction"]["signatures"] != [sig]
                    or tx["transaction"]["message"]["accountKeys"]
                    != [self.address, dest, "1" * 32]
                ):
                    raise RuntimeError("unexpected rescue settlement")
                self._save(confirmed_balance=post[0])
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
