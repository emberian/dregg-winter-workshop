"""Select and check the evidence needed for ordered Run10 observations.

The host supplies its own trust directory (or the fixed fixture layout).
The sender may supply packets and the independently pinned registration.
"omitted" requires transparent Qrom128 proofs and omits unrelated bodies.
It conveys no privacy guarantee. "public" permits either representation.
"""
from __future__ import annotations

import gzip
import hashlib
import io
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from time import perf_counter
import zlib

BANK = (Path(__file__).resolve().parent.parent / "bank").resolve()
sys.path.insert(0, str(BANK))
from certified import certified

# Same independently selected deployment and blocks as bank/plan.py. The
# planner scores different complete routes; here we only open requested banks.
SCOPE = "3c666f493250e95fc018913b63a08e5544c4aeac38e84545bd7fae2ed9f5c88f"
REG = "bc8793463504623bef3123d9486498c45b146dc9a24783903ed7ec507ff65124"
BLOCKS = {
    "credit": "6c16374ab4d24dcc2ee08f3317d20ee89db54c32c89c11b046ef8e7ec89ef818",
    "expire": "6c7f27c5b1971a532d8f5a2a36dacc63012548d6d19468eee7fccc0b2c4d391a",
}
PACKET = {"credit": "credit", "expire": "expire", "second": "expire"}
FORMATS = {
    "public": ("public.json.gz",),
    "proof": ("manifest.json", "proof.bin"),
}
LIMIT = 32 << 20


def _size(path: Path) -> int:
    info = path.stat()
    if not stat.S_ISREG(info.st_mode) or info.st_size > LIMIT:
        raise ValueError(f"invalid evidence file {path.name}")
    return info.st_size


def _read(path: Path, size: int) -> bytes:
    # Check exactly the bytes we charge, then pass private snapshots to
    # the child verifier. Never reopen an archive after verifying a name.
    with path.open("rb") as f:
        data = f.read(size + 1)
    if len(data) != size:
        raise ValueError(f"size changed for {path.name}")
    return data


def _singleton(record: str) -> str:
    data = bytes.fromhex(record)
    if len(data) != 197 or data.hex() != record:
        raise ValueError("invalid record encoding")
    payload = b"JSP2REV1/ACCOUNT/v1" + data
    return subprocess.check_output(
        [BANK / "target/release/bank-xof", "keccak", payload.hex()], text=True
    ).strip()


class Reader:
    """A single observation request is atomic. Repeated names repeat answers."""

    def __init__(self, root: Path, cert: Path, *, trusted: Path | None = None):
        self.root = Path(root)
        self.cert = Path(cert).resolve()
        if trusted is None:
            trusted = next((d / "trusted" for d in
                            (self.root, self.root / "proof", self.root / "public")
                            if (d / "trusted").is_dir()), None)
        if trusted is None:
            raise ValueError("missing reader policy")
        try:
            files = [Path(trusted) / name for name in ("anchor.json", "orders.json")]
            anchor, orders = [_read(path, _size(path)) for path in files]
            self.policy_bytes = len(anchor) + len(orders)
            self.anchor, self.orders = json.loads(anchor), json.loads(orders)
            deployment = dict(self.anchor)
            enrolled = deployment.pop("fragment_sha256")
            scope = dict(anchor=deployment, policy=self.orders)
            digest = hashlib.sha256(json.dumps(scope, sort_keys=True, separators=(",", ":")).encode())
            if enrolled != REG or digest.hexdigest() != SCOPE:
                raise ValueError("unapproved Run10 policy")
        except (OSError, KeyError, TypeError, AttributeError) as exc:
            raise ValueError("invalid reader policy") from exc

    def _select(self, names: list[str], policy: str):
        if policy not in ("public", "omitted"):
            raise ValueError("unknown disclosure policy")
        if not isinstance(names, list) or not names or any(
            not isinstance(name, str) or name not in PACKET for name in names
        ):
            raise ValueError("expected one or more pinned order names")

        # A disjoint packet per bank and one registration form the exact
        # minimum byte union. Only availability is consulted before selection.
        requested = {}
        for name in dict.fromkeys(names):
            requested.setdefault(PACKET[name], []).append(name)
        formats = ("public", "proof") if policy == "public" else ("proof",)
        chosen = []
        for label, reads in requested.items():
            candidates = []
            for mode in formats:
                folder = self.root / mode / "packets" / label
                try:
                    files = [(folder / f, _size(folder / f)) for f in FORMATS[mode]]
                except FileNotFoundError:
                    continue
                candidates.append((sum(size for _, size in files), mode, files))
            if not candidates:
                raise ValueError(f"no admissible evidence for {label}")
            size, mode, files = min(candidates)
            chosen.append((dict(packet=label, names=reads, mode=mode, bytes=size), files))

        # The registration is public, common to all packets and independently
        # pinned. A bare packet is never sufficient to supply its own authority.
        for base in (self.root, *(self.root / m for m in formats)):
            registration = base / "registration.json"
            if registration.is_file():
                break
        else:
            raise ValueError("missing deployment registration")
        metadata = dict(policy=policy, banks=[item for item, _ in chosen],
                        packet_bytes=sum(item["bytes"] for item, _ in chosen),
                        registration_bytes=_size(registration), policy_bytes=self.policy_bytes)
        return chosen, registration, metadata

    def plan(self, names: list[str], policy: str = "public") -> dict:
        """Inspect available byte costs. Successful planning proves nothing."""
        try:
            return self._select(names, policy)[2]
        except OSError as exc:
            raise ValueError("cannot inspect evidence") from exc

    def observe(self, names: list[str], policy: str = "public") -> tuple[list[dict], dict]:
        start = perf_counter()
        try:
            chosen, registration, meta = self._select(names, policy)
            reg = _read(registration, meta["registration_bytes"])
            if hashlib.sha256(reg).hexdigest() != REG:
                raise ValueError("wrong registration bytes")
            decoded = json.loads(reg)
            answers = {}
            with tempfile.TemporaryDirectory() as tmp:
                for item, files in chosen:
                    label, reads = item["packet"], item["names"]
                    payload, *wires = [_read(path, n) for path, n in files]
                    proof = None
                    if wires:
                        proof = Path(tmp) / (label + ".bin")
                        proof.write_bytes(wires[0])
                        schedule = "fragment"
                    else:
                        with gzip.GzipFile(fileobj=io.BytesIO(payload)) as f:
                            payload = f.read(LIMIT + 1)
                        if len(payload) > LIMIT:
                            raise ValueError("expanded evidence too large")
                        schedule = "frontier"
                    edge = json.loads(payload)
                    if edge["block"] != BLOCKS[label]:
                        raise ValueError("wrong requested block")
                    result = certified(self.anchor, [self.orders[n] for n in reads],
                                       edge, proof, schedule, self.cert,
                                       credit=True, registration=decoded)
                    for name, record in zip(reads, result["records"], strict=True):
                        root = _singleton(record)
                        if len(reads) == 1 and root != result["root"]:
                            raise ValueError("inconsistent singleton")
                        answers[name] = dict(name=name, slot=result["slot"], block=result["block"],
                                             bank=result["bank"], root=root, record=record)
            meta["elapsed_ms"] = round((perf_counter() - start) * 1000, 3)
            return [answers[name].copy() for name in names], meta
        except (OSError, KeyError, TypeError, IndexError, EOFError, zlib.error,
                subprocess.SubprocessError) as exc:
            raise ValueError("requested observation rejected") from exc
