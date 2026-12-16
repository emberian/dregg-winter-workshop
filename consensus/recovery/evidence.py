"""Read-only recovery of funded Run10 facts, never authority to spend them.

Run from consensus/agave using the Agave Python environment. prepare() is
the sender step. recover() requires only the receiver pins, verifier(s)
and selected packet(s). For the optional proof/public-agent routes point
archive at the evidence/ directory from scripts/check-public-agent.
"""

import json
import os
import struct
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AGAVE = ROOT / "consensus/agave"
BANK = ROOT / "panzk/research/bank"
DEFAULT = ("credit", "expire", "second")

# Independent EVM singleton commitments, from the funded BankGate run
# (dreggference/scripts/bank_gate/measured/path.json). These fix the expected
# records, not the authority for a separate new request.
ROOTS = {
    "credit": "674925089a01f2d22241ba0ba8cf3019888e7391c87b451e05f69b234ed758dc",
    "expire": "0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918",
    "second": "86ad098f50823a595902135a96730f75ed175aa69017e0224821b1c6d5077295",
}


def expected_facts(requests=DEFAULT):
    """Demands for the recovery compiler, never evidence held by a participant."""
    if (
        not isinstance(requests, (list, tuple))
        or not 0 < len(requests) <= 64
        or any(type(k) is not str or k not in ROOTS for k in requests)
    ):
        raise ValueError("unknown or empty Run10 request")
    return ["accepted:" + ROOTS[k] for k in requests]


def _receiver():
    # Isolate the legacy bare imports from compiler.plan and public_agent.history.
    previous = sys.path[:]
    try:
        sys.path[:0] = [str(ROOT), str(AGAVE), str(BANK)]
        from consensus.agave import history
        from panzk.research.public_agent import observations

        return history, observations
    finally:
        sys.path[:] = previous


def prepare(archive):
    """Issue native public-code packets from the committed capture."""
    history, _ = _receiver()
    archive = Path(archive)
    archive.mkdir(parents=True, exist_ok=True)
    full, compact = history.compact.pack((AGAVE / "code-opening.json.gz").read_bytes())
    for label, packet in (("full", full), ("compact", compact)):
        doc = history.compact.decode(packet)
        doc["credit"] = {
            k: v for k, v in doc["credit"].items() if k in history.OLD_FIELDS
        }
        for route, data in (
            (label, packet),
            ("history-" + label, history.compact.encode(doc)),
        ):
            with (archive / (route + ".gz")).open("xb") as f:
                f.write(data)


def recover(archive, *, approved=None, budget=None, requests=DEFAULT, omitted=False):
    """Minimize transferred bytes within the available complete routes.

    The cap includes a transmitted registration but excludes an already
    held approved ELF. setup_bytes includes that ELF when used. Local
    policy and verifier binaries are prerequisites outside both costs.
    omitted=True mandates the agent's Qrom128 fragment proof; it neither
    accepts public replay nor claims secrecy. Fail closed on corrupt input.
    """
    expected_facts(requests)
    if type(omitted) is not bool:
        raise ValueError("invalid disclosure policy")
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("invalid evidence budget")
    if not os.path.samefile(Path.cwd(), AGAVE):
        raise ValueError("run from consensus/agave so frozen-cert resolves locally")
    history, obs = _receiver()
    pins = json.loads((history.compact.HERE / "pins.json").read_text())
    archive = Path(archive)
    names = list(requests)
    try:
        with tempfile.TemporaryDirectory() as workspace:
            receiver = Path(workspace)
            # Never take trust files from the packet directory.
            (receiver / "anchor.json").write_text(
                json.dumps(dict(pins["anchor"], fragment_sha256=obs.REG))
            )
            (receiver / "orders.json").write_text(json.dumps(pins["policy"]))
            reader = obs.Reader(
                archive, AGAVE / "target/debug/frozen-cert", trusted=receiver
            )
            routes = []
            if not omitted:
                for route in ("full", "compact", "history-full", "history-compact"):
                    file = archive / (route + ".gz")
                    if route.endswith("compact") and (
                        approved is None or not Path(approved).is_file()
                    ):
                        continue
                    if file.is_file():
                        routes.append((obs._size(file), route))
            policy = "omitted" if omitted else "public"
            if (BANK / "target/release/bank-xof").is_file():
                try:
                    offer = reader.plan(names, policy)
                except ValueError as exc:
                    if not (
                        str(exc).startswith("no admissible evidence")
                        or str(exc) == "missing deployment registration"
                    ):
                        raise
                else:
                    routes.append(
                        (offer["registration_bytes"] + offer["packet_bytes"], "agent")
                    )
            if not routes:
                raise ValueError("no complete evidence route")
            charged, route = min(routes)
            if budget is not None and charged > budget:
                raise ValueError("evidence budget exceeded")
            if route == "agent":
                answers, meta = reader.observe(names, policy)
                if offer != {key: meta[key] for key in offer}:
                    raise ValueError("agent plan changed")
                route = "agent-" + "+".join(item["mode"] for item in meta["banks"])
                setup = meta["registration_bytes"]
                evidence = meta["packet_bytes"]
                records = [a["record"] for a in answers]
            else:
                packet = obs._read(archive / (route + ".gz"), charged)
                elf = None
                if route.endswith("compact"):
                    elf = obs._read(Path(approved), obs._size(Path(approved)))
                setup = len(elf) if elf is not None else 0
                evidence = charged
                edges = history.compact.restore(packet, pins, elf)
                for key in (
                    ("expire",)
                    if route.startswith("history-")
                    else ("credit", "expire")
                ):
                    if edges[key]["block"] != obs.BLOCKS[key]:
                        raise ValueError("wrong receiver block")
                if route.startswith("history-"):
                    values = history.recover(edges, pins)
                    answers = dict(zip(DEFAULT, (v.hex() for v in values), strict=True))
                else:
                    answers = {}
                    for key, labels in history.compact.GROUPS.items():
                        q = [pins["policy"][k] for k in labels]
                        batch = history.compact.observe_credits(
                            pins["anchor"], q, edges[key]
                        )
                        answers.update(
                            zip(labels, (v.hex() for v in batch), strict=True)
                        )
                records = [answers[n] for n in names]
            facts = []
            for name, record in zip(names, records, strict=True):
                raw = bytes.fromhex(record)
                root = history.compact.k(b"JSP2REV1/ACCOUNT/v1" + raw).hex()
                if len(raw) != 197 or root != ROOTS[name]:
                    raise ValueError("unexpected settlement record")
                facts.append("accepted:" + root)
            return {
                "route": route,
                "setup_bytes": setup,
                "evidence_bytes": evidence,
                "transfer_bytes": charged,
                "records": records,
                "facts": facts,
            }
    except (
        OSError,
        KeyError,
        TypeError,
        IndexError,
        AttributeError,
        OverflowError,
        EOFError,
        struct.error,
        zlib.error,
        subprocess.SubprocessError,
    ) as exc:
        raise ValueError("rejected recovery evidence") from exc
