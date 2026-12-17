"""One contributor payment per press slot, payable while the editor is away.

The editor authorizes a specific transfer from their own balance. The grant
reserves no funds. A fresh holder signature is required at the ordering host.
"""

import re

from .kernel import digest


def _fields(command, *extra):
    if set(command) != {"op", "slot", *extra}:
        raise ValueError("unexpected or missing grant field")


def _status(state, record):
    if record["status"] != "open":
        return record["status"]
    if record["epoch"] != state["epoch"] or record["payer"] != state["editor"]:
        return "superseded"
    if record["until"] <= state["revision"]:
        return "expired"
    return "open"


def decide(state, command, signers):
    if not isinstance(command, dict):
        raise ValueError("expected a deputy command")
    op, slot = command.get("op"), command.get("slot")
    if not isinstance(slot, str) or not 1 <= len(slot) <= 128:
        raise ValueError("expected a named slot")
    editor = state["editor"]
    slots = state["apps"].setdefault("deputy", {})
    previous = slots.get(slot)
    if op == "grant":
        _fields(command, "holder", "payee", "amount", "until")
        if editor not in signers:
            raise ValueError("editor approval required")
        if previous and _status(state, previous) in ("open", "paid"):
            raise ValueError("slot already granted or paid")
        for role in ("holder", "payee"):
            key = command[role]
            if (not isinstance(key, str) or not re.fullmatch("[0-9a-f]{64}", key)
                    or key == editor):
                raise ValueError(f"invalid {role}")
        if type(command["amount"]) is not int or command["amount"] <= 0:
            raise ValueError("positive integer required")
        # The final allowed finish revision is inclusive.
        if type(command["until"]) is not int or command["until"] < state["revision"] + 2:
            raise ValueError("no revision available for payment")
        record = dict(command, payer=editor, epoch=state["epoch"],
                      issued=state["revision"] + 1)
        grant = digest(["press/deputy/v1", state["name"], record])
        slots[slot] = dict(record, grant=grant, status="open")
        return {"grant": grant, "status": "open"}, [], []

    _fields(command, "grant")
    if not previous or previous["grant"] != command["grant"]:
        raise ValueError("grant does not match this slot")
    if _status(state, previous) != "open":
        raise ValueError("inactive grant")
    if op == "revoke" and editor in signers:
        previous["status"] = "revoked"
        return {"grant": previous["grant"], "status": "revoked"}, [], []
    if op != "finish" or previous["holder"] not in signers:
        raise ValueError("expected editor revocation or holder completion")
    previous["status"] = "paid"
    transfer = [editor, previous["payee"], previous["amount"]]
    return {"grant": previous["grant"], "status": "paid"}, [], [transfer]


def snapshot(state, slot):
    """Extract a private forecast from a checked local state. No signing material."""
    record = state["apps"].get("deputy", {}).get(slot)
    if not record:
        raise ValueError("unknown slot")
    return {
        "epoch": state["epoch"],
        "revision": state["revision"],
        "grant": record["grant"],
        "holder": record["holder"],
        "until": record["until"],
        "status": _status(state, record),
        "covered": state["balances"].get(record["payer"], 0) >= record["amount"],
    }


def rehearse(backup, absent=(), *, known_revision=None):
    """Forecast the next revision only. The backup never authorizes an effect."""
    if known_revision is not None and known_revision != backup["revision"]:
        forecast, reason = "unknown", "refresh the snapshot"
    elif backup["status"] != "open":
        forecast, reason = "blocked", backup["status"]
    elif backup["holder"] in absent:
        forecast, reason = "blocked", "holder unavailable"
    elif not backup["covered"]:
        forecast, reason = "blocked", "insufficient funds at snapshot"
    else:
        forecast, reason = "possible", "holder can finish without editor"
    return {
        "revision": backup["revision"],
        "epoch": backup["epoch"],
        "grant": backup["grant"],
        "until": backup["until"],
        "forecast": forecast,
        "reason": reason,
        "assumptions": [
            "Trusted local snapshot and unchanged ordering head",
            "Ordering host reachable and holder able to sign if present",
            "Next revision only, no reserved funds",
        ],
    }
