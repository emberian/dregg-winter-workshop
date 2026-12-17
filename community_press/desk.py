"""Print mandates survive an editor change. Only the explanation stays editable.

The signing editor accepts any single printer quote within the formula and
limit. Payment buys the quoted order. This pilot has no reserve or evidence
of physical printing. A successful finish still requires available funds.
"""

import re


def _positive(value):
    if type(value) is not int or not 0 < value < 2**63:
        raise ValueError("expected a positive 63-bit integer")
    return value


def _require(signer, signers):
    if signer not in signers:
        raise ValueError("missing desk authorization")


def _price(job, unit):
    copies = job["copies"]
    if job["rule"] == "per_pair":
        copies = (copies + 1) // 2
    elif job["rule"] != "per_copy":
        raise ValueError("unknown print tariff")
    amount = copies * unit
    if amount > job["limit"]:
        raise ValueError("print quote exceeds signed limit")
    return amount


def decide(state, command, signers):
    if not isinstance(command, dict):
        raise ValueError("expected a desk command")
    op = command.get("op")
    issue = _positive(command.get("issue"))
    jobs = state["apps"].get("desk", {})
    key = str(issue)
    if op == "open":
        _require(state["editor"], signers)
        fields = {"op", "issue", "printer", "copies", "limit"}
        if set(command) not in (fields, fields | {"rule"}) or key in jobs:
            raise ValueError("invalid or duplicate mandate")
        printer = command["printer"]
        if (not isinstance(printer, str) or not re.fullmatch("[0-9a-f]{64}", printer)
                or printer == state["editor"]):
            raise ValueError("expected a distinct printer key")
        rule = command.get("rule", "per_copy")
        if rule not in ("per_copy", "per_pair"):
            raise ValueError("unknown print tariff")
        job = {
            "payer": state["editor"], "printer": printer,
            "copies": _positive(command["copies"]), "limit": _positive(command["limit"]),
            "rule": rule, "unit": None, "amount": None, "explanation": None,
        }
        _price(job, 1)  # At least one positive quote must fit.
        state["apps"].setdefault("desk", {})[key] = job
        return {"issue": issue, "rule": rule}, [], []

    if key not in jobs:
        raise ValueError("no print mandate")
    job = jobs[key]
    if op == "explain" and set(command) == {"op", "issue", "text"}:
        _require(state["editor"], signers)
        text = command["text"]
        if not isinstance(text, str) or not text.strip() or len(text) > 512:
            raise ValueError("expected 1–512 characters of explanation")
        job["explanation"] = text
        return {"issue": issue, "explanation": text}, [], []

    _require(job["printer"], signers)
    if op == "quote" and set(command) == {"op", "issue", "unit"}:
        if job["unit"] is not None:
            raise ValueError("already quoted")
        unit = _positive(command["unit"])
        amount = _price(job, unit)
        job["unit"] = unit
        return {"issue": issue, "amount": amount}, [], []

    if op == "finish" and set(command) == {"op", "issue"}:
        if job["unit"] is None or job["amount"] is not None:
            raise ValueError("need an outstanding quote")
        amount = _price(job, job["unit"])
        job["amount"] = amount
        transfer = [job["payer"], job["printer"], amount]
        return {"issue": issue, "amount": amount, "explanation": job["explanation"]}, [], [transfer]

    raise ValueError("unknown desk command or unexpected fields")
