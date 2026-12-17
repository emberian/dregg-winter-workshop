"""A voluntary deposit into an enduring, council-controlled test account."""
from .kernel import digest, require


def decide(state, command, signers):
    account = digest(["press/treasury/v1", state["name"]])
    funds = state["apps"].setdefault("treasury", {"paid": {}})
    amount = command.get("amount")
    require(type(amount) is int and amount > 0, "bad amount")
    if set(command) == {"deposit", "amount"}:
        payer = command["deposit"]
        require(payer in signers, "depositor approval")
        return {"account": account}, [], [[payer, account, amount]]
    require(set(command) == {"invoice", "payee", "amount"} and
            len(set(state["council"]) & signers) >= 2, "current council majority")
    invoice = command["invoice"]
    require(type(invoice) is str and 0 < len(invoice) <= 128 and
            invoice not in funds["paid"], "invalid or paid invoice")
    funds["paid"][invoice] = state["revision"] + 1
    return {"invoice": invoice}, [], [[account, command["payee"], amount]]
