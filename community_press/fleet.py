"""A single shared spare per projection. Trusted editor and operator labels.

Dispatch the masked row off-log only after the assignment commits. The editor
precomputes one expected strip. A matching opening demonstrates knowledge of
that answer under the signed terms, not its provenance or physical execution.
Use high entropy inputs. Public commitments allow guessing small examples.
"""
import re

from .kernel import digest


P = 2**31 - 1


def strip(rows):
    """M31 row times four two-column strips evaluated at spare point nine.

    Public weight W[i,j] = (i+1)**(j+1) mod P for j = 0..7.
    """
    if (type(rows) is not list or not 1 <= len(rows) <= 4096 or
            any(type(x) is not int or not 0 <= x < P for x in rows)):
        raise ValueError("invalid M31 row")
    return [
        sum(x * 9**s * pow(i, 2*s + j + 1, P)
            for i, x in enumerate(rows, 1) for s in range(4)) % P
        for j in range(2)
    ]


def _query(rows):
    return digest(["fleet-row-v1", rows])


def _answer(assignment, rows):
    if _query(rows) != assignment["query"]:
        raise ValueError("wrong row for this assignment")
    return digest(["fleet-output-v1", assignment, strip(rows)])


def primary(job, group, worker_id, observer, rows):
    return dict(op="primary", job=job, group=group, worker=worker_id,
                observer=observer, query=_query(rows))


def assign(job, group, worker_id, observer, rows, fee=1):
    terms = primary(job, group, worker_id, observer, rows)
    terms.pop("op")
    terms["fee"] = fee
    return dict(op="assign", **terms, commitment=digest(_answer(terms, rows)))


def finish(assignment, rows):
    return dict(op="finish", job=assignment["job"], answer=_answer(assignment, rows))


def cancel(assignment):
    return dict(op="cancel", job=assignment["job"])


def _check(ok):
    if not ok:
        raise ValueError("invalid fleet command or assignment")


def _hex(value):
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{64}", value)


def _label(value):
    return isinstance(value, str) and re.fullmatch("[A-Za-z0-9_.:/-]{1,96}", value)


def decide(state, command, signers):
    c = command
    _check(isinstance(c, dict) and _label(c.get("job")))
    op, job = c.get("op"), c["job"]
    book = state["apps"].setdefault("fleet", {})
    editor = state["editor"]
    escrow = digest(["fleet-escrow-v1", state["name"], job])
    if op in ("primary", "assign"):
        fields = {"op", "job", "group", "observer", "query", "worker"}
        if op == "assign":
            fields.update(("fee", "commitment"))
        _check(set(c) == fields)
        worker, observer, group, query = (c[k] for k in ("worker", "observer", "group", "query"))
        _check(_hex(worker) and _hex(query) and _label(group) and _label(observer))
        _check(worker != editor and {editor, worker} <= signers)
        if op == "assign":
            _check(type(c["fee"]) is int and c["fee"] > 0 and _hex(c["commitment"]))
        record = book.setdefault(job, {"groups": {}, "workers": {}, "observers": {}})
        # Seal the primary roster on activation. An acknowledged cancellation
        # can return money, never a second view or a second activation.
        _check("assignment" not in record and worker not in record["workers"])
        _check(record["groups"].get(group, query) == query)
        if record["observers"].get(observer, query) != query:
            raise ValueError("observer would see two droplets")
        record["groups"][group] = query
        record["workers"][worker] = observer
        record["observers"][observer] = query
        terms = {k: v for k, v in c.items() if k not in ("op", "commitment")}
        effects = [dict(kind="dispatch", role=op, assignment=terms)]
        if op == "primary":
            return {"primary": terms}, effects, []
        record.update(assignment=terms, commitment=c["commitment"],
                      payer=editor, status="active")
        return {"assignment": terms}, effects, [[editor, escrow, c["fee"]]]

    record = book.get(job, {})
    _check(record.get("status") == "active")
    terms = record["assignment"]
    worker = terms["worker"]
    _check(worker in signers)
    if op == "finish":
        _check(set(c) == {"op", "job", "answer"} and _hex(c["answer"]))
        if digest(c["answer"]) != record["commitment"]:
            raise ValueError("unexpected strip answer")
        recipient, status = worker, "paid"
    else:
        _check(op == "cancel" and set(c) == {"op", "job"} and record["payer"] in signers)
        recipient, status = record["payer"], "refunded"
    record["status"] = status
    return {"job": job, "status": status}, [], [[escrow, recipient, terms["fee"]]]
