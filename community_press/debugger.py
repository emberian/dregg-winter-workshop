"""Compare local decisions on two copies of one press snapshot.

Scripts contain (app, command, assumed public signer IDs) and observe(label)
breakpoints. Use only public inputs already available to this caller. Pure
trusted apps cannot fetch answers. Authors must mark new observations in
their scripts. The printer's quote has a built-in breakpoint too.

Reports contain neither signed envelopes nor dispatchable effects. Costs
are gross debits through successful hypothetical steps, excluding promises
of later payment. Nothing here reserves funds or authenticates a signer.
"""

from copy import deepcopy
from dataclasses import dataclass
from itertools import zip_longest

from .kernel import canonical


@dataclass(frozen=True)
class _Observation:
    label: str


def observe(label):
    """Stop before asking anyone for this information, even on a discarded fork."""
    if type(label) is not str or not label:
        raise ValueError("expected a public observation label")
    return _Observation(label)


def _branch(preview, snapshot, script):
    state = deepcopy(snapshot)
    steps, costs, trace = [], {}, []
    stop = None
    for at, item in enumerate(script, 1):
        if not isinstance(item, _Observation):
            app, command, signers = item
            if app == "desk" and isinstance(command, dict) and command.get("op") == "quote":
                item = observe("printer unit price")
        if isinstance(item, _Observation):
            stop = {"at": at, "kind": "observation", "label": item.label}
            trace.append({"stop": stop})
            break
        ids = sorted(signers)
        event = {"app": app, "authority": ids, "command": canonical(command)}
        trace.append(event)
        old_editor = state["editor"]
        try:
            receipt = preview(state, app, deepcopy(command), ids)
        except ValueError as exc:
            stop = {"at": at, "kind": "refusal", "reason": str(exc)}
            event["stop"] = stop
            break
        debits = {}
        for payer, _, amount in receipt["transfers"]:
            debits[payer] = debits.get(payer, 0) + amount
            costs[payer] = costs.get(payer, 0) + amount
        event["result"] = canonical(receipt["result"])
        for key in ("effects", "transfers"):
            if receipt[key]:
                event[key] = canonical(receipt[key])
        if state["editor"] != old_editor:
            event["editor"] = state["editor"]
        steps.append({"app": app, "assumed_signers": ids, "debits": debits,
                      "effect_count": len(receipt["effects"])})
    return {"steps": steps, "costs": costs, "stop": stop}, trace


def compare(node, left, right):
    """Return one-based divergence indices. No difference in the prefix says
    nothing about events beyond either breakpoint.
    """
    snapshot = node.state()
    a, a_trace = _branch(node.preview_step, snapshot, left)
    b, b_trace = _branch(node.preview_step, snapshot, right)
    report = {"hypothetical": True, "base_head": snapshot["head"],
              "base_revision": snapshot["revision"], "left": a, "right": b,
              "first_difference": None, "reasons": [],
              "first_effect_or_authority": None}
    for at, (x, y) in enumerate(zip_longest(a_trace, b_trace, fillvalue={}), 1):
        changes = sorted(key for key in x.keys() | y.keys() if x.get(key) != y.get(key))
        if changes and report["first_difference"] is None:
            report.update(first_difference=at, reasons=changes)
        relevant = {"authority", "transfers", "effects", "editor"}.intersection(changes)
        if relevant:
            report["first_effect_or_authority"] = {"at": at, "reasons": sorted(relevant)}
            break
    return report
