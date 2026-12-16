"""Run closed Lean control tables against a role's private effect handlers.

A Boolean is a *returned* observation. Failure to return (including after
a side effect) propagates to the supervisor. No PC is a restart token.
"""
from lease_program import OBSERVER, OBSERVER_MAP, WORKER


def _check(ok):
    if not ok:
        raise RuntimeError("activity control mismatch")


async def execute(code, handlers, *, trace=None):
    """Dispatch an operation only after the observer agrees it is next.

    Trace is an optional local diagnostic list. It contains no payloads but
    even the sequence of operation names is private. None means interrupted.
    """
    pc, rows = code
    observing = code is WORKER
    watch, audit = OBSERVER
    while True:
        ins = rows[pc]
        if type(ins) is bool:
            if observing:
                _check(audit[watch] is ins)
            return ins
        name, yes, no = ins
        _check(0 <= yes < pc and 0 <= no < pc)
        visible = OBSERVER_MAP.get(name, name) if observing else None
        if visible is not None:
            expected, pos, neg = audit[watch]
            _check(visible == expected and 0 <= pos < watch and 0 <= neg < watch)
        if trace is not None:
            trace.append((name, None))
        answer = await getattr(handlers, name)()
        _check(type(answer) is bool)
        if trace is not None:
            trace[-1] = name, answer
        if visible is not None:
            watch = pos if answer else neg
        pc = yes if answer else no
