"""Finite recovery plans over confirmed operations and observable cuts.

Turn costs are nonnegative integers in a role's own unit. A role denotes one
liquid balance, so use the same role for all operations drawing on one purse.
Count a transfer as a debit followed by a credit to the receiving role. Do
not introduce a crash between them if the transfer is atomic.

`choose` selects one action before its consequences are known. `every`
represents alternative outcomes the participant can distinguish when
deciding what to do next. For example, after every(clean=..., lost=...)
a later choose(...) may react to the loss. Model an ambiguous reply with
a common decision *before* every, or require fresh observations first.
Model a crash before broadcast and a crash after commitment as different
edges. No state is implicitly rolled back.

The caller supplies evidence and authority labels, including their scopes
and freshness. Put a consumed right in both needs and loses. This module
plans; it does not inspect signatures, reserve capital or consume rights.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from itertools import product


def _number(x: int) -> None:
    if type(x) is not int or x < 0:
        raise ValueError("expected a nonnegative integer")


def _label(s: str) -> None:
    if not isinstance(s, str) or not s:
        raise ValueError("expected a nonempty label")


def _resources(values) -> frozenset[str]:
    if isinstance(values, (str, bytes)):
        raise TypeError("pass an iterable of labels")
    result = frozenset(values)
    for value in result:
        _label(value)
    return result


@dataclass(frozen=True, slots=True)
class Turn:
    """A single committed transition.

    The fee must leave the floor intact. The debit must be fundable before
    the credit arrives; the committed balance must again meet the floor.
    The clock waits *through* earliest, then advances slots (a worst-case
    duration including confirmation). Completion must be strictly before
    deadline. At expiry the sweep may start with earliest set to expiry.
    """

    name: str
    role: str
    fee: int = 0
    floor: int = 0
    debit: int = 0
    credit: int = 0
    needs: tuple[str, ...] = ()
    grants: tuple[str, ...] = ()
    loses: tuple[str, ...] = ()
    slots: int = 0
    earliest: int = 0
    deadline: int | None = None

    def __post_init__(self):
        _label(self.name)
        _label(self.role)
        for x in (
            self.fee,
            self.floor,
            self.debit,
            self.credit,
            self.slots,
            self.earliest,
        ):
            _number(x)
        if self.deadline is not None:
            _number(self.deadline)
        for name in ("needs", "grants", "loses"):
            object.__setattr__(
                self, name, tuple(sorted(_resources(getattr(self, name))))
            )
        if set(self.grants).intersection(self.loses):
            raise ValueError("cannot grant and lose the same label at one step")


@dataclass(frozen=True, slots=True)
class _Branch:
    all_outcomes: bool
    arms: tuple[tuple[str, _Sequence], ...]


@dataclass(frozen=True, slots=True)
class _Sequence:
    items: tuple[Turn | _Branch, ...]


def seq(*steps) -> _Sequence:
    """Compose plans in order. seq() does nothing."""
    items = []
    for item in steps:
        if isinstance(item, _Sequence):
            items.extend(item.items)
        elif isinstance(item, (Turn, _Branch)):
            items.append(item)
        else:
            raise TypeError("expected Turn, seq, choose or every")
    return _Sequence(tuple(items))


def _branch(all_outcomes: bool, arms: dict) -> _Branch:
    if not arms:
        raise ValueError("empty branch")
    for label in arms:
        _label(label)
    return _Branch(
        all_outcomes, tuple((name, seq(step)) for name, step in arms.items())
    )


def choose(**named_plans) -> _Branch:
    """One participant decision. Keep alternative strategies separate."""
    return _branch(False, named_plans)


def every(**named_plans) -> _Branch:
    """All observable alternatives must be recoverable from the same purse."""
    return _branch(True, named_plans)


@dataclass(frozen=True, slots=True)
class Path:
    """One trace, hypothetical if a timed or resource prerequisite failed."""

    labels: tuple[str, ...]
    steps: tuple[str, ...]
    held: frozenset[str]
    end: int
    required: dict[str, int]
    missing: frozenset[str]


@dataclass(frozen=True, slots=True)
class Strategy:
    """One contingent policy, including one path for each possible outcome."""

    paths: tuple[Path, ...]
    required: dict[str, int] = field(init=False)
    missing: frozenset[str] = field(init=False)

    def __post_init__(self):
        # No prefunding transfer between roles after learning the outcome is
        # assumed. Reserve enough per role for all its possible paths.
        required, missing = {}, set()
        for path in self.paths:
            for role, amount in path.required.items():
                required[role] = max(required.get(role, 0), amount)
            missing.update(path.missing)
        object.__setattr__(self, "required", required)
        object.__setattr__(self, "missing", frozenset(missing))

    def fits(self, balances: Mapping[str, int]) -> bool:
        for amount in balances.values():
            _number(amount)
        return not self.missing and all(
            balances.get(role, 0) >= amount for role, amount in self.required.items()
        )


def _path(turns, labels, held, now, goals) -> Path:
    missing = set()
    for t in turns:
        missing.update(set(t.needs) - held)
        now = max(now, t.earliest) + t.slots
        if t.deadline is not None and now >= t.deadline:
            missing.add("deadline:" + t.name)
        held = held.difference(t.loses).union(t.grants)

    missing.update(goals - held)
    required = {}
    for t in reversed(turns):
        # ExitLiquidity.required projected onto this role. No credit
        # arriving in another purse can ever reimburse the debit here.
        after = max(t.floor, required.get(t.role, 0))
        required[t.role] = t.fee + max(t.floor, t.debit + max(0, after - t.credit))
    return Path(
        labels, tuple(t.name for t in turns), held, now, required, frozenset(missing)
    )


def compile_plan(plan, *, held=(), now=0, goals=(), limit=4096) -> tuple[Strategy, ...]:
    """Return all strategies, including diagnostics for infeasible ones.

    Search bounded by total path occurrences across strategies and by 128
    branch decisions per path. Exhaustion raises ValueError, never a partial
    quote. Deadline misses appear as deadline:<step> in missing. A resource
    acquired too late does not clear an earlier missing requirement.
    Every path must end holding the receiver's goals. E.g. a path returning
    the stage rent does not meet a goal of paying the recipient. Empty goals
    check feasibility of the specified operations only.
    """
    _number(now)
    _number(limit)
    if not limit:
        raise ValueError("zero search limit")
    held = _resources(held)
    goals = _resources(goals)

    def walk(items, prefix, labels, budget):
        for i, branch in enumerate(items):
            if isinstance(branch, Turn):
                continue
            if len(labels) >= 128:
                raise ValueError("branch nesting limit")
            prefix = prefix + items[:i]
            tail = items[i + 1 :]
            # Each child contributes at least one path. Charge sibling
            # paths while descending to bound even a deeply shared DAG.
            if len(branch.arms) > budget:
                raise ValueError("path budget")
            children = []
            remaining = budget
            for name, arm in branch.arms:
                options = walk(arm.items + tail, prefix, labels + (name,), remaining)
                remaining -= sum(map(len, options))
                children.append(options)
            if not branch.all_outcomes:
                return tuple(option for child in children for option in child)
            # Cartesian product of decisions conditional on distinct observed
            # outcomes. A choice *before* the cut is outside this product.
            paths, ways = 0, 1
            for child in children:
                paths = paths * len(child) + ways * sum(map(len, child))
                if paths > budget:
                    raise ValueError("path budget")
                ways *= len(child)
            return tuple(
                tuple(p for arm in choice for p in arm) for choice in product(*children)
            )
        if budget < 1:
            raise ValueError("path budget")
        return ((_path(prefix + items, labels, held, now, goals),),)

    return tuple(Strategy(paths) for paths in walk(seq(plan).items, (), (), limit))
