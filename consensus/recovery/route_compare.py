"""Minimum Run10 evidence to retain before a specified packet loss.

Run from consensus/agave with the Agave Python environment, frozen-cert
and bank-xof. Supply the directory from evidence.prepare, evidence from
scripts/check-public-agent, a locally approved ELF, and the existing
consensus/retention/Select.lean executable. Only observations are issued.

    python -B ../recovery/route_compare.py NATIVE AGENT ELF SELECT --save NEW_DIR
    python -B ../recovery/route_compare.py resume NEW_DIR REQUEST_PIN

Keep the printed request pin separately. The default export is the warm
profile. Its ELF stays with the receiver. Without --approved ELF the second
command operates after loss of that file. Retention counts payload bytes,
not the cost of the planning scan, staging, software or local policy.

The finite catalog treats each native transport and each bank/mode packet
as a loss unit. Losing either part of a proof removes the whole packet.
The fragment registration is a single shared resource. The approved ELF
is separate local equipment. Storage assumes one copy per unit, no coding,
no new derivations, retained verifiers and independent Run10 trust inputs.
The loss scenarios concern absence. Corruption stops verification.
"""
import argparse
import hashlib
import itertools
import json
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

if __package__:
    from . import evidence
    from .plan import Turn, compile_plan, every, seq
else:
    import evidence
    from plan import Turn, compile_plan, every, seq

NATIVE = ("full", "history-full", "compact", "history-compact")
ELF = "approved.so"
REG = "registration.json"


@dataclass(frozen=True)
class Demand:
    """Selected by the receiver. The archive supplies neither pins nor labels."""
    names: tuple[str, ...] = evidence.DEFAULT
    omitted: bool = False

    def __post_init__(self):
        if type(self.names) is not tuple or type(self.omitted) is not bool:
            raise ValueError("expected an immutable ordered request")
        evidence.expected_facts(self.names)

    def pin(self):
        _, obs = evidence._receiver()
        scope = ["Run10/observations/v1", obs.SCOPE, obs.REG, obs.BLOCKS,
                 self.names, evidence.expected_facts(self.names), self.omitted]
        return hashlib.sha256(json.dumps(scope, sort_keys=True).encode()).hexdigest()


def _layout():
    _, obs = evidence._receiver()
    files_by_group = {ELF: (ELF,), REG: (REG,)}
    files_by_group.update({label: (label + ".gz",) for label in NATIVE})
    for mode, files in obs.FORMATS.items():
        for bank in sorted(set(obs.PACKET.values())):
            files_by_group[f"{mode}-{bank}"] = tuple(
                f"{mode}/packets/{bank}/{name}" for name in files)
    return files_by_group


def inventory(native, agent, approved=None):
    """Snapshot bounded files. Count duplicate registration bytes only once."""
    _, obs = evidence._receiver()
    sources = {name: [(Path(native) if name in NATIVE else Path(agent)) / rel
                      for rel in paths]
               for name, paths in _layout().items() if name not in (REG, ELF)}
    if approved is not None:
        sources[ELF] = [Path(approved)]
    for base in ("", *obs.FORMATS):
        file = Path(agent) / base / REG
        if file.is_file():
            sources[REG] = [file]
            break
    return {
        name: tuple(obs._read(file, obs._size(file)) for file in files)
        for name, files in sources.items() if all(file.is_file() for file in files)
    }


def _cost(items, groups):
    return sum(len(raw) for g in groups if g != ELF for raw in items[g])


def _routes(request):
    _, obs = evidence._receiver()
    if not request.omitted:
        for name in NATIVE:
            yield frozenset([name, ELF] if name.endswith("compact") else [name])
    banks = tuple(dict.fromkeys(obs.PACKET[k] for k in request.names))
    modes = ("proof",) if request.omitted else tuple(obs.FORMATS)
    for mix in itertools.product(modes, repeat=len(banks)):
        yield frozenset([REG, *(f"{mode}-{bank}" for mode, bank in zip(mix, banks))])


def _write(work, remaining):
    layout = _layout()
    for group, files in remaining.items():
        if group not in layout:
            raise ValueError("unknown artifact")
        for rel, raw in zip(layout[group], files, strict=True):
            path = work / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as f:
                f.write(raw)


def save(path, items, kept):
    """Export the selected payloads only. The caller separately keeps pins and ELF."""
    work = Path(path)
    work.mkdir()
    _write(work, {g: items[g] for g in kept if g != ELF})


def resume(request, pin, remaining, *, limit=None):
    """Cold entry. Needs no original catalog, selected plan or remembered result."""
    if request.pin() != pin:
        raise ValueError("request changed")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        _write(work, remaining)
        return evidence.recover(
            work, approved=work / ELF if ELF in remaining else None,
            requests=request.names, omitted=request.omitted, budget=limit,
        )


def _powerset(groups):
    names = sorted(groups)
    for size in range(len(names) + 1):
        yield from map(frozenset, itertools.combinations(names, size))


@dataclass(frozen=True)
class Route:
    name: str
    needs: frozenset[str]
    transfer: int


class Catalog:
    """Receiver-owned read-only experiment over a fixed snapshot of Run10 evidence."""

    def __init__(self, request, items):
        self.request = request
        self.pin = request.pin()
        self.items = dict(items)
        self.records = None
        self.routes = []
        for groups in _routes(request):
            if not groups <= self.items.keys():
                continue
            result = resume(request, self.pin, {g: self.items[g] for g in groups})
            records = tuple(result["records"])
            if self.records is not None and self.records != records:
                raise ValueError("different EVM inputs")
            self.records = records
            cost = _cost(self.items, groups)
            if cost != result["transfer_bytes"]:
                raise ValueError("unexpected transfer cost")
            self.routes.append(Route(result["route"], groups, cost))
        if not self.routes:
            raise ValueError("no verified route")
        self.routes.sort(key=lambda r: (r.transfer, r.name))

    def _cheapest(self, held, limit):
        return next((r for r in self.routes if r.needs <= held and r.transfer <= limit), None)

    def select(self, binary, cuts, *, warm, limit=1 << 32):
        """Minimize total retained wire bytes across all named loss scenarios.

        A previously installed ELF is sunk and can itself be lost. The cold
        profile cannot use it. A shared file costs once and disappears from
        *every* dependent route on loss. Comparisons are catalog relative.
        """
        if not cuts or type(warm) is not bool or type(limit) is not int or limit < 0:
            raise ValueError("invalid retention query")
        available = set().union(*(r.needs for r in self.routes))
        if any(not isinstance(lost, (set, frozenset)) or not lost <= self.items.keys()
               for lost in cuts.values()):
            raise ValueError("unknown loss")
        prior = available & {ELF} if warm else set()
        rows = []
        for candidate in _powerset(available - {ELF}):
            kept = candidate | prior
            coverage = [i for i, lost in enumerate(cuts.values())
                        if self._cheapest(kept - lost, limit) is not None]
            rows.append((candidate, _cost(self.items, candidate), coverage))
        required = list(range(len(cuts)))
        args = [binary, ",".join(map(str, required))]
        args.extend(",".join(map(str, [cost, *covered])) for _, cost, covered in rows)
        verdict = subprocess.check_output(args, text=True).strip()
        if verdict == "hold":
            raise ValueError("no surviving selection")
        op, index, price = verdict.split()
        candidate, cost, covered = rows[int(index)]
        if op != "keep" or covered != required or int(price) != cost:
            raise ValueError("unbound retention output")
        return candidate | prior

    def exercise(self, binary, cuts, *, warm, limit=1 << 32):
        kept = self.select(binary, cuts, warm=warm, limit=limit)
        routes, paths, checked = {}, {}, {}
        for label, lost in cuts.items():
            surviving = kept - lost
            route = self._cheapest(surviving, limit)
            if surviving not in checked:
                remaining = {g: self.items[g] for g in surviving}
                checked[surviving] = resume(self.request, self.pin, remaining, limit=limit)
            actual = checked[surviving]
            if tuple(actual["records"]) != self.records:
                raise ValueError("settlement inputs changed")
            if (actual["route"], actual["transfer_bytes"]) != (route.name, route.transfer):
                raise ValueError("archive and compiled plan disagree")
            routes[label] = route.name
            paths[label] = seq(
                Turn("lose", "wire", loses=tuple(lost)),
                Turn("read", "wire", needs=tuple(route.needs), fee=route.transfer,
                     grants=tuple(actual["facts"])),
            )
        (plan,) = compile_plan(every(**paths), held=kept,
                               goals=evidence.expected_facts(self.request.names))
        if not plan.fits({"wire": limit}):
            raise ValueError("recovery compiler refused")
        return dict(retained=sorted(kept - {ELF}), retained_bytes=_cost(self.items, kept),
                    local_elf_bytes=len(self.items[ELF][0]) if ELF in kept else 0,
                    worst_transfer=plan.required["wire"], routes=routes)


def compare(archive, binary, names=evidence.DEFAULT):
    catalog = Catalog(Demand(tuple(names)), archive)
    losses = {"intact": set(), **{g: {g} for g in archive}}
    payload = {k: v for k, v in losses.items() if k not in (ELF, REG)}
    return dict(
        request=catalog.pin, labels=names, evm_inputs=catalog.records,
        alternatives={r.name: r.transfer for r in catalog.routes},
        warm=catalog.exercise(binary, losses, warm=True),
        cold=catalog.exercise(binary, losses, warm=False),
        registration_survives=catalog.exercise(binary, payload, warm=False),
    )


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    if argv[:1] == ["resume"]:
        parser.add_argument("archive", type=Path)
        parser.add_argument("pin")
        parser.add_argument("--approved", type=Path)
        parser.add_argument("--limit", type=int)
        parser.add_argument("--names", nargs="+", default=evidence.DEFAULT)
        parser.add_argument("--omitted", action="store_true")
        args = parser.parse_args(argv[1:])
        demand = Demand(tuple(args.names), omitted=args.omitted)
        items = inventory(args.archive, args.archive, args.approved)
        return resume(demand, args.pin, items, limit=args.limit)
    for arg in ("native", "agent", "approved", "selector"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--profile", choices=("warm", "cold", "registration_survives"),
                        default="warm")
    args = parser.parse_args(argv)
    items = inventory(args.native, args.agent, args.approved)
    report = compare(items, args.selector)
    if args.save is not None:
        save(args.save, items, report[args.profile]["retained"])
    return report


if __name__ == "__main__":
    print(json.dumps(main(sys.argv[1:])))
