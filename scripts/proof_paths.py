#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Find baseline declarations reachable from the published settlement theorems.

Run in a build workspace with the desired sources, e.g.
    python3 scripts/proof_paths.py ~/claude-tmp/my-lane/report
Outputs include exact root types, shortest paths and both halves of the TSV
partition. This is syntactic reachability. A referenced predicate can be an
output, an internal invariant, or a condition that was already discharged.
An unreachable finding can be relevant to a missing join or a different API.
"""
import argparse
from collections import deque
import json
from pathlib import Path
import subprocess

import check_lean_spec_lock as registry

REPO = Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts"
LIFT = REPO / "solana-lift/lean"


def read_roots(path):
    roots = {}
    for line in path.read_text().splitlines():
        group, module, name = line.split("\t")
        if not group or not module or not name or name in roots:
            raise ValueError(f"bad or repeated root: {line}")
        roots[name] = (group, module)
    if not roots:
        raise ValueError("empty root list")
    return roots


def extract(roots, out, built):
    modules = sorted({m for _, m in roots.values()})
    (out / "modules").write_text("\n".join(modules) + "\n")
    (out / "roots").write_text("\n".join(roots) + "\n")
    if not built:
        subprocess.run(["lake", "build", *modules], cwd=LIFT, check=True)
    subprocess.run(["lake", "exe", "olean-audit", "--paths",
                    out / "modules", out / "roots", out / "graph.jsonl"], cwd=LIFT, check=True)


def assumptions():
    # Use the same declarations as the generated assumptions register.
    # Tag projections of reached structures without adding edges to the graph.
    uses, owed = registry.assumption_uses(registry.load_state())
    tags = {}
    for tag, entries in {**uses, "Owed": owed}.items():
        for name, reason in entries:
            tags.setdefault(name, {})[tag] = reason
    return tags


def walk(graph, start, statement):
    """Breadth first, with a separate pass that cannot enter proof bodies."""
    pred = {start: None}
    queue = deque([start])
    while queue:
        n = queue.popleft()
        _, _, kind, types, values, _, _ = graph[n]
        for label, edges in (("type", types), (kind, values)):
            if statement and label == "proof":
                continue
            for dst in edges:
                if dst not in pred:
                    pred[dst] = (n, label)
                    queue.append(dst)
    return pred


def path_to(pred, name):
    path = []
    while pred[name]:
        parent, kind = pred[name]
        path.append([kind, name])
        name = parent
    return path[::-1]


def report(roots, graph, out):
    rows = []
    for f in sorted((SCRIPTS / "lean_known_findings").glob("*.tsv")):
        for line in f.read_text().splitlines():
            rule, name, why = line.split("\t", 2)
            rows.append((f.name, rule, name, why))
    if not rows:
        raise ValueError("empty baseline")
    targets = {r[2] for r in rows}
    tags = assumptions()
    reached = set()
    result = {}
    for root, (group, module) in roots.items():
        _, actual, _, _, _, sig, _ = graph[root]
        if actual != module or not sig:
            raise ValueError(f"expected {root} in {module}, found {actual} or no type")
        hits, used, upstream = {}, {}, {}
        for statement in (True, False):
            pred = walk(graph, root, statement)
            for n in pred:
                user, _, _, _, _, _, fields = graph[n]
                if user in targets and user not in hits:
                    reached.add(user)
                    hits[user] = [statement, path_to(pred, n)]
                if user in tags and user not in used:
                    used[user] = [statement, n]
                for field in fields:
                    if field in tags and field not in used:
                        used[field] = [statement, n]
                if n in roots and n != root and n not in upstream:
                    upstream[n] = path_to(pred, n)
        result[root] = dict(group=group, module=module, signature=sig, hits=hits,
                            assumptions=used, dependencies=upstream, declarations=len(pred))
        print(f"{root}: {len(pred)} declarations, {len(hits)} finding names")
    # Preserve the rule (and distinct rows per name), not just the declaration.
    for hit, label in [(True, "on"), (False, "off")]:
        with (out / (label + ".tsv")).open("w") as f:
            for row in rows:
                if (row[2] in reached) == hit:
                    print(*row, sep="\t", file=f)
    matched = [row for row in rows if row[2] in reached]
    (out / "report.json").write_text(json.dumps(dict(roots=result, rows=matched, total=len(rows),
        assumptions=tags), ensure_ascii=False, separators=(",", ":")) + "\n")
    print(f"{len(roots)} roots, {len(graph)} declarations, {len(matched)} of {len(rows)} rows on paths")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--roots", type=Path, default=SCRIPTS / "settled_batch_roots.tsv")
    parser.add_argument("--built", action="store_true", help="use only after building these exact modules")
    args = parser.parse_args()
    roots = read_roots(args.roots)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    extract(roots, out, args.built)
    graph = {}
    with (out / "graph.jsonl").open() as f:
        for line in f:
            n, *data = json.loads(line)
            graph[n] = data
    report(roots, graph, out)


if __name__ == "__main__":
    main()
