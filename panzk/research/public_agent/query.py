"""Compile a requested public answer back to the bank and release-clock facts.

A direct answer proves the requested observation and that its release slot
has been reached on the selected history. To show publication use agent.py
answer with a pinned checkpoint. These two judgments are deliberately distinct.
"""
import argparse
import gzip
import json
from pathlib import Path
import sys
import zlib

if __package__:
    from .agent import REQUESTS, chain, encode, observations, output, project, require
else:
    from agent import REQUESTS, chain, encode, observations, output, project, require


def requirements(ids, reader):
    require(type(ids) is list and ids and all(type(i) is int and 0 <= i < len(REQUESTS)
                                              for i in ids), "unknown request")
    names = {}
    for i in ids:
        release, name, _ = REQUESTS[i]
        start = reader.orders[name]["slot"]
        require(start <= release, "observation after release")
        names[name] = max(release, names.get(name, start))
    # Each bank read authenticates its own start slot. Check each subsequent
    # edge only once, even when two requests need overlapping suffixes.
    edges = sorted({s for n, end in names.items()
                    for s in range(reader.orders[n]["slot"] + 1, end + 1)})
    return list(names), edges


def issue(ids, reader, policy, destination):
    """Package evidence only. A sender never chooses which requests to accept."""
    names, edges = requirements(ids, reader)
    chosen, registration, _ = reader._select(names, policy)
    destination.mkdir()
    for bank, files in chosen:
        folder = destination/bank["mode"]/"packets"/bank["packet"]
        folder.mkdir(parents=True)
        for source, size in files:
            (folder/source.name).write_bytes(observations._read(source, size))
    (destination/"registration.json").write_bytes(
        observations._read(registration, observations._size(registration)))
    if edges:
        packets = {p["slot"]: p for p in chain.packets()}
        (destination/"release.gz").write_bytes(gzip.compress(encode([packets[s] for s in edges]), mtime=0))


def resolve(ids, reader, policy):
    names, edges = requirements(ids, reader)
    rows, cost = reader.observe(names, policy)
    facts = {row["name"]:row for row in rows}
    heads = {row["slot"]: row["block"] for row in rows}
    release_bytes = 0
    if edges:
        path = reader.root/"release.gz"
        release_bytes = observations._size(path)
        # The only untrusted clock input is the supplied suffix. No local
        # fallback to the production fixture if any requested edge is missing.
        with gzip.open(path, "rb") as f:
            data = f.read(65537)
        require(len(data) <= 65536, "release witness too large")
        packets = json.loads(data)
        require(type(packets) is list and len(packets) == len(edges), "incomplete release")
        for slot, packet in zip(edges, packets, strict=True):
            prior = {"slot":slot-1, "block":heads[slot-1]}
            current, _ = chain.advance(prior, packet, reader.cert)
            require(current["slot"] == slot and current["block"] == heads.get(slot, current["block"]),
                    "release on another fork")
            heads[slot] = current["block"]
    cost["release_bytes"] = release_bytes
    cost["total_bytes"] = cost["packet_bytes"] + cost["registration_bytes"] + release_bytes
    cost["clock_edges"] = edges
    # Return only after every dependency passed, with caller order and repeats.
    return [output(i, *project(facts[REQUESTS[i][1]], REQUESTS[i][2])) for i in ids], cost


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["pack","check","list"])
    p.add_argument("ids", type=int, nargs="*")
    p.add_argument("--evidence", type=Path, help="source for pack, received directory for check")
    p.add_argument("--trusted", type=Path, help="receiver's independent anchor and orders")
    p.add_argument("--output", type=Path, help="new packet directory")
    p.add_argument("--cert", type=Path, default=chain.CERT)
    p.add_argument("--policy", choices=["public","omitted"], default="public")
    args = p.parse_args()
    if args.action == "list":
        for i, (slot,name,field) in enumerate(REQUESTS):
            print(f"{i:2}  slot {slot}  {name:7}  {field}")
        return
    if not args.trusted or not args.evidence:
        p.error("choose independent --trusted policy and --evidence")
    reader = observations.Reader(args.evidence, args.cert, trusted=args.trusted)
    if args.action == "pack":
        if not args.output:
            p.error("choose --output")
        issue(args.ids, reader, args.policy, args.output)
    else:
        answers, cost = resolve(args.ids, reader, args.policy)
        print(json.dumps(dict(answers=answers, costs=cost), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, EOFError, zlib.error) as exc:
        sys.exit(f"refused ({exc})")
