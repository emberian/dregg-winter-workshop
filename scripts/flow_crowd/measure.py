# SPDX-License-Identifier: AGPL-3.0-or-later
"""Read a private local trial on its own host. Print aggregates only.

    python3 -B measure.py /path/to/run 50

The trusted driver uses one observer.Traffic per person. It appends its
begin/finish events plus zero-based person to events.jsonl, even on error
(status 0 on transport failure). status.jsonl is sampled from /status, tagged
with n="sequencer" and t. All times are monotonic seconds from crowd start.
people.jsonl has person and rc (124 for a driver cutoff). Store each pinned
journey's untouched stdout and stderr separately under p{person}/log and
p{person}/error. Keep those private. Never feed an HTTP reply to wallet().

Only the pinned client opens notes. A missing pair of verified results leaves
both legs unconfirmed. No attempt is made to learn which encrypted order is
the buy. Retries of identical bytes count once in order denominators. A
received response, an inclusion report and the sampled L1 cursor are separate
observations. None establishes that a wallet was paid.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from observer import distribution, summarize, wallet

EXPIRED = "this network takes no private order any more"
KINDS = {"busy", "gateway", "timeout", "unbound", "received", "unknown", "rejected", "included"}
RESULTS = {"resting", "unmatched", "collect", "outputs"}


def read(path):
    return path.read_text(errors="replace") if path.is_file() else ""


def rows(path):
    return [json.loads(line) for line in read(path).splitlines()]


def classify(evidence, rc, error, posted):
    if evidence:
        return "checked"
    if rc is None:
        return "no_record"
    if rc == 124:
        return "cutoff"
    if rc == 0:
        return "no_openings"
    if EXPIRED in error:
        return "expired_after_submit" if posted else "expired_before_submit"
    if "local order refusal" in error:
        return "refused"
    if "not in " in error or "timed out" in error.lower():
        return "timed_out"
    return "other_error"


def lifecycle(events, samples):
    requests = {(e["person"], e["request"]): e for e in events if "start" in e}
    responses = {(e["person"], e["request"]): e for e in events if "end" in e}
    starts, received, included = {}, {}, {}
    people = defaultdict(set)
    took = defaultdict(list)
    for k, e in sorted(requests.items(), key=lambda item: item[1]["start"]):
        i = e["person"]
        key = (i, e["order"])
        if not e["poll"]:
            starts.setdefault(key, e["start"])
        r = responses.get(k)
        if r is None:
            people["in_flight"].add(i)
            continue
        status, kind, end = r["status"], r["kind"], r["end"]
        if status == 0:
            people["transport_error"].add(i)
        elif end - e["start"] > 6:
            people["late_proxy_answer"].add(i)
        people[("poll_" if e["poll"] else "post_") + str(status)].add(i)
        people[kind].add(i)
        if not e["poll"] and status == 202 and kind == "received":
            received[key] = min(received.get(key, end), end)
            took["received_post"].append(end - e["start"])
        if kind == "included" and (key not in included or end < included[key]["end"]):
            included[key] = r
    first = {}
    for (i, _), start in starts.items():
        first[i] = min(first.get(i, start), start)
    earliest = {}
    for key, t in received.items():
        i = key[0]
        earliest[i] = min(earliest.get(i, t), t)
        if key in included:
            took["received_to_inclusion"].append(included[key]["end"] - t)
    took["person_first_post_to_received"] = [t - first[i] for i, t in earliest.items()]
    times = Counter()
    for key, r in included.items():
        passage = min((s["t"] for s in samples if type(s.get("l1_seq")) is int
                       and s["l1_seq"] > r["seq"]), default=None)
        if passage is None:
            times["not_observed"] += 1
        elif passage < starts[key]:
            times["before_submit"] += 1
        else:
            delta = passage - r["end"]
            times["before_reply" if delta < 0 else "at_or_after_reply"] += 1
            took["cursor_minus_inclusion"].append(delta)
    seqs = [r["seq"] for r in included.values()]
    return dict(affected={k: len(ids) for k, ids in people.items()},
                first_post=min(starts.values(), default=None),
                last_distinct_post=max(starts.values(), default=None),
                received_orders=len(received), received_people=len(earliest),
                received_without_inclusion=len(received.keys() - included.keys()),
                included_without_received=len(included.keys() - received.keys()),
                first_included_seq=min(seqs, default=None), last_included_seq=max(seqs, default=None),
                sampled_cursor=times, seconds={k: distribution(v) for k, v in took.items()})


def measure(root, planned):
    if planned <= 0:
        raise ValueError("positive planned count required")
    reports = {}
    for row in rows(root / "people.jsonl"):
        i = row["person"]
        if type(i) is not int or i not in range(planned) or i in reports:
            raise ValueError("unexpected or duplicate journey")
        reports[i] = row["rc"]
    events = rows(root / "events.jsonl")
    for e in events:
        if "end" in e and (type(e["status"]) is not int or e["kind"] not in KINDS
                           or ("result" in e and e["result"] not in RESULTS)):
            raise ValueError("unexpected event")
    posted = {e["person"] for e in events if "start" in e and not e["poll"]}
    people = {}
    reasons = Counter()
    for i in range(planned):
        folder = root / f"p{i}"
        people[i] = wallet(read(folder / "log").splitlines())
        reasons[classify(people[i], reports.get(i), read(folder / "error"), i in posted)] += 1
    samples = [s for s in rows(root / "status.jsonl") if s["n"] == "sequencer" and "error" not in s]
    out = summarize(people, events, samples)
    out["journeys"] = reasons
    out["lifecycle"] = lifecycle(events, samples)
    out["wallet_checked_s"] = distribution([v["checked_s"] for v in people.values() if v])
    out["no_post"] = planned - len(posted)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("planned", type=int)
    args = parser.parse_args()
    print(json.dumps(measure(args.root, args.planned), indent=2, sort_keys=True))
