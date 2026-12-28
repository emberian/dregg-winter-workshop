# SPDX-License-Identifier: AGPL-3.0-or-later
"""Passive measurements for local proof-network journeys.

Use a new Traffic per participant. Call begin/finish under the recorder's
lock, using monotonic seconds relative to the same start. Save the returned
events only. The observer neither polls nor resends an order. Feed wallet()
the pinned local journey's own output, never HTTP output. It reads the result
of the client's two wallet openings and checked L1 snapshot. It does not
itself verify proofs. A missing report leaves BOTH sides unconfirmed.
"""
import hashlib
import json
import math
import re
import statistics
from collections import Counter, defaultdict

HEX = re.compile("[0-9a-f]{64}")
SIDES = ("buy", "sell")


def receipt(vault, body):
    if len(vault) != 32:
        raise ValueError("expected a 32-byte vault")
    return hashlib.sha256(b"SSQSWAP1" + vault + b"/swap\0" + body).hexdigest()


def _object(raw):
    if len(raw) > 4096:
        return {}
    try:
        value = json.loads(raw)
    except (ValueError, RecursionError):
        return {}
    return value if isinstance(value, dict) else {}


def _number(n):
    return type(n) is int and 0 <= n < 2**64


def _result(v):
    # Keep in step with net/swap.rs order_result. A resting order and
    # an unmatched order can both have a real inclusion receipt.
    if not isinstance(v, dict) or v.keys() & {"pending", "error", "taken", "receipt"}:
        return None
    fields = v.keys() & {"waits", "pendingSelfSettle", "money", "goods"}
    if fields == {"waits"}:
        if v["waits"] is True and v.get("met", False) is False:
            return "resting"
        if v["waits"] is False and v.get("met") is False:
            return "unmatched"
    if fields == {"pendingSelfSettle"} and v["pendingSelfSettle"] is True:
        if "escrowCm" not in v or HEX.fullmatch(str(v["escrowCm"])):
            return "collect"
    if fields == {"money", "goods"} and v["money"] != v["goods"]:
        if all(isinstance(v[k], str) and HEX.fullmatch(v[k]) for k in fields):
            return "outputs"
    return None


def _classify(status, raw, expected):
    v = _object(raw)
    if status == 429:
        return {"kind": "busy"}
    if status in (502, 504):
        return {"kind": "timeout" if "time" in str(v.get("error")) else "gateway"}
    if expected is None:
        return {"kind": "unbound"}
    if status == 202 and not v.keys() & {"ok", "error"}:
        p = v.get("pending")
        if isinstance(p, dict) and p.get("receipt") == expected and p.get("state") in ("received", "unknown"):
            return {"kind": p["state"]}
    if v.get("receipt") == expected and "pending" not in v:
        if status == 400 and v.get("state") == "rejected" and "ok" not in v:
            if isinstance(v.get("error"), str) and not v["error"].startswith("it may have run"):
                return {"kind": "rejected"}
        if status == 200 and v.get("state") == "included" and "error" not in v:
            seq = v.get("seq")
            result = _result(v.get("ok"))
            if result and isinstance(seq, str) and re.fullmatch("0|[1-9][0-9]{0,19}", seq) and _number(int(seq)):
                return {"kind": "included", "seq": int(seq), "result": result}
    return {"kind": "unbound"}


class Traffic:
    """Record even requests still in flight when the local run stops."""

    def __init__(self, vault):
        self.vault = vault
        self.orders = {}
        self.pending = {}
        self.serial = 0

    def begin(self, path, body, now):
        if path == "/swap":
            key = receipt(self.vault, body)
            self.orders.setdefault(key, len(self.orders))
        elif path == "/swap/status":
            key = _object(body).get("receipt")
            if not isinstance(key, str) or key not in self.orders:
                key = None
        else:
            raise ValueError("unexpected order route")
        self.serial += 1
        self.pending[self.serial] = key
        return dict(start=now, request=self.serial, order=self.orders.get(key), poll=path != "/swap")

    def finish(self, request, status, body, now):
        key = self.pending.pop(request)
        return dict(end=now, request=request, status=status, **_classify(status, body, key))


def wallet(lines):
    """Require the checks printed by journey/flow_outcome.rs and journey.rs.

    through is inclusive. A reply sequence can be missing even for a paid
    leg and never supplies the outcome. No receipts or wallet data escape.
    """
    if not lines:
        return None
    report = _object(lines[-1])
    flow = report.get("flow_orders")
    if not isinstance(flow, dict) or report.get("left_out") != []:
        return None
    through, cursor = flow.get("settled_through"), report.get("batches_settled")
    if not (_number(through) and _number(cursor) and cursor > through):
        return None
    result = {"through": through}
    for side in SIDES:
        leg = flow.get(side)
        if not isinstance(leg, dict) or leg.get("outcome") not in ("paid", "refunded", "renewed"):
            return None
        result[side] = leg["outcome"]
    buy, sell = result["buy"], result["sell"]
    expected = {(True, True): "both_paid", (True, False): "buyer_paid",
                (False, True): "seller_paid", (False, False): "neither_paid"}[buy == "paid", sell == "paid"]
    if report.get("flow_outcome") != expected or buy == sell == "renewed":
        return None
    marker = f"private orders {expected}: buy {buy}, sell {sell}. L1 checked through batch {through}"
    checks = [m for line in lines[:-1] if (m := re.fullmatch(r"\s*([0-9]+)s " + re.escape(marker), line))]
    if len(checks) != 1:
        return None
    return dict(result, checked_s=int(checks[0][1]))


def distribution(xs):
    """Median and nearest-rank p90 of observations only."""
    a = sorted(xs)
    if not a:
        return {"n": 0}
    return dict(n=len(a), median=statistics.median(a), p90=a[math.ceil(.9 * len(a)) - 1], maximum=a[-1])


def summarize(people, events, polls):
    """people maps every planned index to wallet(lines) or None, even on timeout.
    events are begin/finish dictionaries tagged with person. polls are local
    sequencer observations {t, l1_seq}. Cursor passage is sampled separately
    from the client's verified outcomes and can precede the HTTP reply.
    """
    starts, ends = {}, {}
    for e in events:
        k = e["person"], e["request"]
        rows = starts if "start" in e else ends
        if k[0] not in people or k in rows:
            raise ValueError("unknown participant or duplicate event")
        rows[k] = e
    if ends.keys() - starts.keys():
        raise ValueError("reply without request")
    codes = {"submit": Counter(), "poll": Counter()}
    kinds = {"submit": Counter(), "poll": Counter()}
    timing = defaultdict(list)
    sent, heard, orders, included = {}, {}, {}, {}
    for k, e in sorted(starts.items(), key=lambda kv: kv[1]["start"]):
        i, order, start = e["person"], e["order"], e["start"]
        where = "poll" if e["poll"] else "submit"
        key = (i, order)
        if not e["poll"]:
            sent.setdefault(i, start)
            orders.setdefault(key, start)
        if k not in ends:
            kinds[where]["in_flight"] += 1
            continue
        r = ends[k]
        end, status = r["end"], r["status"]
        if end < start:
            raise ValueError("negative interval")
        codes[where][status] += 1
        kinds[where][r["kind"]] += 1
        if status and not e["poll"]:
            heard[i] = min(heard.get(i, end), end)
            if status == 202:
                timing["submit_202"].append(end - start)
        if r["kind"] == "included":
            if key not in orders:
                raise ValueError("unmatched inclusion")
            if key not in included or end < included[key]["end"]:
                included[key] = r
    for i, end in heard.items():
        timing["first_answer"].append(end - sent[i])
    for key, r in included.items():
        timing["first_inclusion"].append(r["end"] - orders[key])
        passed = [s["t"] for s in polls if _number(s.get("l1_seq")) and s["l1_seq"] > r["seq"]]
        if passed and min(passed) >= orders[key]:
            timing["first_cursor_passage"].append(min(passed) - orders[key])
    pairs = Counter()
    legs = {side: Counter() for side in SIDES}
    for i, evidence in people.items():
        outcome = tuple(evidence[side] if evidence else "unconfirmed" for side in SIDES)
        pairs["/".join(outcome)] += 1
        for side, value in zip(SIDES, outcome):
            legs[side][value] += 1
    return dict(planned=len(people), submitted=len(sent), no_answer=len(sent.keys() - heard.keys()),
                distinct_orders=len(orders), observed_inclusions=len(included),
                inclusion_results=Counter(r["result"] for r in included.values()),
                codes=codes, replies=kinds, pairs=pairs, legs=legs,
                seconds={k: distribution(timing[k]) for k in
                         ("first_answer", "submit_202", "first_inclusion", "first_cursor_passage")})
