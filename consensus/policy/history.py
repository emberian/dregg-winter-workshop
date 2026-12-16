"""Cold worker retention queries over a receiver-anchored configuration log.

The issuer of the pins must authenticate the program, instance, executed
postimages, ordering, completeness and the coverage horizon. A hash of a
local capture is useful as a control. It cannot establish Solana finality.
Only a historical timing constraint is evaluated here. Unobserved policy
changes, future extensions and individual case validity are outside it.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import struct
from dataclasses import dataclass, replace
from pathlib import Path

MAX = 2**64 - 1
COURT = 39_030
SKEW = 10
DEFAULT_OPEN = 14_400
DEFAULT_RETAIN = DEFAULT_OPEN + COURT
DOMAIN = b"dww/worker-config-history/v1\x00"
CONFIG = struct.Struct("<8s32s32s32s32sHHQQQQBB")  # ProtocolConfig::pack


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _u64(n):
    _require(type(n) is int and 0 <= n <= MAX, "expected u64")
    return n


def _hex(value, size):
    _require(type(value) is str and len(value) == 2 * size, "wrong field size")
    raw = bytes.fromhex(value)
    _require(raw.hex() == value, "noncanonical hex")
    return raw


def _hash(label, *parts):
    return hashlib.sha256(DOMAIN + label + b"\0" + b"".join(parts)).digest()


def _config(raw):
    (magic, authority, mint, treasury, court, fee, slash, unbond, window,
     cap, minimum, decimals, bump) = CONFIG.unpack(raw)
    _require(magic == b"DRGCONF5" and any(authority) and any(treasury) and any(court),
             "invalid config identity")
    _require(fee <= 10_000 and 0 < slash <= 10_000 and 0 < minimum <= cap,
             "invalid config bounds")
    _require(window >= 16 and unbond >= max(window, DEFAULT_OPEN) + COURT + 6_000,
             "invalid challenge or unbond window")
    return (mint, court, decimals, bump), window


@dataclass(frozen=True)
class Point:
    slot: int
    index: int
    state: bytes
    cursor: bytes

    @property
    def window(self):
        return _config(self.state)[1]

    def pin(self, scope):
        return _hash(b"checkpoint", scope, struct.pack("<QQ", self.slot, self.index),
                     self.state, self.cursor).hex()

    def row(self):
        return dict(slot=self.slot, index=self.index, state=self.state.hex())


@dataclass(frozen=True)
class Reduction:
    """Local fold over checked segments. Do not accept a peer's scalar as evidence.

    The endpoints bind the ordered history. The minimum is computed for one
    fixed horizon, shared by all issue dates. A later horizon needs a new fold.
    """

    start_pin: str
    end_pin: str
    first: int
    through: int
    horizon: int
    minimum: int

    def join(self, right):
        _require(self.horizon == right.horizon, "different query horizons")
        _require(self.end_pin == right.start_pin and self.through == right.first,
                 "disconnected policy segments")
        return replace(self, end_pin=right.end_pin, through=right.through,
                       minimum=min(self.minimum, right.minimum))

    def cutoff(self):
        _require(self.through == self.horizon and self.first <= max(0, self.horizon - COURT),
                 "incomplete court lookback")
        return self.minimum

    def watermark(self):
        """Preserve both the historical obligation and the worker's default floor."""
        return min(self.horizon, self.cutoff() + DEFAULT_RETAIN)


@dataclass(frozen=True)
class Summary:
    """A checked segment in memory. Persist the wire and recheck both pins on reload."""

    scope: bytes
    start: Point
    updates: tuple[Point, ...]
    through: int

    @property
    def end(self):
        return replace(self.updates[-1] if self.updates else self.start, slot=self.through)

    @property
    def start_pin(self):
        return self.start.pin(self.scope)

    @property
    def end_pin(self):
        return self.end.pin(self.scope)

    def document(self):
        return dict(program=self.scope[:32].hex(), instance=self.scope[32:].hex(),
                    start=dict(self.start.row(), cursor=self.start.cursor.hex()),
                    updates=[u.row() for u in self.updates], through=self.through)

    def split(self, index):
        """Split immediately after an absolute update ordinal."""
        n = _u64(index) - self.start.index
        _require(0 <= n <= len(self.updates), "split outside segment")
        pivot = self.updates[n-1] if n else self.start
        return (Summary(self.scope, self.start, self.updates[:n], pivot.slot),
                Summary(self.scope, pivot, self.updates[n:], self.through))

    def join(self, right):
        _require(self.end_pin == right.start_pin, "disconnected policy segments")
        return Summary(self.scope, self.start, self.updates + right.updates, right.through)

    @property
    def intervals(self):
        # Both sides can occur in the transition slot, even for several writes.
        return tuple((p.slot, q.slot, p.window)
                     for p, q in zip((self.start, *self.updates), (*self.updates, self.end)))

    def latest(self, issued):
        """Latest timing-compatible opening in the supplied history, or None."""
        _u64(issued)
        for a, b, w in reversed(self.intervals):
            candidate = min(b, issued + w)
            if max(a, issued - SKEW) <= candidate:
                return candidate
        return None

    def deadline(self, issued):
        slot = self.latest(issued)
        return None if slot is None else min(MAX, slot + COURT)

    def reduce(self, horizon):
        """Compute the least possibly live issue slot in this segment at horizon.

        Every interval contributes an inclusive range of issue times. The
        ranges overlap at changes, so a single lower endpoint suffices.
        """
        _require(_u64(horizon) >= self.through, "history extends past observation")
        earliest = max(0, horizon - COURT)
        minimum = min((max(0, max(a, earliest) - w) for a, b, w in self.intervals
                       if b >= earliest), default=horizon + SKEW + 1)
        return Reduction(self.start_pin, self.end_pin, self.start.slot,
                         self.through, horizon, minimum)

    def cutoff(self):
        return self.reduce(self.through).cutoff()

    def watermark(self):
        return self.reduce(self.through).watermark()

    def live(self, issued):
        """An issue outside the represented past cannot get a disposal verdict."""
        _require(_u64(issued) <= self.through + SKEW, "future issue")
        return self.cutoff() <= issued


def _read(doc):
    _require(type(doc) is dict and doc.keys() == {"program", "instance", "start", "updates", "through"},
             "invalid policy history")
    scope = _hex(doc["program"], 32) + _hex(doc["instance"], 32)
    through = _u64(doc["through"])
    _require(type(doc["updates"]) is list, "missing ordered updates")
    points = []
    keys = {"slot", "index", "state"}
    for row in [doc["start"], *doc["updates"]]:
        _require(type(row) is dict and (row.keys() == keys or
                 (not points and row.keys() == keys | {"cursor"})), "invalid point")
        slot, index = _u64(row["slot"]), _u64(row["index"])
        state = _hex(row["state"], CONFIG.size)
        identity, _ = _config(state)
        _require(slot <= through, "update beyond coverage")
        wire = struct.pack("<QQ", slot, index) + state
        if not points:
            origin = identity
            cursor = (_hex(row["cursor"], 32) if "cursor" in row else
                      _hash(b"origin", scope, wire))
        else:
            previous = points[-1]
            _require(identity == origin, "immutable config fields changed")
            _require(previous.index + 1 == index, "missing or reordered update")
            _require(previous.slot <= slot, "slot rollback")
            cursor = _hash(b"update", scope, previous.cursor, previous.state, wire)
        points.append(Point(slot, index, state, cursor))
    return Summary(scope, points[0], tuple(points[1:]), through)


def anchor(document):
    """Trusted capture side only. Never enroll pins from the proposed proof."""
    segment = _read(document)
    return segment.start_pin, segment.end_pin


def verify(document, start_pin, end_pin):
    """Cold entry point. Both pins must be selected independently by the receiver."""
    _hex(start_pin, 32)
    _hex(end_pin, 32)
    segment = _read(document)
    _require(segment.start_pin == start_pin, "unexpected start checkpoint")
    _require(segment.end_pin == end_pin, "unexpected end checkpoint")
    return segment


def _unique(pairs):
    result = dict(pairs)
    _require(len(result) == len(pairs), "duplicate JSON field")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("start_pin")
    parser.add_argument("end_pin")
    parser.add_argument("issued", type=int)
    args = parser.parse_args()
    try:
        doc = json.loads(args.file.read_bytes(), object_pairs_hook=_unique)
        segment = verify(doc, args.start_pin, args.end_pin)
        complete = segment.start.slot <= max(0, segment.through - COURT)
        print(json.dumps(dict(through=segment.through, index=segment.end.index,
                              window=segment.end.window, latest_open=segment.latest(args.issued),
                              deadline=segment.deadline(args.issued),
                              cutoff=segment.cutoff() if complete else None,
                              watermark=segment.watermark() if complete else None,
                              live=segment.live(args.issued) if complete else None)))
    except (ValueError, OSError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
