#!/usr/bin/env python3
"""If a release share for slot (height h, outcome X) rides on the PRECOMMIT for a block realising X,
how many honest shares of a NON-decided outcome can the adversary collect?

Replays one execution of Tendermint (Buchman-Kwon-Milosevic, arXiv:1807.04938, Algorithm 1) at a single
height with n = 3f+1, f Byzantine validators Z, honest groups A (f), A2 (f), c (1).  Every honest action
is checked against the guard of the pseudocode line that licenses it.  The adversary only (i) delays
messages (pre-GST asynchrony), (ii) proposes in rounds it leads, (iii) withholds its precommits.
It never signs two different values in one round, so it leaves no equivocation evidence.

Outcome: v2 is decided; 2f honest validators have sent a PRECOMMIT for v != v2 at this height.
"""
import sys

NIL = None


class Honest:
    def __init__(self, name):
        self.name = name
        self.lockedValue, self.lockedRound = NIL, -1
        self.validValue, self.validRound = NIL, -1
        self.step = {}                       # round -> 'propose' | 'prevote' | 'precommit'
        self.seen_prevotes = set()           # (round, value, sender) delivered to this process
        self.sent = []                       # (kind, round, value)

    def count_prevotes(self, rnd, val):
        return len({s for (r, v, s) in self.seen_prevotes if r == rnd and v == val})

    def on_proposal(self, rnd, v, vr, quorum):
        """Lines 22-27 (vr = -1) and 28-33 (vr >= 0)."""
        assert self.step.get(rnd, 'propose') == 'propose'
        if vr == -1:
            ok = self.lockedRound == -1 or self.lockedValue == v                       # line 23
        else:
            assert 0 <= vr < rnd and self.count_prevotes(vr, v) >= quorum, "line 28 guard: need 2f+1 PREVOTE(vr, v)"
            ok = self.lockedRound <= vr or self.lockedValue == v                       # line 29
        vote = v if ok else NIL
        self.sent.append(('PREVOTE', rnd, vote))
        self.step[rnd] = 'prevote'
        return vote

    def on_polka(self, rnd, v, quorum):
        """Lines 36-43: proposal for v and 2f+1 PREVOTE(rnd, v) seen while step >= prevote."""
        assert self.step.get(rnd) in ('prevote', 'precommit')
        assert self.count_prevotes(rnd, v) >= quorum, "line 36 guard: need 2f+1 PREVOTE(round, v)"
        if self.step[rnd] == 'prevote':
            self.lockedValue, self.lockedRound = v, rnd                                # lines 38-39
            self.sent.append(('PRECOMMIT', rnd, v))                                    # line 40
            self.step[rnd] = 'precommit'
        self.validValue, self.validRound = v, rnd                                      # lines 42-43

    def timeout_prevote(self, rnd):
        """Lines 61-64: OnTimeoutPrevote -> PRECOMMIT nil."""
        if self.step.get(rnd) == 'prevote':
            self.sent.append(('PRECOMMIT', rnd, NIL))
            self.step[rnd] = 'precommit'


def run(f):
    n = 3 * f + 1
    quorum = 2 * f + 1
    A = [Honest(f"A{i}") for i in range(f)]
    A2 = [Honest(f"B{i}") for i in range(f)]
    c = Honest("c")
    Z = [f"Z{i}" for i in range(f)]
    honest = A + A2 + [c]
    v, v2 = "v", "v2"

    def deliver_prevotes(to, rnd, val, senders):
        for p in to:
            for s in senders:
                p.seen_prevotes.add((rnd, val, s))

    def round_(rnd, value, vr, proposal_to, polka_to):
        voters = [p for p in proposal_to if p.on_proposal(rnd, value, vr, quorum) == value]
        for p in honest:                                    # everyone else times out in propose: PREVOTE nil (lines 57-60)
            if p.step.get(rnd, 'propose') == 'propose':
                p.sent.append(('PREVOTE', rnd, NIL)); p.step[rnd] = 'prevote'
        senders = [p.name for p in voters] + Z              # Byzantine validators prevote `value` once in this round
        assert len(senders) >= quorum, f"round {rnd}: only {len(senders)} prevotes for {value}"
        deliver_prevotes(polka_to, rnd, value, senders)
        for p in polka_to:
            p.on_polka(rnd, value, quorum)
        for p in honest:
            p.timeout_prevote(rnd)
        return senders

    # round 0: honest proposer proposes v; A and c prevote v; only A sees the polka in time.
    s0 = round_(0, v, -1, A + [c], A)
    # round 1: Byzantine proposer proposes v2 (vr = -1); unlocked A2 and c prevote v2; A (locked on v) prevotes nil,
    #          then sees the polka for v2 while in step prevote and re-locks on v2 (line 36).
    s1 = round_(1, v2, -1, A + A2 + [c], A)
    # round 2: Byzantine proposer re-proposes v with vr = 0; the round-0 prevotes are now delivered to A2 and c.
    deliver_prevotes(A2 + [c], 0, v, s0)
    s2 = round_(2, v, 0, A + A2 + [c], A2)
    # round 3: Byzantine proposer re-proposes v2 with vr = 1; round-1 prevotes delivered to everyone.
    deliver_prevotes(honest, 1, v2, s1)
    s3 = round_(3, v2, 1, A + A2 + [c], A + [c])
    pre_v2_r3 = [p.name for p in honest if ('PRECOMMIT', 3, v2) in p.sent] + Z      # Byzantine now precommit v2
    decided = v2 if len(pre_v2_r3) >= quorum else None                               # line 49

    exposed = {p.name for p in honest if any(k == 'PRECOMMIT' and val == v for (k, r, val) in p.sent)}
    for p in honest:                                        # no honest process sent two different non-nil votes in one round
        for kind in ('PREVOTE', 'PRECOMMIT'):
            for rnd in range(4):
                vals = {val for (k, r, val) in p.sent if k == kind and r == rnd}
                assert len(vals) <= 1
    print(f"n={n} f={f}: decided value = {decided}; honest validators that sent PRECOMMIT for the other value v: {len(exposed)} (= 2f = {2*f}); "
          f"with the adversary's own f shares it holds {len(exposed) + f} of {n} shares of the key for outcome X(v); "
          f"largest threshold this breaks: {len(exposed) + f}")
    assert decided == v2 and len(exposed) == 2 * f


if __name__ == "__main__":
    for f in (1, 5, 33, 666):
        run(f)
