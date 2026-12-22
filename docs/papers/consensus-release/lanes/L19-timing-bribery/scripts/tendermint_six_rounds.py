#!/usr/bin/env python3
"""Strengthens L12's 4-round execution: with 6 rounds, EVERY honest validator sends a PRECOMMIT for the losing value.

Tendermint (arXiv:1807.04938, Algorithm 1), one height, n = 3f+1.  Honest groups G0 (f), G1 (f), G2 (1); Byzantine Z (f).
Found by tendermint_search.py for f = 1 and lifted to groups by hand; this script replays it for any f and asserts
every honest step against the guard of the line that licenses it (lines 22-33 prevote, 36-41 lock+precommit,
59/63 timeouts).  Byzantine validators only propose (in rounds they lead; pre-GST the adversary lets the other
rounds time out empty) and prevote the proposed value once per round.  They never precommit except to complete the
final decision, and never sign two values in one round.

If the release share for slot (h, X) rides on the precommit, the adversary ends with all 2f+1 honest shares for the
losing outcome plus its own f: all n shares.  No threshold survives, not even n.
"""
NIL = None


class Honest:
    def __init__(self, name):
        self.name = name
        self.lockedValue, self.lockedRound = NIL, -1
        self.step = {}
        self.sent = []

    def on_proposal(self, rnd, v, vr, polkas, quorum):
        assert self.step.get(rnd, 'propose') == 'propose'
        if vr == -1:
            ok = self.lockedRound == -1 or self.lockedValue == v                     # line 23
        else:
            assert 0 <= vr < rnd and polkas.get(vr) == v, "line 28: needs 2f+1 PREVOTE(vr, v)"
            ok = self.lockedRound <= vr or self.lockedValue == v                     # line 29
        vote = v if ok else NIL
        self.sent.append(('PREVOTE', rnd, vote))
        self.step[rnd] = 'prevote'
        return vote

    def timeout_propose(self, rnd):                                                 # lines 57-60
        if self.step.get(rnd, 'propose') == 'propose':
            self.sent.append(('PREVOTE', rnd, NIL)); self.step[rnd] = 'prevote'

    def on_polka(self, rnd, v):                                                     # lines 36-41
        assert self.step.get(rnd) == 'prevote'
        self.lockedValue, self.lockedRound = v, rnd
        self.sent.append(('PRECOMMIT', rnd, v)); self.step[rnd] = 'precommit'

    def timeout_prevote(self, rnd):                                                 # lines 61-64
        if self.step.get(rnd) == 'prevote':
            self.sent.append(('PRECOMMIT', rnd, NIL)); self.step[rnd] = 'precommit'


def run(f):
    n, Q = 3 * f + 1, 2 * f + 1
    G0 = [Honest(f"a{i}") for i in range(f)]
    G1 = [Honest(f"b{i}") for i in range(f)]
    G2 = [Honest("c")]
    honest = G0 + G1 + G2
    polkas = {}
    u, w = 'u', 'w'
    decided = None

    def rnd(r, val, vr, gets_proposal, sees_polka):
        nonlocal decided
        voters = [p.name for p in gets_proposal if p.on_proposal(r, val, vr, polkas, Q) == val]
        for p in honest:
            p.timeout_propose(r)
        prevotes = len(voters) + f                                                  # Byzantine prevote val
        assert prevotes >= Q, f"round {r}: {prevotes} prevotes"
        polkas[r] = val
        for p in sees_polka:
            p.on_polka(r, val)
        for p in honest:
            p.timeout_prevote(r)
        pre = [p for p in honest if ('PRECOMMIT', r, val) in p.sent]
        if val == w and len(pre) + f >= Q:
            decided = w                                                             # Byzantine complete it (line 49)
        assert not (val == u and len(pre) >= Q), "u would be decided by honest precommits alone"

    rnd(0, u, -1, G0 + G1, G0)          # G0 locks u@0
    rnd(1, w, -1, G1 + G2, [])          # polka w@1 (G1, G2 unlocked), nobody sees it in time
    rnd(2, u, 0, G0 + G1, G1)           # G0 locked on u, G1 unlocked (lr -1 <= 0): polka u@2; G1 locks u@2
    rnd(3, w, 1, G0 + G2, [])           # G0: lr 0 <= 1; G2 unlocked: polka w@3, unseen
    rnd(4, u, 2, G0 + G1, G2)           # G0, G1 locked on u: polka u@4; G2 (prevoted nil) sees it, locks u@4
    rnd(5, w, 3, G0 + G1, G0 + G1)      # G0: lr 0 <= 3, G1: lr 2 <= 3: polka w@5; G0, G1 precommit w; Z completes

    for p in honest:
        for kind in ('PREVOTE', 'PRECOMMIT'):
            for r in range(6):
                assert len({v for (k, rr, v) in p.sent if k == kind and rr == r}) <= 1
    exposed = [p.name for p in honest if any(k == 'PRECOMMIT' and v == u for (k, r, v) in p.sent)]
    per_round = max(sum(1 for p in honest if ('PRECOMMIT', r, u) in p.sent) for r in range(6))
    print(f"n={n} f={f}: decided={decided}; honest that precommitted u: {len(exposed)} of {len(honest)}; "
          f"adversary holds {len(exposed) + f} of {n} shares of key(h, X(u)); "
          f"max honest u-precommits in one round: {per_round} (<= f = {f})")
    assert decided == w and len(exposed) == 2 * f + 1 and per_round <= f


if __name__ == '__main__':
    for f in (1, 2, 5, 33, 666):
        run(f)
