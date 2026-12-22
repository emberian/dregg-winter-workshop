#!/usr/bin/env python3
"""Exhaustive state exploration of the release-on-consensus swap (two-party, directed).

Chain A: resolution k with status OPEN / ONE (paid by round t) / ZERO (cancelled or expired).
Chain B: escrow of b with two branches: claim -> Alice needs release of (k,1); refund -> Bob needs (k,0).
Variants:
  two_outcome : refund branch on B needs release (k,0); no timelock on B.
  htlc        : refund branch on B is a timelock T on B (sealed variant on a hashlock-only ledger).
Adversaries:
  alice_byz / bob_byz : counterparty takes any enabled action in any order (or none).
  quorum_byz          : >= t_rel validators collude: may release either outcome at any time.
Scheduling is fully adversarial: any enabled action may fire in any order, which models
asynchrony between the chains (no bound on how long a B transaction or a release takes).
"""
import itertools, sys
from collections import deque

def explore(variant, alice_byz, bob_byz, quorum_byz, sync=False):
    # state: (res, a_late, escrow, good, rel1, rel0, b_timeout, bob_paid)
    # res in {'OPEN','ONE','ZERO'}; a_late: round > t on A; escrow in {'NONE','FUNDED','ALICE','BOB'}
    # good: escrow carries the right hashes for Alice's claim branch (honest Bob always; Byzantine Bob may not)
    init = ('OPEN', False, 'NONE', True, False, False, False, False)
    seen = {init}; q = deque([init]); edges = {}
    def succ(s):
        res, late, esc, good, r1, r0, bto, paid = s
        out = []
        # --- Bob funds escrow on B (honest: correct hashes; Byzantine: may use hashes nobody can open)
        if esc == 'NONE' and res == 'OPEN':
            out.append(('bob_fund', (res, late, 'FUNDED', True, r1, r0, bto, paid)))
            if bob_byz:
                out.append(('bob_fund_bad', (res, late, 'FUNDED', False, r1, r0, bto, paid)))
        # --- Alice pays on A: valid only while OPEN and round <= t.
        can_pay = (res == 'OPEN' and not late)
        if can_pay:
            honest_ok = (esc == 'FUNDED' and good)      # honest Alice checks the finalized escrow first
            if honest_ok or alice_byz:
                out.append(('alice_pay', ('ONE', late, esc, good, r1, r0, bto, True)))
        # --- Bob cancels on A (any time while OPEN); anyone expires it after round t
        if res == 'OPEN':
            out.append(('bob_cancel', ('ZERO', late, esc, good, r1, r0, bto, paid)))
            if late:
                out.append(('expire', ('ZERO', late, esc, good, r1, r0, bto, paid)))
        # --- time passes on A and (independently) on B
        if not late:
            out.append(('tickA', (res, True, esc, good, r1, r0, bto, paid)))
        # sync=True: B's timelock cannot expire while a paid-for claim is still pending (bounded-delay assumption)
        pending = (res == 'ONE' and esc == 'FUNDED' and good) or (res == 'OPEN' and not late)
        if variant == 'htlc' and not bto and not (sync and pending):
            out.append(('tickB_timeout', (res, late, esc, good, r1, r0, True, paid)))
        # --- honest validators release exactly the finalized outcome
        if res == 'ONE' and not r1:
            out.append(('release1', (res, late, esc, good, True, r0, bto, paid)))
        if res == 'ZERO' and not r0 and variant == 'two_outcome':
            out.append(('release0', (res, late, esc, good, r1, True, bto, paid)))
        # --- colluding quorum releases anything, any time
        if quorum_byz:
            if not r1: out.append(('EARLY_release1', (res, late, esc, good, True, r0, bto, paid)))
            if not r0 and variant == 'two_outcome':
                out.append(('WRONG_release0', (res, late, esc, good, r1, True, bto, paid)))
        # --- anyone settles B
        if esc == 'FUNDED':
            if r1 and good:
                out.append(('claim_to_alice', (res, late, 'ALICE', good, r1, r0, bto, paid)))
            if variant == 'two_outcome' and r0:
                out.append(('refund_to_bob', (res, late, 'BOB', good, r1, r0, bto, paid)))
            if variant == 'htlc' and bto:
                out.append(('timeout_refund_to_bob', (res, late, 'BOB', good, r1, r0, bto, paid)))
        return out
    parent = {init: None}
    while q:
        s = q.popleft()
        nx = succ(s); edges[s] = nx
        for a, t in nx:
            if t not in seen:
                seen.add(t); parent[t] = (s, a); q.append(t)
    def trace(s):
        tr = []
        while parent[s] is not None:
            s, a = parent[s]; tr.append(a)
        return list(reversed(tr))
    viol = {}
    for s in seen:
        res, late, esc, good, r1, r0, bto, paid = s
        terminal = (len(edges[s]) == 0)
        bob_honest, alice_honest = (not bob_byz), (not alice_byz)
        # P1 Bob-safety: b goes to Alice only if Bob was paid a on A
        if bob_honest and esc == 'ALICE' and not paid: viol.setdefault('P1 Bob loses b unpaid', trace(s))
        # P2 Alice-safety: if Alice paid, Bob never gets b back; and b never gets stuck
        if alice_honest and paid and esc == 'BOB': viol.setdefault('P2 Alice paid, Bob refunded', trace(s))
        if alice_honest and paid and terminal and esc == 'FUNDED': viol.setdefault('P2b Alice paid, b stuck', trace(s))
        if alice_honest and paid and esc == 'NONE' and terminal: viol.setdefault('P2c Alice paid with no escrow', trace(s))
        # P3 no permanent lock for Bob when not paid
        if bob_honest and (not paid) and terminal and esc == 'FUNDED': viol.setdefault('P3 Bob b stuck forever', trace(s))
        # P4 release exclusivity
        if r1 and r0: viol.setdefault('P4 both outcomes released', trace(s))
    return len(seen), viol

if __name__ == '__main__':
    for variant, sync in (('two_outcome', False), ('htlc', False), ('htlc', True)):
        for ab, bb, qb in [(False, False, False), (True, False, False), (False, True, False), (True, False, True), (False, True, True)]:
            n, viol = explore(variant, ab, bb, qb, sync)
            tag = f"{variant:11s} sync={sync!s:5} alice_byz={ab!s:5} bob_byz={bb!s:5} quorum_byz={qb!s:5} states={n:4d}"
            if not viol: print(tag, ' OK: P1 P2 P3 P4 hold')
            else:
                print(tag)
                for k, tr in sorted(viol.items()): print('     VIOLATION', k, '<-', ' > '.join(tr))
