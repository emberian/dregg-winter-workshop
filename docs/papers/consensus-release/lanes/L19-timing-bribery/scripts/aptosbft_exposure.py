#!/usr/bin/env python3
"""AptosBFT (Jolteon 2-chain + order votes): release share in the ORDER VOTE.  What does the binding change?

Safety rules replayed from aptos-core consensus/safety-rules/src/safety_rules_2chain.rs and safety_rules.rs (main,
fetched 2026-12-21; copies in ../web/):
  vote(B)        : B.round > last_voted_round, and B.round == B.qc.round + 1, or (B.round == tc.round + 1 and
                   B.qc.round >= tc.highest_hqc_round)            [safe_to_vote, verify_and_update_last_vote_round]
  order_vote(QC) : observe_qc (one_chain_round := max(., qc.round)); QC.round > highest_timeout_round  [safe_for_order_vote]
  timeout(r, hqc): (r == hqc.round + 1 or r == tc.round + 1) and hqc.round >= one_chain_round; r >= last_voted_round
                   ; updates last_voted_round and highest_timeout_round                    [safe_to_timeout, guarded_sign_timeout_with_qc]
  TC             : 2f+1 timeouts for round r; highest_hqc_round = max over the included timeouts.
Byzantine Z (f) lead every round used here (pre-GST the adversary lets other leaders' rounds time out), may report a
lower hqc than they hold (undetectable), and never sign two blocks in one round.

Execution (n = 3f+1; honest A (f), A2 (f), c (1)):
  r1  P (height h-1) certified, QC_1 known to all.
  r2  Z propose B  (height h, outcome X, qc=QC_1). All vote. QC_2 delivered to A only; A ORDER-VOTE B.  TC_2 = A2+c+Z (hqc 1).
  r3  Z propose F  (height h, outcome Y, qc=QC_1, tc=TC_2). All vote; QC_3 kept by Z.             TC_3 = A2+c+Z (hqc 1).
  r4  Z propose B' (height h, outcome X, qc=QC_1, tc=TC_3). All vote. QC_4 to A2 only; A2 ORDER-VOTE B'.
                                                                       TC_4 = A+c+Z (Z report QC_3) hqc 3.
  r5  Z propose C (height h+1, parent F, qc=QC_3, tc=TC_4). All vote; all order-vote QC_5: C ordered, so F is ordered.
Result: F (outcome Y) is the height-h block.  2f honest order votes (A on B, A2 on B') carry shares for slot (h, X).
  key per (h, X)                      : adversary holds 2f honest + f own = 3f shares -> unsafe at every threshold <= 3f
  key per (epoch, round, block digest): B and B' each get f honest + f own = 2f       -> safe iff threshold >= 2f+1
"""


class Node:
    def __init__(self, name):
        self.name = name
        self.last_voted_round = 0
        self.one_chain_round = 1          # everyone has observed QC_1 (P)
        self.highest_timeout_round = 0
        self.order_votes = []             # (round, block)
        self.votes = []

    def vote(self, blk, tc=None):
        assert blk['round'] > self.last_voted_round, (self.name, 'last_voted_round')
        direct = blk['round'] == blk['qc_round'] + 1
        via_tc = tc is not None and blk['round'] == tc['round'] + 1 and blk['qc_round'] >= tc['hqc']
        assert direct or via_tc, (self.name, 'safe_to_vote', blk)
        self.last_voted_round = blk['round']
        self.one_chain_round = max(self.one_chain_round, blk['qc_round'])   # observe_qc on the proposal's QC
        self.votes.append(blk['name'])

    def order_vote(self, blk):
        self.one_chain_round = max(self.one_chain_round, blk['round'])      # observe_qc(QC(blk))
        assert blk['round'] > self.highest_timeout_round, (self.name, 'safe_for_order_vote')
        self.order_votes.append((blk['round'], blk['name']))

    def timeout(self, r, hqc_round, tc_round):
        assert r == hqc_round + 1 or r == tc_round + 1, (self.name, 'safe_to_timeout round')
        assert hqc_round >= self.one_chain_round, (self.name, 'safe_to_timeout one_chain', hqc_round, self.one_chain_round)
        assert r >= self.last_voted_round
        self.last_voted_round = max(self.last_voted_round, r)
        self.highest_timeout_round = max(self.highest_timeout_round, r)
        return hqc_round


def run(f):
    n, Q = 3 * f + 1, 2 * f + 1
    A = [Node(f"A{i}") for i in range(f)]
    A2 = [Node(f"B{i}") for i in range(f)]
    c = [Node("c")]
    honest = A + A2 + c
    nz = f

    def tc(r, members, z_hqc, prev_tc_round):
        hqcs = [m.timeout(r, m.one_chain_round, prev_tc_round) for m in members]
        assert len(members) + nz >= Q
        return {'round': r, 'hqc': max(hqcs + [z_hqc])}

    def certify(blk, voters, tcert=None):
        for m in voters:
            m.vote(blk, tcert)
        assert len(voters) + nz >= Q

    B = {'name': 'B', 'round': 2, 'qc_round': 1, 'height': 'h', 'outcome': 'X'}
    certify(B, honest)
    for m in A:
        m.order_vote(B)
    TC2 = tc(2, A2 + c, 1, 0)
    # A hold QC_2, so they enter round 3 by QC (no round-2 timeout from them; safe_to_timeout would refuse r=2, hqc=2)

    F = {'name': 'F', 'round': 3, 'qc_round': 1, 'height': 'h', 'outcome': 'Y'}
    certify(F, honest, TC2)            # QC_3 withheld from honest
    TC3 = tc(3, A2 + c, 1, 2)
    for m in A:                        # A time out round 3 carrying hqc = 2 (3 == 2 + 1); excluded from TC_3
        m.timeout(3, m.one_chain_round, 2)

    B2 = {'name': "B'", 'round': 4, 'qc_round': 1, 'height': 'h', 'outcome': 'X'}
    certify(B2, honest, TC3)
    for m in A2:
        m.order_vote(B2)
    TC4 = tc(4, A + c, 3, 3)           # Z report QC_3 (they hold it)
    # A2 hold QC_4 and enter round 5 by QC

    C = {'name': 'C', 'round': 5, 'qc_round': 3, 'height': 'h+1', 'outcome': '-'}
    certify(C, honest, TC4)
    for m in honest:
        m.order_vote(C)
    ordered = 'F (via C)' if len(honest) + nz >= Q else None

    exposed_hX = [m.name for m in honest if any(b in ('B', "B'") for (_, b) in m.order_votes)]
    per_block = {b: sum(1 for m in honest if any(bb == b for (_, bb) in m.order_votes)) for b in ('B', "B'")}
    print(f"n={n} f={f}: ordered {ordered}; height-h outcome Y.  Honest order votes on abandoned X-blocks: "
          f"{len(exposed_hX)} (= 2f); key(h,X) shares held by adversary: {len(exposed_hX) + f} of {n}; "
          f"per-block honest order votes {per_block} (each <= f)")
    assert len(exposed_hX) == 2 * f and all(v <= f for v in per_block.values())


if __name__ == '__main__':
    for f in (1, 2, 5, 33, 666):
        run(f)
