#!/usr/bin/env python3
"""Oblivious min-plus elimination with one global resource and private dispatch.

Owner i offers a dense menu C_i[s,t,r]. Select one transition per owner,
matching the outgoing state to the next incoming state, starting and ending
at state 0. Minimize total cost subject to sum(r) <= budget. All dimensions,
the chain, the budget and the cost bound are public. Every menu entry is
feasible. Nonnegative costs <= bound are assumed at admission. The bound
keeps every difference in signed 32 bits, including partial solutions.
The order() adapter encodes privately unavailable actions by charging more
than the cost of everyone staying idle, which is always feasible.

For S states and K = budget + 1, each merge compares
S² * (S*K*(K+1)/2 - K) pairs. Each comparison costs one sign, one mixed
selector and one backward AND. A tree level takes ceil(log2(S*K)) such
layers, independent of the number of segments at that level. The final
budget choice needs ceil(log2 K) layers. Each layer uses seven forward
rounds and one backward round. Masked reporting adds one round overall.

The three-party simulator and independent dealer have cross.py's passive
trust assumptions. Only one freshly padded transition ID per owner leaves
the circuit. Each owner knows its own pad and learns its incident states
and consumption. These outputs can imply neighbors' choices. The test
harness knows all pads and inputs. No funding, authentication, robustness,
price rule, payment or settlement is modeled.

Run python3 -B docs/notes/epoch-mpc/hidden_elimination.py for checks and
payload measurements. All protocol loops and array indices are public.
"""
import json
from itertools import product
from time import perf_counter

import numpy as np

from cross import B, MPC, U, bits, share_bit, share_word, unpack


def order(n, states, budget, limit, bids):
    """One owner's local menu. Each optional (s,t,r) has signed surplus.

    A unit received from the previous owner is s=1 and a unit delivered
    to the next is t=1. The action uses r of the jointly scarce permits.
    Bids are positive and asks negative. The idle action is mandatory.
    The public limit bounds the magnitude of any value. Offsetting each
    surplus by the same limit makes minimizing cost maximize total surplus.
    """
    if any(type(x) is not int for x in (n, states, budget, limit)):
        raise ValueError("expected integer order dimensions")
    if n < 1 or states < 1 or budget < 0 or limit < 0:
        raise ValueError("invalid order dimensions")
    blocked = n * limit + 1
    bound = max(2 * limit, blocked)
    if n * bound >= 1 << 31:
        raise ValueError("unsafe order bound")
    menu = np.full((states, states, budget + 1), blocked, dtype=U)
    menu[0, 0, 0] = limit
    for (s, t, r), value in bids.items():
        if any(type(x) is not int for x in (s, t, r)):
            raise ValueError("expected integer transition")
        if not (0 <= s < states and 0 <= t < states and 0 <= r <= budget):
            raise ValueError("transition out of bounds")
        if (s, t, r) == (0, 0, 0) or type(value) is not int or abs(value) > limit:
            raise ValueError("invalid bid")
        menu[s, t, r] = limit - value
    return menu, bound


def tournament(mpc, values, sizes):
    """Reduce contiguous groups together. Odd final entrants get a bye."""
    history = []
    while max(sizes) > 1:
        first, paired, second = [], [], []
        start = 0
        for size in sizes:
            for i in range(start, start + size, 2):
                if i + 1 < start + size:
                    paired.append(len(first))
                    second.append(i + 1)
                first.append(i)
            start += size
        # first holds both left contestants and byes. Strict improvement
        # makes each tournament return the first minimizer in menu order.
        winners = values[..., first]
        delta = values[..., second] - winners[..., paired]
        right = mpc.negative(delta)
        winners[..., paired] += mpc.mul_bit(right, delta)
        history.append((first, paired, second, right))
        values = winners
        sizes = [(k + 1) // 2 for k in sizes]
    return values, history


def descend(mpc, active, history):
    """Secret one-hot parent chooses a child with one AND per comparison."""
    for first, paired, second, right in reversed(history):
        child = np.empty((*active.shape[:-1], len(first) + len(second)), dtype=B)
        child[..., first] = active
        chosen = mpc.band(active[..., paired], right)
        child[..., second] = chosen
        child[..., [first[j] for j in paired]] ^= chosen
        active = child
    return active


def wiring(states, credits):
    """Public join addresses grouped by (start, end, exact consumption)."""
    def slot(s, t, r):
        return (s * states + t) * credits + r

    left, right, sizes = [], [], []
    for s, t, r in product(range(states), range(states), range(credits)):
        sizes.append(states * (r + 1))
        for mid in range(states):
            for a in range(r + 1):
                left.append(slot(s, mid, a))
                right.append(slot(mid, t, r - a))
    return left, right, sizes


def dispatch(mpc, costs, bound, pads):
    """Input [party, owner, from, to, usage] ring shares and XOR pad shares.

    Return additive shares of minimum total and publicly masked binary IDs.
    The ID of (s,t,r) is (s * states + t) * credits + r, low bit first.
    Pads must be independent, uniform, owner-private and single-use.
    """
    if costs.ndim != 5 or costs.shape[0] != 3 or costs.dtype != U:
        raise ValueError("expected three u32 menu shares")
    _, n, states, targets, credits = costs.shape
    if min(n, states, credits) < 1 or states != targets:
        raise ValueError("invalid public shape")
    if type(bound) is not int or bound < 0 or n * bound >= 1 << 31:
        raise ValueError("unsafe public cost bound")
    slots = states * states * credits
    width = max(1, (slots - 1).bit_length())
    if width > 32 or pads.shape != (3, n, width) or pads.dtype != B:
        raise ValueError("invalid owner pad shape")

    left, right, sizes = wiring(states, credits)
    level = costs.reshape(3, n, slots)
    tree = []
    while level.shape[1] > 1:
        pairs = level.shape[1] // 2
        # Every pair on this level participates in the same gate batches.
        candidates = level[:, :2*pairs:2, left] + level[:, 1:2*pairs:2, right]
        joined, history = tournament(mpc, candidates, sizes)
        tree.append((pairs, history))
        level = np.concatenate([joined, level[:, 2*pairs:]], axis=1)

    # Slots 0..credits-1 have both endpoints zero. Prefer lower resource
    # use on ties, then recursively lower midpoint and left consumption.
    total, final = tournament(mpc, level[..., :credits], [credits])
    seed = np.zeros((3, 1, 1), dtype=B)
    seed[0] = 1
    active = np.zeros((3, 1, slots), dtype=B)
    active[..., :credits] = descend(mpc, seed, final)
    for pairs, history in reversed(tree):
        path = descend(mpc, active[:, :pairs], history)
        children = np.zeros((3, 2*pairs, slots), dtype=B)
        # Several candidate parents use the same child slot. At most one
        # parent is selected per segment, so XOR folds these contributions.
        np.bitwise_xor.at(children[:, ::2], (..., left), path)
        np.bitwise_xor.at(children[:, 1::2], (..., right), path)
        active = np.concatenate([children, active[:, pairs:]], axis=1)

    addresses = unpack(np.arange(slots, dtype=U))[:, :width]
    ids = (active @ addresses) & 1
    masked, _ = mpc.open(binary=ids ^ pads)
    return total[:, 0, 0], masked


def exhaustive(costs):
    """Enumerate complete trajectories, independent of the elimination order."""
    n, states, _, credits = costs.shape
    best = None
    for mids in product(range(states), repeat=n-1):
        path = (0, *mids, 0)
        for uses in product(range(credits), repeat=n):
            if sum(uses) >= credits:
                continue
            total = sum(int(costs[i, path[i], path[i+1], uses[i]]) for i in range(n))
            key = total, sum(uses)
            if best is None or key < best:
                best = key
    return best


def sequential(costs):
    """Clear left-to-right DP for sizes beyond exhaustive enumeration."""
    _, states, _, credits = costs.shape
    table = costs[0, 0].astype(np.int64)
    for menu in costs[1:]:
        nxt = np.full((states, credits), 1 << 60, dtype=np.int64)
        for r in range(credits):
            scores = table[:, None, :credits-r] + menu[:, :, r, None]
            np.minimum(nxt[:, r:], scores.min(axis=0), out=nxt[:, r:])
        table = nxt
    return int(table[0].min()), int(table[0].argmin())


def check(costs, bound, small=False, expected=None, audit_orders=False):
    """Fixtures only. Verify the entire decoded dispatch outside the circuit."""
    n, states, _, credits = costs.shape
    width = max(1, (states * states * credits - 1).bit_length())
    secrets = bits((n, width))
    rows, pads = share_word(costs), share_bit(secrets)
    mpc = MPC()
    start = perf_counter()
    total, masked = dispatch(mpc, rows, bound, pads)
    elapsed = perf_counter() - start
    ids = ((secrets ^ masked).astype(U) << np.arange(width, dtype=U)).sum(axis=1)
    s, t, r = ids // (states * credits), ids // credits % states, ids % credits
    assert s[0] == t[-1] == 0 and np.array_equal(t[:-1], s[1:])
    assert r.sum() < credits
    result = int(costs[np.arange(n), s, t, r].sum()), int(r.sum())
    assert result[0] == int(total.sum(dtype=U))  # harness-only reconstruction
    assert result == sequential(costs)
    if small:
        assert result == exhaustive(costs)
    if expected is not None:
        assert list(zip(s, t, r)) == expected
    if not costs.any():
        assert not ids.any()

    dealer = mpc.dealer
    comparisons = (n-1)*states**2*(states*credits*(credits+1)//2-credits) + credits-1
    layers = (n-1).bit_length() * (states*credits-1).bit_length() + (credits-1).bit_length()
    assert comparisons == dealer.masks == dealer.selectors
    assert dealer.gates == 61 * comparisons
    assert len(mpc.round_bytes) == 8 * layers + 1
    stats = dict(owners=n, states=states, budget=credits-1,
                 comparisons=comparisons, ands=dealer.gates,
                 rounds=len(mpc.round_bytes), offline_B=dealer.bytes,
                 online_B=sum(mpc.round_bytes), cost_shares_B=rows.nbytes,
                 pad_shares_B=3*((n*width+7)//8),
                 dealer_ms=round(dealer.seconds*1000, 2),
                 kernel_ms=round((elapsed-dealer.seconds)*1000, 2))
    if audit_orders:
        # Synthetic diagnostics, never public circuit outputs.
        stats["fixture_only"] = dict(surplus=int(costs[:, 0, 0, 0].sum()) - result[0],
                                     active=int(np.count_nonzero(ids)), permits=result[1])
    return stats, mpc.round_bytes


def association_check():
    """Both plans cost zero. A local 'first minimum' is not a global tie rule."""
    costs = np.zeros((3, 2, 2, 1), dtype=U)
    costs[1, :, :, 0] = [[1, 0], [0, 1]]
    # The midpoint must switch state at optimum. Computing from the left
    # chooses the second junction first, from the right the first junction.
    path10 = [(0, 1, 0), (1, 0, 0), (0, 0, 0)]
    path01 = [(0, 0, 0), (0, 1, 0), (1, 0, 0)]

    def both(menu, bound, left, right):
        check(menu, bound, small=True, expected=left)
        reverse = menu[::-1].swapaxes(1, 2)
        check(reverse, bound, small=True,
              expected=[(t, s, r) for s, t, r in reversed(right)])

    both(costs, 1, path10, path01)
    # A declared secondary objective, 2*first + second, is smaller
    # than one unit of scaled primary cost and is global to the instance.
    ranked = 4 * costs
    ranked[0, :, 1, 0] += 2
    ranked[1, :, 1, 0] += 1
    both(ranked, 5, path01, path01)
    print("Reassociation changed tied allocation 10 vs 01; fixed global rank gave 01 twice")


def supply_chain():
    """Five owners. Producing for either route consumes the only permit."""
    idle, sell, process, buy = (0, 0, 0), (0, 1, 1), (1, 1, 0), (1, 0, 0)
    first = [sell, process, buy, idle, idle]
    second = [idle, idle, idle, sell, buy]
    trace = None
    for relay, optimum, path in [({process: -2}, 6, first), ({}, 5, second)]:
        offers = [{sell: -3}, relay, {buy: 11}, {sell: -1}, {buy: 6}]
        menus, bounds = zip(*(order(5, 2, 1, 11, bids) for bids in offers))
        costs = np.stack(menus)
        assert exhaustive(costs) == (5 * 11 - optimum, 1)
        stats, rounds = check(costs, bounds[0], small=True, expected=path, audit_orders=True)
        assert trace is None or trace == rounds
        trace = rounds
        print("Supply chain", json.dumps(stats))


def sparse_market():
    """A private subset of ordinary sales, permitted sales, relays and buys."""
    n = 4096
    rng = np.random.default_rng(20261216)
    actions = [(0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 0, 0)]
    menus = []
    for row in rng.integers(1, 201, size=(n, len(actions))).tolist():
        # Values over 100 omit the corresponding action from this owner's menu.
        bids = {action: value if action == (1, 0, 0) else -value
                for action, value in zip(actions, row) if value <= 100}
        menu, bound = order(n, 2, 2, 100, bids)
        menus.append(menu)
    return check(np.stack(menus), bound, audit_orders=True)


def main():
    rng = np.random.default_rng(452)
    count = 0
    for n, states, credits in product(range(1, 6), range(1, 4), range(1, 4)):
        shape = (n, states, states, credits)
        _, tied = check(np.zeros(shape, dtype=U), 9, small=True)
        _, trace = check(rng.integers(10, size=shape, dtype=U), 9, small=True)
        assert tied == trace
        count += 2
    # Two owners compete for one credit. Spending it on the locally
    # cheaper transition at owner 0 would cost 10, versus 4 at owner 1.
    conflict = np.array([[[[3, 0]]], [[[10, 1]]]], dtype=U)
    assert exhaustive(conflict) == (4, 1)
    check(conflict, 10, small=True)
    limit = np.array([[[[2**31-1, 0]]]], dtype=U)
    check(limit, 2**31-1, small=True)
    try:
        check(conflict, 2**30)
    except ValueError as error:
        assert "cost bound" in str(error)
    else:
        raise AssertionError("unsafe bound accepted")
    association_check()
    supply_chain()
    print(f"{count+4} exhaustive checks, equal-shape traces and overflow guard passed")
    for n, states, budget in [(64, 2, 2), (512, 2, 2), (4096, 2, 2),
                              (512, 2, 5), (512, 4, 2)]:
        menu = rng.integers(1001, size=(n, states, states, budget+1), dtype=U)
        stats, trace = check(menu, 1000)
        print(json.dumps(stats))
        if n == 4096:
            sparse, sparse_trace = sparse_market()
            assert sparse_trace == trace
            print("Sparse market", json.dumps(sparse))


if __name__ == "__main__":
    main()
