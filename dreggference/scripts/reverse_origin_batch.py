"""EVM isolation regression for reverse_order.py.

Use synthetic bank accounts to put four orders from two makers in flight.
The integrated browser + LiteSVM runner separately supplies real PDA reads.
Run with DSIG_THREADS=2 python3 dreggference/scripts/reverse_origin_batch.py.
"""
import json
import time

from reverse_origin import TERMS, reverse_origin, word


def publish_pair(first, second):
    """One checkpoint authenticates both openings, one on each side."""
    a, b = first.record, second.record
    root, _, right = second.bank_proof(b, [a])
    left = [first.digest(b"JSP2REV1/ACCOUNT/v1" + b)]
    first.send("publish", first.signer, first.sig("publish(bytes32)") + root, first.wrapper)
    for order, other, index, branch in ((first, second, 0, left), (second, first, 1, right)):
        call = order.relay(order.record, index, branch)
        # A valid account and membership proof for another funded intent
        # must not release money, even with identical amounts and expiry.
        order.reject("foreign account and proof", order.courier,
                     other.relay(order.record, index, branch), order.wrapper)
        order.reject("wrong branch", order.courier,
                     order.relay(order.record, 1 - index, branch), order.wrapper)
        order.reject("foreign terms", order.courier,
                     order.relay(other.record, index, branch), order.wrapper)
        order.check(1)
        order.opening = call


def exercise(route):
    expiry = int(time.time()) + 3600
    orders = []
    for i in range(4):
        # Each maker has both a fill and a refund. Distinct refund amounts
        # catch mis-accounting when a direct finalize supplies no order ID.
        order = route if not i else route.sibling(maker=(1, 6)[i % 2], solver=(2, 7)[i % 2])
        if i == 3:
            order.principal += 12345
        terms = order.prepare(word(1), word(10+i), word(20+i), 50000000, expiry,
                              word(2), word(3), lambda intent: route.digest(b"local-test/" + intent))
        order.fund(terms)
        fill = i < 2
        order.record = (order.account + b"JSP2REV1" + order.id + bytes([1 if fill else 2])
                        + (expiry + int(not fill)).to_bytes(8, "big") + word(40+i)
                        + (order.payout if fill else bytes(20)))
        orders.append(order)

    a, b, c, d = orders
    assert len({o.id for o in orders}) == 4
    assert len({o.wrapper for o in orders}) == 1
    route.rpc("evm_setNextBlockTimestamp", expiry + 2)
    publish_pair(a, d)
    publish_pair(c, b)
    route.rpc("evm_setNextBlockTimestamp", expiry + 86400)
    for order in (d, c):
        order.send("request", order.backup, order.opening, order.wrapper)
        order.check(4)
    for order in (b, a):
        balance = order.balance(order.payout)
        order.send("payout", order.backup, order.opening, order.wrapper)
        assert order.balance(order.payout) == balance + order.principal
        del order.active[order.id]
        order.check(2)
        order.reject("replay", order.courier, order.opening, order.wrapper)
    assert route.view(route.bridge, "finalizedHeight()") == word(2)
    assert route.view(route.bridge, "finalizedOutboxCount()") == word(2)
    route.rpc("evm_setNextBlockTimestamp", route.timestamp() + route.grace + 1)

    # Anyone can finalize at the Lean vault before the adapter is called.
    # Both refunds are now pooled but each credit is individually bound.
    balances = [o.balance(o.maker) for o in (c, d)]
    for order in (c, d):
        finalize = order.sig(f"finalizeOriginRefund({TERMS})") + order.abi
        order.send("finalize", order.courier, finalize, order.vault)
        del order.active[order.id]
        assert order.escrow() == order.expected + word(3)
        assert order.pin() == order.digest(order.account)
    assert route.balance(route.vault) == 0
    assert route.balance(route.wrapper) == c.principal + d.principal
    a.reject("paid order collecting pooled refunds", a.courier, a.collect(), a.wrapper)
    d.send("collect", d.backup, d.collect(), d.wrapper)
    assert [o.balance(o.maker) for o in (c, d)] == [balances[0], balances[1] + d.principal]
    assert route.balance(route.wrapper) == c.principal
    d.reject("second collection", d.courier, d.collect(), d.wrapper)
    c.send("collect", c.backup, c.collect(), c.wrapper)
    assert c.balance(c.maker) == balances[0] + c.principal
    for order in orders:
        order.check(2 if order in (a, b) else 3)
    print(json.dumps(dict(orders=[{k: v["gas"] for k, v in o.costs.items()} for o in orders],
                          rejected=sum(len(o.rejections) for o in orders))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    with reverse_origin() as route:
        exercise(route)
