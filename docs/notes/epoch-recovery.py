"""One daily close, with mandatory terminal settlement for every position.

The ideal verifier privately recomputes the unique result and checks that
the published leaves open to exactly those balances under wallet-selected
salts bound at funding. The immutable ordered vector doubles as the data
needed to spend each note. An owner retains only its own policy, slot and
recovery secret. No auxiliary deliveries, operator-held keys or new witnesses.

This checks an accounting interface in the clear. Secrets below are test
fixtures. Real use needs private evaluation and sound proofs of funding,
execution, correct salt derivation and spending, a durable ledger, and
nonreused high-entropy secrets. Public slot order leaks linkage. Preview
before acceptance and selective abort remain possible. The contract awards
no firm fill before the whole vector commits. It cannot hide a rolled
balance from a wallet that has this recovery interface.
"""

from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product

FREEZE, EXPIRY = 10, 20
CAP = 3  # public maximum price, integer lots
DAY = 7
SLOTS = range(4)


def digest(*xs):
    return sha256(repr(xs).encode("ascii")).hexdigest()


@dataclass(frozen=True)
class Position:
    slot: int
    prices: tuple = ()  # LP, initially all X
    order: int = 0      # positive buys and negative sells

    def held(self):
        return len(self.prices) + max(-self.order, 0), CAP * max(self.order, 0)

    def candidates(self):
        if self.prices:
            for sold in range(len(self.prices) + 1):
                yield len(self.prices) - sold, sum(self.prices[:sold])
        else:
            x, y = self.held()
            direction = 1 if self.order >= 0 else -1
            for filled in range(abs(self.order) + 1):
                for cost in range(filled, CAP * filled + 1):
                    yield x + direction * filled, y - direction * cost

    def salt(self, day):
        # Test fixture for a fresh private salt and fixed spending identity.
        return digest("test-only secret", day, self.slot)

    def leaf(self, day, amount):
        return digest("venue/X/Y/close", day, self.slot, self.salt(day), amount)

    def recover(self, day, leaves):
        # A spend here uses the complete saved vector as membership witness.
        if len(leaves) != len(SLOTS):
            return None
        matches = [a for a in self.candidates() if self.leaf(day, a) == leaves[self.slot]]
        return matches[0] if len(matches) == 1 else None


def execute(book):
    # Two funded ladders then two signed, clipped positions in frozen order.
    ladder = sorted((p, lp.slot) for lp in book[:2] for p in lp.prices)
    cursor, traders = 0, []
    for trader in book[2:]:
        nxt = max(0, min(len(ladder), cursor + trader.order))
        cost = sum(p for p, _ in ladder[:nxt]) - sum(p for p, _ in ladder[:cursor])
        x, y = trader.held()
        traders.append((x + nxt - cursor, y - cost))
        cursor = nxt
    lps = []
    for lp in book[:2]:
        sold = [p for p, i in ladder[:cursor] if i == lp.slot]
        lps.append((len(lp.prices) - len(sold), sum(sold)))
    return tuple(lps + traders)


class Ledger:
    def __init__(self, book):
        self.book = book
        self.output = None
        self.spent = set()
        self.now = FREEZE - 1

    def commit(self, vector):
        if not FREEZE <= self.now < EXPIRY or self.output is not None or self.spent:
            return False
        expected = tuple(p.leaf(DAY, a) for p, a in zip(self.book, execute(self.book)))
        if vector != expected:
            return False
        self.output = vector  # atomic spend of the whole book and durable publication
        self.book = None      # destroy even the ideal verifier's input
        return True

    def refund(self, slot):
        if self.now < EXPIRY or self.output is not None or slot in self.spent:
            return None
        self.spent.add(slot)
        return self.book[slot].held()  # destination fixed to the original owner

    def redeem(self, slot, amount, salt):
        if self.output is None or slot in self.spent:
            return False
        if self.output[slot] != digest("venue/X/Y/close", DAY, slot, salt, amount):
            return False
        self.spent.add(slot)
        return True


def experiment(book, order):
    paid = execute(book)
    assert tuple(map(sum, zip(*paid))) == tuple(map(sum, zip(*(p.held() for p in book))))
    vector = tuple(p.leaf(DAY, a) for p, a in zip(book, paid))
    ledger = Ledger(book)
    assert not ledger.commit(vector)
    ledger.now = EXPIRY - 1
    assert not ledger.commit((digest(vector),))  # root without leaves
    for i in SLOTS:
        assert not ledger.commit(vector[:i] + vector[i + 1:])
        stale = book[i].leaf(DAY - 1, paid[i])
        assert not ledger.commit(vector[:i] + (stale,) + vector[i + 1:])
        wrong = book[i].leaf(DAY, (paid[i][0] + 1, paid[i][1]))
        assert not ledger.commit(vector[:i] + (wrong,) + vector[i + 1:])
        assert ledger.refund(i) is None
    assert not ledger.commit(vector[::-1])
    assert ledger.commit(vector) and not ledger.commit(vector)
    # All operators disappear here. Only the ordered leaves survive publicly.
    ledger.now = EXPIRY + 100
    for i in order:
        amount = book[i].recover(DAY, ledger.output)
        salt = book[i].salt(DAY)
        assert amount == paid[i]
        assert ledger.refund(i) is None
        assert not ledger.redeem(i, amount, book[i].salt(DAY - 1))
        assert not ledger.redeem(i, (amount[0] + 1, amount[1]), salt)
        assert ledger.redeem(i, amount, salt) and not ledger.redeem(i, amount, salt)

    # Alternative history. Operator withholds a single leaf then disappears.
    abort = Ledger(book)
    abort.now = EXPIRY - 1
    assert not abort.commit(vector[:-1])
    abort.now = EXPIRY
    assert not abort.commit(vector)
    for i in order:
        assert abort.refund(i) == book[i].held() and abort.refund(i) is None
        assert not abort.redeem(i, paid[i], book[i].salt(DAY)) and not abort.commit(vector)


if __name__ == "__main__":
    policies = list(combinations_with_replacement(range(1, CAP + 1), 2))
    books = trials = 0
    for a, b, u, v in product(policies, policies, range(-2, 3), range(-2, 3)):
        book = (Position(0, a), Position(1, b), Position(2, order=u), Position(3, order=v))
        books += 1
        for order in permutations(SLOTS):
            experiment(book, order)
            trials += 1
    print(books, "books,", trials, "redemption orders, each tested on close and expiry")
    # A hidden roll cannot simply reuse even a nonspendable copy of this vector.
    seat = Position(0, (1, 2))
    before = (seat, Position(1, (2, 3)), Position(2), Position(3))
    after = (*before[:2], Position(2, order=1), before[3])
    observations = [seat.recover(DAY, tuple(p.leaf(DAY, a) for p, a in zip(b, execute(b))))
                    for b in (before, after)]
    assert observations == [(2, 0), (1, 1)]
    print("Roll or preview discloses LP holdings", observations)
