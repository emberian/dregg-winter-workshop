"""An ask cost curve forgets which filled units will reverse next call.

Run with python3 -B docs/notes/epoch-mpc/composition_check.py.
The two synthetic worlds are separate registrations, each closed once per
epoch. No wallet needs two histories or a preview. Only the specified public
fields are compared, not ciphertexts, keys, roots, ranks or timing. The
seller's own terminal answer suffices given these two possible books.
"""
from itertools import accumulate, permutations
from secrets import token_bytes

from check_positions import oracle
from decision import Voter, admitted, decision_root
from positions import freeze, setup, submit, wallet_mask


GRID = 6
CLOSES = 2
LP, ASK, BUYER, SELLER = range(4)


def sealed(orders):
    roles = [(lp, first) for _, _, lp, first in orders]
    ctx, seats, senders, sk, recipients = setup(GRID, roles, CLOSES)
    tickets, seeds = zip(*(submit(ctx, GRID, i, senders[i], recipients, limit, bid)
                           for i, (limit, bid, _, _) in enumerate(orders)))
    _, frozen = freeze(ctx, GRID, seats, tickets)
    beacon = token_bytes(32)
    root = decision_root(ctx, frozen, beacon)
    voters = [Voter() for _ in range(4)]
    public = [v.key.public_key() for v in voters]
    votes = [v.vote(ctx, root) for v in voters[:3]] + [None]
    venue, perm = admitted(ctx, GRID, seats, frozen, sk, CLOSES, beacon, public, votes)
    prices, rounds = [], []
    for _ in range(CLOSES):
        price, mpc = venue.advance()
        prices.append(price)
        rounds.append(tuple(mpc.round_bytes))
    masked = venue.finish()
    # Test harness collects each wallet's independent view in registration
    # order. A participant needs only its own seeds and public row index.
    words = [int(masked[perm.index(i)]) ^ wallet_mask(seed, root)
             for i, seed in enumerate(seeds)]
    sizes = [tuple(map(len, t.boxes)) for t in tickets]
    return (roles, prices, sizes, rounds, masked.nbytes), words


def experiment():
    observations = []
    for maker, trader in [(4, 5), (5, 4)]:
        # (limit, bid, reversible LP, first eligible epoch). Both outside
        # traders commit before the first call, including the late seller.
        orders = [(maker, False, True, 0), (trader, False, False, 0),
                  (4, True, False, 0), (4, False, False, 1)]
        curve = list(accumulate(sorted([maker, trader]), initial=0))
        assert curve == [0, 4, 9]  # Minimum limit cost of exporting 0, 1, 2 X.
        fields, words = sealed(orders)
        observations.append(fields)
        _, prices, _, _, _ = fields
        assert prices == [4, 4]
        # Trader word = 2 * execution tick + final Y-side bit. LP word
        # records only the final side. All four views are test data.
        assert words == ([0, 0, 8, 9] if maker == 4 else [0, 9, 8, 0])
        for traders in permutations([ASK, BUYER, SELLER]):
            rank = (*traders, LP)
            assert oracle(GRID, [orders[i] for i in rank], CLOSES) == (
                prices, [words[i] for i in rank])
        payout = "4 Y" if words[SELLER] == 9 else "1 X"
        print(f"LP ask {maker}, trader ask {trader}, curve {curve}, prices {prices}, "
              f"wallet words [LP, ask, buyer, seller] {words}, seller gets {payout}")
    assert observations[0] == observations[1]


if __name__ == "__main__":
    experiment()
