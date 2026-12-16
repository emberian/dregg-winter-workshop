"""Why even a perfectly opaque executable would need a canonical input.

The two histories are synthetic, with the same public price. This is an
in-memory, four-signer safety check, not a consensus protocol.
"""
from decision import Voter, gate, record, decision_root, admitted
from positions import Venue, freeze, intake, setup, submit, wallet_mask


def experiment():
    # Both histories start at the same slot registration and operator keys.
    grid = 6
    ctx, seats, senders, sk, recipients = setup(grid, [(False, 0)]*2, closes=1)
    seller, seeds = submit(ctx, grid, 0, senders[0], recipients, 4, False)
    histories = []
    for limit in (3, 4):
        other, _ = submit(ctx, grid, 1, senders[1], recipients, limit, True)
        histories.append(freeze(ctx, grid, seats, [other, seller]))
    beacon = bytes(32)  # fixed public test input
    histories = [(decision_root(ctx, book, beacon), book) for _, book in histories]
    (r0, _), (r1, _) = histories
    assert r0 != r1

    # Deliberately evaluate both. A client can still compare its two
    # answers even when an outsider no longer gets their XOR.
    answers = []
    for root, book in histories:
        venue = Venue(seats, [intake(ctx, grid, book, i, s, root) for i, s in enumerate(sk)], 1)
        assert venue.advance()[0] == 4
        answers.append(int(venue.finish()[0]) ^ wallet_mask(seeds, root))
    assert answers == [0, 9]
    # Negative control for the former history-independent mask.
    pad = wallet_mask(seeds, ctx)
    assert (answers[0] ^ pad) ^ (answers[1] ^ pad) == 9

    # Now require a certificate *before* intake. Signer 3 equivocates.
    voters = [Voter() for _ in range(4)]
    keys = [v.key.public_key() for v in voters]
    first = [v.vote(ctx, r0) for v in voters[:2]] + [None, voters[3].vote(ctx, r0)]
    second = [v.vote(ctx, r1) for v in voters[:3]] + [voters[3].key.sign(record(ctx, r1))]
    assert gate(ctx, r0, keys, first)
    assert not gate(ctx, r1, keys, first)
    assert not gate(ctx, r1, keys, second)
    assert not gate(ctx, r0, keys, [first[0]]*4)
    assert gate(ctx, r0, keys, first)  # same answer may be recoverable repeatedly
    for book, seed in [(histories[1][1], beacon), (histories[0][1], bytes([1])*32)]:
        try:
            admitted(ctx, grid, seats, book, sk, 1, seed, keys, first)
        except ValueError as exc:
            assert str(exc) == "unconfirmed decision"
        else:
            raise AssertionError("alternate history or beacon accepted")
    print("Same price 4, different outcomes. Reused pad XOR 9. Conflicting certificate refused.")


if __name__ == "__main__":
    experiment()
