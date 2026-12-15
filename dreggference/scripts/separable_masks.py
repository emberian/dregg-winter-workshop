"""Quarter hidden-slot accounting and formal characteristic-two mask checks."""
from itertools import product
from math import ceil
import gzip
import struct

from note_frontier import ARTIFACT, shape


def round_image(poly, i):
    """Sum suffix coordinates over {0,1}. Keep prefix and X as indeterminates.

    Each monomial is a tuple of exponents. Any missing suffix variable
    annihilates the term. Remaining terms with equal prefixes cancel in pairs.
    """
    result = set()
    for exps in poly:
        if all(exps[i+1:]):
            result.symmetric_difference_update([exps[:i+1]])
    return result


def check_masks():
    for degrees in product((2, 3), repeat=4):
        n = len(degrees)
        for i, d in enumerate(degrees):
            # Check each independent coefficient, so identities extend by linearity.
            for j in range(d + 1):
                additive = (0,)*i + (j,) + (0,)*(n-1-i)
                for k in range(n-2):
                    assert not round_image([additive], k)
                if j == 1:
                    continue
                # h_i = 1 or X^j + X, multiplied by all later variables.
                basis = (0,) if j == 0 else (1, j)
                terms = [(0,)*i + (p,) + (1,)*(n-i-1) for p in basis]
                assert not round_image(terms, -1)  # whole cube
                for k in range(n):
                    got = round_image(terms, k)
                    assert got == (set() if k < i else {t[:k+1] for t in terms})


def report():
    check_masks()
    circuit = gzip.decompress(ARTIFACT.read_bytes())
    full, short = 42, 6
    header = 4 + 100*(5*full + 3*short)
    assert circuit[:4] == b'JSP2' and circuit[header:header+4] == b'SLBC'
    version, live, public, rows = struct.unpack_from('<4I', circuit, header+4)
    assert (version, live, public, rows) == (1, 6176, 44, 2195)
    assert live == 860 + full*117 + short*67
    stride = 6 + (live-1).bit_length()
    pack = (full+short-1).bit_length() + 2
    # Pairs, triples, other sends, products.
    groups = [
        (stride, 6 + (rows-1).bit_length(), 4, 1),
        (stride, 0, 2, 0),
        (6*pack + 11 + stride, 6*11, 8 + 6*3 + 1, 6),
        (20, 0, 0, 0),
    ]
    slots = [2*q + 3*c + other + 3*p for q,c,other,p in groups]
    assert slots == [99, 40, 399, 40]
    pairs, triples, sends, products = map(sum, zip(*groups))
    assert (pairs, triples, sends, products) == (136, 84, 33, 7)
    rounds = 2*pairs + 3*triples
    assert rounds == 524 and sum(slots) == 578
    bank = 5*sum(slots)
    aligned = 64*ceil(bank/64)
    assert (live, aligned, sum(slots)) == shape(16, 2)
    assert live + bank + 54 + 96 + 24*72 + 8*456 + 32*56 == 2**14
    print(f'{pairs+triples} rounds, {rounds} scalars, {sum(slots)} slots, {bank} words')
    # Capacity only, keeping 24 data rows, 72 pads and 64-word bank alignment.
    for words in (bank, 5*rounds, 420, 0):
        width = 72 + ceil((live + 64*ceil(words/64))/24)
        print(f'{words:4} bank words: width >= {width}, projection saving <= {40*(456-width)} B')


if __name__ == '__main__':
    report()
