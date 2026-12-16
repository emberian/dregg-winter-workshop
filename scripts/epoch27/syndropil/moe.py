#!/usr/bin/env python3
"""Exact controls for the private MoE proposal. Plaintext, no proof system."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from math import log2, prod


def selected(z, slots, bits, p):
    """Check a nonempty, ordered (expert, score) list by a packed cutoff."""
    E = len(z)
    B = 1 << ((E - 1).bit_length() + bits)
    assert 2 * B < p
    if not all(0 <= s < 1 << bits for s in z):
        return False
    keys = [E*s + E-1-e for e, s in enumerate(z)]
    if not all(0 <= e < E and z[e] == s for e, s in slots):
        return False
    ranks = [keys[e] for e, _ in slots]
    if any(a <= b for a, b in zip(ranks, ranks[1:])):
        return False
    cutoff = ranks[-1]
    # Witness sigma in {0,1}. Each legal assignment is unique.
    def allowed(a, sigma):
        delta = a-cutoff if sigma else cutoff-a-1
        return delta % p < B
    flags = [int(allowed(a, 1)) for a in keys]
    assert all(allowed(a, s) and not allowed(a, 1-s) for a, s in zip(keys, flags))
    return Counter(slots) == Counter((e, z[e]) for e, s in enumerate(flags) if s)


def encode(row, p):
    """Systematic RS at 0,...,2n-1 via Lagrange. Tiny dimensions only."""
    n = len(row)
    assert 2*n <= p
    def basis(i, x):
        return prod((x-j)*pow(i-j, -1, p) for j in range(n) if i != j) % p
    return list(row) + [sum(a*basis(i, x) for i, a in enumerate(row)) % p
                        for x in range(n, 2*n)]


def combine(a, rows, p):
    assert len(a) == len(rows)
    return [sum(x*y for x, y in zip(a, col)) % p for col in zip(*rows)]


def group(ids, x, r, pad, p):
    """Plaintext reference for sorted calls plus one end marker per label."""
    assert sorted(set(pad)) == pad and set(ids) <= set(pad)
    assert len(x) == len(r) == len(ids)
    events = [(e, 0, i) for i, e in enumerate(ids)] + [(e, 1, 0) for e in pad]
    out = {}
    acc = [0]*len(x[0])
    for e, end, i in sorted(events):
        if end:
            out[e], acc = acc, [0]*len(acc)
        else:
            acc = [(a+r[i]*b) % p for a, b in zip(acc, x[i])]
    return out


def hash_pair(a, b):
    return sha256(b'node'+a+b).digest()


def leaf(e, j, col):
    # Tiny public byte fixture. Production needs private salts and full domains.
    return sha256(b'leaf'+bytes([e,j,*col])).digest()


def schedules():
    """Exhaust all addresses for 1 to 5 calls to a four-expert bank."""
    p, E, n = 17, 4, 3
    w = [[[((e+1)*(j+1)+d) % p for j in range(n)] for d in range(2)]
         for e in range(E)]
    bank = [list(zip(*(encode(row, p) for row in W))) for W in w]
    counts = [0, 0]
    for N in range(1,6):
        x, r = [[1,i+1] for i in range(N)], [2*i+1 for i in range(N)]
        for ids in product(range(E), repeat=N):
            y = [combine(row,w[e],p) for row,e in zip(x,ids)]
            target = encode(combine(r,y,p),p)
            if N < E:
                queries = [(e, [(r[i]*a) % p for a in x[i]])
                           for i,e in enumerate(ids)]
            else:
                queries = list(group(ids, x, r, list(range(E)), p).items())
            assert len(queries) == min(N,E)
            got = [sum(sum(a*b for a,b in zip(B,bank[e][j]))
                       for e,B in queries) % p for j in range(2*n)]
            assert got == target
            counts[N >= E] += 1
    print(f'per_call_cases={counts[0]} canonical_cases={counts[1]}')


def test():
    count = 0
    for z in product(range(4), repeat=4):
        best = sorted(range(4), key=lambda i: (-z[i], i))
        for k in range(1,5):
            for order in permutations(range(4), k):
                slots = [(e, z[e]) for e in order]
                assert selected(z, slots, 2, 37) == (list(order) == best[:k])
                count += 1
    assert not selected([1,1], [(0,1), (0,1)], 2, 37)
    assert not selected([1,1], [(0,2)], 2, 37)
    print(f'top_k_orders={count} ties_duplicate_and_score_controls=ok')
    schedules()

    p, n = 7, 3
    w = [[[1,2,0], [3,0,4]], [[3,6,1], [2,3,4]]]
    bank = [[list(col) for col in zip(*(encode(row,p) for row in W))] for W in w]
    ids, x = [1,0], [[1,4], [1,4]]
    y = [combine(row,w[e],p) for row,e in zip(x,ids)]
    assert group([1,1], x, [1,3], [0,1], p) == {0:[0,0], 1:[4,2]}
    # Two experts, one root per column. Swapping in an honest sibling
    # from another address is invalid even when its own opening is valid.
    for j in range(2*n):
        a,b = [leaf(e,j,bank[e][j]) for e in range(2)]
        root = hash_pair(a,b)
        assert root != hash_pair(leaf(0,j,bank[1][j]), b)
        assert root != hash_pair(leaf(0,j+1,bank[0][j]), b)

    def hits(outputs, r):
        B = group(ids, x, r, [0,1], p)
        lhs = encode(combine(r, outputs, p),p)
        rhs = [sum(sum(a*b for a,b in zip(B[e],bank[e][j])) for e in B) % p
               for j in range(2*n)]
        return sum(a == b for a,b in zip(lhs,rhs))
    # Residual polynomial x(x-1) hits n-1 roots, with opposite signs on slots.
    wrong = [combine([1,s], [row,[0,0,2]], p) for row,s in zip(y,[1,-1])]
    assert all(hits(y,r) == 2*n for r in product(range(p),repeat=2))
    hist = Counter(hits(wrong,r) for r in product(range(p),repeat=2))
    assert hist == {6:7, 2:42} and all(hits(wrong,[r,r]) == 6 for r in range(p))
    miss = sum(Fraction(m*(a**2), p**2 * (2*n)**2) for a,m in hist.items())
    assert miss == Fraction(1,p) + Fraction(p-1,p) * Fraction(n-1,2*n)**2
    print(f'one_group_miss={miss} two_independent_groups={miss**2} tied_slots_miss=1')
    # A committed codeword with one corrupt systematic entry can look
    # like the *other* message almost everywhere without a registration check.
    bad = encode(y[0],p)
    bad[0] = (bad[0]+1) % p
    assert encode(bad[:n],p) != bad
    assert sum(a == b for a,b in zip(bad,encode(y[0],p))) == 2*n-1


def price():
    p, L, E, k, h, f = 2013265921, 40, 256, 8, 2048, 512
    M = 3*h*f
    for expansion, groups, probes in [(2,5,26),(4,5,13)]:
        upper = (Fraction(1,p) + Fraction(p-1,p)*Fraction(1,expansion)**probes)**groups
        assert upper < Fraction(1,2**128)
        samples = groups*probes
        cache = L*E*M*(1+4*(expansion-1))
        leaves = L*E*(2*f+h)*expansion
        print(f'expansion={expansion} miss_bits>={-log2(float(upper)):.3f} '
              f'payload_GiB={cache/2**30:.3f} leaves={leaves:,}')
        for T in (16,64):
            N = k*T
            D = min(E,N)
            words = L*D*(h+f)*samples
            rb = words*(1+4*(expansion-1))/expansion
            paths = L*D*2*samples
            folds = L*N*(h+f+2*f+h)*groups
            print(f'T={T} D={D} separate_GiB={L*N*M/2**30:.3f} cap_GiB={L*D*M/2**30:.3f} '
                  f'sampled_words={words:,} mean_GiB={rb/2**30:.3f} '
                  f'slices={paths:,} fold_terms={folds:,} '
                  f'B_MiB={D*(h+f)*4/2**20:.3f}')


if __name__ == '__main__':
    test()
    price()
