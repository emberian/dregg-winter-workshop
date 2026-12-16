"""Packing identities only. Requires NumPy. Optional Paillier test needs cryptography."""
from math import lcm
from secrets import randbelow
from random import Random
from sys import argv
import numpy as np

import semisymbolic as graph

P, D, H = 65521, 5120, 68
PAD, B, S = 1 << 179, 1 << 180, 17
M = D * (P - 1)**2


def pack(row):
    assert len(row) == S and all(0 <= x < B for x in row)
    return sum(x << (180*i) for i, x in enumerate(row))


def unpack(n):
    assert 0 <= n < B**S
    return [(n >> (180*i)) % B for i in range(S)]


def decide(a, t):
    u, scores = [], []
    for i, row in enumerate(t):
        assert len(row) == len(u)
        z = (a[i] + sum(w*x for w, x in zip(row, u))) % P
        if i < 64:
            u.append(z*z % P)
        else:
            scores.append(z)
    return max(range(4), key=scores.__getitem__)


def control():
    rng = Random(124)
    assert H*M*(1 << 128) < PAD and PAD - 1 + M < B and B**S < 1 << 3071
    assert unpack(pack([P-1]*S)*D*(P-1) + pack([PAD-1]*S)) == [M+PAD-1]*S
    # Match semisymbolic.main, including its seeded matrices and input.
    assert (P, D, H) == (graph.P, graph.D, graph.N)
    gen = np.random.default_rng(122769)
    q = gen.integers(P, size=(H, D), dtype=graph.F)
    matrix = np.tril(gen.integers(P, size=(H, 64), dtype=graph.F), -1)
    x = gen.integers(P, size=D, dtype=graph.F)
    t = [row[:min(i,64)].tolist() for i, row in enumerate(matrix)]
    expected = q @ x % P
    reads, _ = graph.clear(expected, matrix)
    actual = []
    for start in range(0,H,S):
        masks = [rng.randrange(PAD) for _ in range(S)]
        packed = pack(masks)
        for v, col in zip(x.tolist(),q[start:start+S].T.tolist(),strict=True):
            packed += pack(col)*v
        actual.extend((v-r) % P for v,r in zip(unpack(packed),masks))
    assert expected.tolist() == actual
    winner = decide(actual,t)
    assert winner == reads[64:].argmax()
    assert decide([0]*H, t) == 0
    # An unbound client share or server mask can set a chosen score.
    assert decide([0]*(H-1)+[1],t) == 3
    print(f'{D=}, projections={H}, packed={H//S}, {winner=}, max_lane_ok, tie=0, changed_share=3')


def paillier_control():
    # Single-column smoke test under an ephemeral RSA modulus, not a timing.
    from cryptography.hazmat.primitives.asymmetric.rsa import generate_private_key
    from math import gcd
    k = generate_private_key(public_exponent=65537,key_size=3072).private_numbers()
    n = k.p*k.q
    lam = lcm(k.p-1,k.q-1)
    assert gcd(lam,n) == 1 and n > B**S
    def enc(m):
        r = 1 + randbelow(n-1)
        while gcd(r,n) != 1:
            r = 1 + randbelow(n-1)
        return (1+n*m)*pow(r,n,n*n) % (n*n)
    def dec(c):
        z = pow(c,lam,n*n)-1
        assert z % n == 0
        return z//n*pow(lam,-1,n) % n
    q = [P-1-i for i in range(S)]
    r = [randbelow(PAD) for _ in q]
    c = pow(enc(P-1),pack(q),n*n)*enc(pack(r)) % (n*n)
    assert unpack(dec(c)) == [v*(P-1)+m for v,m in zip(q,r)]
    print("Paillier 3072 single encrypted column, 17 lanes OK")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('requires assertions')
    control()
    if '--paillier' in argv[1:]:
        paillier_control()
