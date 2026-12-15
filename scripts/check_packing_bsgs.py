#!/usr/bin/env python3
"""Small exact ring test and switch DAG counts for docs/notes/packing-bsgs.md."""
from random import Random

Q = 288230373735792641
N = 32
Z = 256
ELL = 8
ZERO = (0,) * N


def center(c):
    return (c + Q // 2) % Q - Q // 2


def digits(c, z=Z, ell=ELL):
    """Like decompose in stream_reinspire.rs, leave the last carry intact."""
    v = center(c)
    ds = []
    for _ in range(ell - 1):
        d = (v + z // 2) % z - z // 2
        ds.append(d)
        v = (v - d) // z
    ds.append(v)
    assert sum(d * z**i for i, d in enumerate(ds)) == center(c)
    return ds


def add(*terms):
    return tuple(sum(xs) % Q for xs in zip(*terms))


def scale(c, x):
    return tuple(c * a % Q for a in x)


def monomial(i):
    return tuple((-1)**(i // N) % Q if j == i % N else 0 for j in range(N))


def mul(x, y):
    buf = [0] * (2 * N)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            buf[i+j] += a*b
    return tuple((buf[i] - buf[i+N]) % Q for i in range(N))


def auto(x, h):
    out = [0] * N
    for i, a in enumerate(x):
        j = i*h % (2*N)
        out[j % N] = (a if j < N else -a) % Q
    return tuple(out)


def tau(x, k):
    return auto(x, pow(5, k, 2*N))


def fold(xs, stride, direct, shift, plus):
    if direct:
        return plus(xs[0], *(shift(x, i*stride) for i, x in enumerate(xs) if i))
    acc = xs[-1]
    for x in reversed(xs[:-1]):
        acc = plus(x, shift(acc, stride))
    return acc


def schedule(mode, xs, width, shift, plus):
    if mode == 'binary':
        stride = 1
        while len(xs) > 1:
            # An odd tail keeps its position until the next larger stride.
            paired = [plus(x, shift(y, stride)) for x, y in zip(xs[::2], xs[1::2])]
            if len(xs) % 2:
                paired.append(xs[-1])
            xs = paired
            stride *= 2
        return xs[0]
    if mode == 'serial':
        return fold(xs, 1, False, shift, plus)
    direct = mode == 'direct'
    rows = [fold(xs[i:i+width], 1, direct, shift, plus) for i in range(0, len(xs), width)]
    return fold(rows, width, direct, shift, plus)


def counts(mode, m, width):
    calls = []

    def shift(depth, k):
        calls.append(k)
        return depth+1

    depth = schedule(mode, [0]*m, width, shift, max)
    return len(calls), depth, len(set(calls))


def test_phase(mode, sign, s, fs):
    # A state is (A, C, E), with phase C + A*u = target + E.
    u = auto(s, sign)
    inv_n = pow(N, -1, Q)
    us = [scale(inv_n, add(*(mul(tau(monomial(i), -k), auto(f, sign))
                             for i, f in enumerate(fs)))) for k in range(N//2)]
    rng = Random(42)
    keys = {}
    calls = []

    def shift(state, k):
        a, c, e = state
        calls.append(k)
        if k not in keys:
            keys[k] = []
            for l in range(ELL):
                mask = tuple(rng.randrange(Q) for _ in range(N))
                err = tuple(rng.randrange(-1, 2) for _ in range(N))
                key = add(scale(-1, mul(mask, u)), err, scale(Z**l, tau(u, k)))
                keys[k].append((mask, key, err))
        ds = list(zip(*(digits(v) for v in tau(a, k))))
        return plus((ZERO, tau(c, k), tau(e, k)),
                    *(tuple(mul(d, p) for p in key) for d, key in zip(ds, keys[k])))

    def plus(*states):
        return tuple(add(*ps) for ps in zip(*states))

    a, c, e = schedule(mode, [(v, ZERO, ZERO) for v in us], 4, shift, plus)
    assert len(calls) == N//2 - 1
    phase = add(c, mul(a, u), scale(-1, e))
    assert phase == add(*(tau(mul(v, u), k) for k, v in enumerate(us)))
    return phase


def main():
    z = 2**19
    assert z**3 < Q
    for sign in (-1, 1):
        ds = digits(sign*(Q//2), z, 3)
        assert ds == [0, -sign*2304, sign*z]
        print('endpoint', sign*(Q//2), ds)
    rng = Random(123)
    s = tuple(rng.randrange(-2, 3) for _ in range(N))
    fs = [tuple(rng.randrange(Q) for _ in range(N)) for _ in range(N)]
    target = tuple(mul(s, f)[0] for f in fs)
    for name, expected in [('serial', (2047, 2047, 1)), ('blocked', (2047, 94, 2)),
                           ('direct', (2047, 2, 94)), ('binary', (2047, 11, 11))]:
        assert add(*(test_phase(name, sign, s, fs) for sign in (-1, 1))) == target
        result = counts(name, 2048, 32)
        assert result == expected
        print(name, 'small phase OK, full (work, depth, keys)', result)
    # One reused baby error of 1, F_0 = 1, all other F_i = 0.
    error = center(4 * pow(N, -1, Q))
    assert error == -(Q-1)//8
    print('reused baby error after 4 giant terms', error)


if __name__ == '__main__':
    main()
