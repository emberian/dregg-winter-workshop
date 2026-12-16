"""Exact coefficient tests for docs/notes/causal-convolution.md. No cryptography."""

P, N, K, T = 101, 5, 2, 6
WEIGHTS = [3, 1, 2, 7, 4]
INITIAL = [2, 3, 7, 6, 2]


def execute():
    """Causal reference. Only compute the N middle coefficients at each step."""
    states = [INITIAL]
    for t in range(T):
        row = []
        for x in range(K, K + N):
            total = 0
            for i in range(N):
                j = x - i
                if 0 <= j < N:
                    total += WEIGHTS[i] * states[t][j]
                    total += sum(states[u][i] * states[t - u][j] for u in range(t + 1))
            row.append(total % P)
        states.append(row)
    return states


# Sparse polynomials in X (channel), U (time). Missing coefficients are zero.
def pack(rows):
    return {(x, t): v for t, row in enumerate(rows) for x, v in enumerate(row) if v}


def add(*parts):
    out = {}
    for part in parts:
        for key, value in part.items():
            out[key] = (out.get(key, 0) + value) % P
    return {key: value for key, value in out.items() if value}


def shift(a, dx=0, dt=0):
    return {(x + dx, t + dt): v for (x, t), v in a.items()}


def mul(a, b):
    out = {}
    for (x, t), av in a.items():
        for (y, u), bv in b.items():
            key = (x + y, t + u)
            out[key] = (out.get(key, 0) + av * bv) % P
    return {key: value for key, value in out.items() if value}


def window(a, x0, t0, width, length):
    return {(x - x0, t - t0): v for (x, t), v in a.items()
            if x0 <= x < x0 + width and t0 <= t < t0 + length}


def bounded(a, width, length):
    return all(0 <= x < width and 0 <= t < length for x, t in a)


def check(states, symbols, *, widen_low=False):
    """Allow freshly fitted sidebands, final state and readout remainder per claim."""
    s, y = pack(states[:-1]), pack(states[1:])
    end, out = pack([states[-1]]), pack([[o] for o in symbols])
    if not (bounded(s, N, T) and bounded(y, N, T) and bounded(end, N, 1)
            and bounded(out, 1, T)):
        return False
    if add(s, shift(end, dt=T)) != add(pack([INITIAL]), shift(y, dt=1)):
        return False
    if y != add(out, shift(window(y, 1, 0, N - 1, T), dx=1)):
        return False

    product = mul(add(pack([WEIGHTS]), s), s)
    low = window(product, 0, 0, K, T)
    high = window(product, K + N, 0, N - 1 - K, T)
    future = window(product, 0, T, 2 * N - 1, T - 1)
    if widen_low:
        # Counterexample for the final-symbol edit. Permit one extra X power.
        low = add(low, {(K, T - 1): P - 1})
    return product == add(low, shift(y, dx=K), shift(high, dx=K + N),
                          shift(future, dt=T))


def check_split(states, split):
    """Local time starts over at the split. Include all prefix/new interactions."""
    a, b = pack(states[:split]), pack(states[split:-1])
    length = T - split
    carry = window(mul(a, a), 0, split, 2 * N - 1, split - 1)
    local = add(carry, mul(add(pack([WEIGHTS]), shift(b, dt=split)), b))
    mixed = mul(a, b)
    expected = pack(states[split + 1:])
    assert window(add(local, mixed, mixed), K, 0, N, length) == expected
    return window(local, K, 0, N, length) != expected


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    states = execute()
    output = [s[0] for s in states[1:]]
    assert check(states, output)
    assert not check(states, [(output[0] + 1) % P, *output[1:]])
    print("Output symbols", output, "final state", states[-1])
    edits = 0
    for t in range(1, T + 1):
        for x in range(N):
            for delta in range(1, P):
                changed = [row[:] for row in states]
                changed[t][x] = (changed[t][x] + delta) % P
                assert not check(changed, [s[0] for s in changed[1:]])
                edits += 1
    print("Rejected single-coordinate edits", edits)
    changed = [row[:] for row in states]
    changed[-1][0] += 1
    wrong = [s[0] for s in changed[1:]]
    assert not check(changed, wrong) and check(changed, wrong, widen_low=True)
    print("Widening L admitted final symbol", wrong[-1])
    failures = sum(check_split(states, split) for split in range(1, T))
    assert failures == T - 1
    print("Splits requiring mixed terms", failures, "of", T - 1)


if __name__ == "__main__":
    main()
