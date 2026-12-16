"""Two 24-vertex triangulations. Compare sparse consistency and global gluing.

A bit at a vertex is a toy release label. An edge bit is the claimed XOR
between two charts. The two tasks are different: a cut tests label
agreement, a triangle tests whether the three edge bits compose to zero.
"""

from itertools import combinations, product


def torus():
    def vid(x, y):
        return 6 * (y % 4) + x % 6

    for x, y in product(range(6), range(4)):
        a, b, c, d = (vid(x, y), vid(x + 1, y), vid(x, y + 1), vid(x + 1, y + 1))
        yield a, b, d
        yield a, c, d


def curved():
    # Nonzero vectors modulo sign over F7. Neighbors have determinant ±1.
    points = [
        (a, b) for a, b in product(range(7), repeat=2) if (a, b) < (-a % 7, -b % 7)
    ]
    assert len(points) == 24

    def adjacent(u, v):
        a, b = points[u]
        c, d = points[v]
        return (a * d - b * c) % 7 in (1, 6)

    for tri in combinations(range(24), 3):
        if all(adjacent(u, v) for u, v in combinations(tri, 2)):
            yield tri


def insert(pivots, word):
    while word:
        j = word.bit_length() - 1
        if j not in pivots:
            pivots[j] = word
            return True
        word ^= pivots[j]
    return False


def analyze(triangles, degree):
    faces = sorted(tuple(sorted(f)) for f in triangles)
    edges = sorted({e for f in faces for e in combinations(f, 2)})
    checks = [sum(1 << edges.index(e) for e in combinations(f, 2)) for f in faces]
    stars = [sum(1 << j for j, e in enumerate(edges) if v in e) for v in range(24)]
    for v in range(24):
        # The link of every vertex is one cycle.
        link = [set(f) - {v} for f in faces if v in f]
        reached = set(link[0])
        for _ in range(degree):
            for pair in link:
                if pair & reached:
                    reached.update(pair)
        assert len(reached) == len(link) == degree == stars[v].bit_count()
    assert all(sum((c >> i) & 1 for c in checks) == 2 for i in range(len(edges)))
    exact, tests = {}, {}
    for star in stars:
        assert not any((star & c).bit_count() % 2 for c in checks)
        insert(exact, star)
    for c in checks:
        insert(tests, c)
    assert len(exact) == 23 and len(tests) == len(faces) - 1
    # Build the kernel of the triangle tests one free variable at a time.
    # A word independent of the stars cannot come from any vertex labeling.
    span = exact.copy()
    twists = []
    for j in range(len(edges)):
        if j in tests:
            continue
        word = 1 << j
        for i, c in sorted(tests.items()):
            word |= ((word & c).bit_count() % 2) << i
        assert all((word & c).bit_count() % 2 == 0 for c in checks)
        if insert(span, word):
            twists.append(word)
    assert len(span) + len(tests) == len(edges)
    # Complete the local tests with independent loop tests. Enumerate
    # simple cycles by length, starting at their smallest vertex.
    neighbors = [[] for _ in stars]
    for j, (u, v) in enumerate(edges):
        neighbors[u].append((v, 1 << j))
        neighbors[v].append((u, 1 << j))

    def cycles(path, remaining, word):
        for v, bit in neighbors[path[-1]]:
            if remaining == 1:
                if v == path[0] and path[1] < path[-1]:
                    yield word ^ bit
            elif v > path[0] and v not in path:
                yield from cycles(path + [v], remaining - 1, word ^ bit)

    complete = tests.copy()
    loops = []
    for length in range(3, len(stars) + 1):
        for v in range(len(stars)):
            for c in cycles([v], length, 0):
                if insert(complete, c):
                    loops.append(c)
        if len(complete) == len(edges) - len(exact):
            break
    # The new equations annihilate every possible vertex labeling. Equal
    # dimensions then prove their common kernel equals the space of gradients.
    assert all((c & v).bit_count() % 2 == 0 for c in loops for v in stars)
    assert len(loops) == len(twists)
    assert len(complete) + len(exact) == len(edges)
    for mask in range(1, 1 << len(twists)):
        word = 0
        for i, twist in enumerate(twists):
            if mask >> i & 1:
                word ^= twist
        assert any((c & word).bit_count() % 2 for c in loops)

    # Complement symmetry lets us fix vertex zero. A Gray-code walk updates
    # the cut in one XOR. Each side holds twelve vertices.
    cut, subset, best = stars[0], 1, (len(edges) + 1, 0)
    for j in range(1, 1 << 23):
        i = (j & -j).bit_length()
        subset ^= 1 << i
        cut ^= stars[i]
        if subset.bit_count() == 12 and cut.bit_count() < best[0]:
            best = cut.bit_count(), subset
    return dict(
        vertices=24,
        edges=len(edges),
        triangles=len(faces),
        min_balanced_cut=best[0],
        fraction=best[0] / len(edges),
        invisible_bits=len(twists),
        twist_classes=2 ** len(twists),
        added_loop_lengths=[c.bit_count() for c in loops],
    )


if __name__ == "__main__":
    for name, triangles, degree in [("flat", torus(), 6), ("curved", curved(), 7)]:
        print(name, analyze(triangles, degree))
