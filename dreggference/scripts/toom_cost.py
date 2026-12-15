"""Compare the tower_fold pair schedule with nine-point Toom on the same wire fixture."""
from unittest.mock import patch

import tower_fold as tower

# w^2 + w = 1 and v^2 + v = w in tower.gf.
w, v = 0x54fd1265, 0x22b98da6
assert tower.gf(w, w) ^ w == 1 and tower.gf(v, v) ^ v == w


def toom(hoist=False):
    lines = []

    def bind(expr):
        name = f"r{len(lines)}"
        lines.append(f"let {name} := {expr}")
        return name

    def add(*xs):
        return bind(tower.xor(xs))

    def mul(x, y):
        return bind(f"and(mulmod({x},{y},{tower.M}),{tower.W})")

    def scale(x, c):
        return mul(x, hex(sum(((c >> i) & 1) << (8*i) for i in range(32))))

    points = (0, w, v, v ^ w)

    def evaluate(p):
        a, b, c, d, e = [bind(f"mload(add({p},{32*i}))") for i in range(5)]
        # In the basis 1,Y,z,Yz,q with z=Y^2+Y and q=Y^4+Y.
        c = add(c, d)
        b = add(b, c, e)
        upper = add(a, e, scale(c, w))
        slope = add(b, scale(d, w))
        pairs = [(a, b), (add(a, c), add(b, d)), (upper, slope), (add(upper, c), add(slope, d))]
        values = []
        for x, (base, step) in zip(points, pairs):
            y = add(base, scale(step, x)) if x else base
            values.extend([y, add(y, step)])
        return values + [e]

    setup = ""
    if hoist:
        for i, item in enumerate(evaluate("b")):
            lines.append(f"mstore(add(dst,{32*i}),{item})")
        setup = "function prepare(b,dst) { " + " ".join(lines) + " }"
        lines.clear()
        rhs = [f"mload(add(b,{32*i}))" for i in range(9)]
        values = [mul(x, y) for x, y in zip(evaluate("a"), rhs)]
    else:
        values = [mul(x, y) for x, y in zip(evaluate("a"), evaluate("b"))]

    # Invert a pair f(x),f(x+1) = base + step * (x or x+1).
    def invert(a, b, x):
        slope = add(a, b)
        return (add(a, scale(slope, x)) if x else a, slope)

    pairs = [invert(values[2*i], values[2*i+1], x) for i, x in enumerate(points)]
    a, c = invert(pairs[0][0], pairs[1][0], 0)
    b, d = invert(pairs[0][1], pairs[1][1], 0)
    aa, cc = invert(pairs[2][0], pairs[3][0], w)
    bb, dd = invert(pairs[2][1], pairs[3][1], w)
    # Finite points have q^2=q. Restore the leading term from infinity.
    h = values[-1]
    e, f, g, k = add(a, aa, h), add(b, bb), add(c, cc), add(d, dd)
    # Mod Y^5+Y^2+1, Yq=1, zq=Y+1, Yzq=z, q^2=Y^3+1.
    ck = add(c, k)
    outputs = [add(a, f, g, h), add(b, ck, e, g), add(ck, d), add(d, h), e]
    for i, x in enumerate(outputs):
        lines.append(f"mstore(add(out,{32*i}),{x})")
    return setup + " function prod(a,b,out) { " + " ".join(lines) + " }"


def pairs():
    """Precompute the ten challenge XORs once per round too."""
    code = tower.product()
    stores = []
    for i in range(5):
        stores.append(f"mstore(add(dst,{32*i}),mload(add(b,{32*i})))")
    for i, j in tower.combinations(range(5), 2):
        offset = 32*len(stores)
        stores.append(f"mstore(add(dst,{offset}),xor(mload(add(b,{32*i})),mload(add(b,{32*j}))))")
        expr = f"xor(b{i},b{j})"
        assert code.count(expr) == 1
        code = code.replace(expr, f"mload(add(b,{offset}))")
    return "function prepare(b,dst) { " + " ".join(stores) + " } " + code


def hoisted_kernel(bits, product, stride):
    # Table space is dead between the input and output conversions.
    with patch.object(tower, "product", lambda: product):
        code = original_kernel(bits)
    prep = " ".join(f"prepare(add(challenges,{160*i}),add(tab,{stride*i}))" for i in range(3))
    changes = [
        ("src := base", prep + " src := base"),
        ("prod(add(src,480),challenges,tmp)", "prod(add(src,480),tab,tmp)"),
        ("prod(add(src,640),add(challenges,160)", f"prod(add(src,640),add(tab,{stride})"),
        ("prod(add(src,800),add(challenges,320)", f"prod(add(src,800),add(tab,{2*stride})"),
    ]
    for before, after in changes:
        assert code.count(before) == 1, before
        code = code.replace(before, after)
    return code


original_kernel = tower.kernel

if __name__ == "__main__":
    for product in (tower.product, toom):
        print(product.__name__, product().count("mulmod("), "MULMODs per product", flush=True)
        with patch.object(tower, "product", product):
            tower.benchmark(6)
    for label, code, stride in [("Pairs", pairs(), 480), ("Toom", toom(True), 288)]:
        print(label, "with one challenge transform per round", flush=True)
        with patch.object(tower, "kernel", lambda bits: hoisted_kernel(bits, code, stride)):
            tower.benchmark(6)
