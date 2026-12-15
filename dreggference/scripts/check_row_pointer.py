"""Check optimized pointer/link weights and the complete JSP2 bank against browser exports."""
import argparse
from pathlib import Path
from operator import xor
from functools import reduce
from random import Random

from row_accumulate import Map
import row_pointer_opt as opt
import row_program as ir
from row_word import eq, mul


def dense(ch, top):
    """Enumerate all 9,000 physical lane lookups, no shifts or grouped selectors."""
    ports = opt.read_ports(ir.ROOT)
    address = eq(ch[228:241])
    beta, weight, pad = ch[221], 0, 0
    for start, pt in [(0, ch[210:221]+ch[190:196]), (1, top[:17])]:
        port, lane = eq(pt[11:]), eq(pt[6:11])
        bits = eq(pt[:6])
        scale = 1
        for a, b in zip(pt[:6], ch[222:228], strict=True):
            scale = mul(scale, 1^a^b)
        for s, padding in enumerate(ir.padding()):
            active = 42 if s < 2 else 48
            total = 0
            for p in range(active):
                row = ports[p][s+start-(2 if p >= 42 else 0)]
                dot = reduce(xor, (mul(lane[i], address[w]) for i, w in enumerate(row)), 0)
                total ^= mul(port[p], dot)
            weight = mul(weight, beta)^mul(scale, total)
            if start == 1:
                z = 0
                for i, word in enumerate(padding):
                    mass = reduce(xor, (w for k, w in enumerate(bits) if word >> k & 1), 0)
                    z ^= mul(lane[i], mass)
                pad = mul(pad, beta)^mul(reduce(xor, port[active:]), z)
    return weight, pad


def compare(model, inputs):
    code = model.slice(model.maps[18:20])
    vals = dict(enumerate(inputs))
    for dst, kind, a, b in code:
        vals[dst] = mul(vals[a], vals[b]) if kind else vals[a]^vals[b]
    actual = tuple(vals[i] for i in model.maps[18:20])
    expected = dense([vals[v] for v in ir.ch], [vals[v] for v in ir.top])
    assert actual == expected


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('exports', nargs='*', type=Path)
    args = cli.parse_args()
    ir.pointer = lambda: opt.pointer(ir)
    model = Map.payment()
    code = model.slice(model.outputs)
    n = sum(kind for _, kind, _, _ in code)
    print('Live bank products', n, 'XORs', len(code)-n, 'map degree', model.degree)
    assert model.degree == 45
    rng = Random(0x9876)
    # Dense fixtures include the continued capacity, the first short
    # port, the last active one, and a fully padded output.
    for p in (1, 41, 42, 47, 63, None):
        v = [0, *ir.CONSTANTS]+[rng.getrandbits(320) for i in model.inputs[6:]]
        if p is not None:
            for i in range(6):
                v[ir.ch[190+i]] = v[ir.top[11+i]] = (p >> i) & 1
            if p == 1:
                v[ir.ch[221]] = 0
            if p == 42:
                v[ir.ch[221]] = 1
        compare(model, v)
    print('Dense pointer and padding matched on six inputs')
    for root in args.exports:
        ir.check(root, model.outputs)
