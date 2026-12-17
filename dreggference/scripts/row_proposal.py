"""Reproducible checks of proposed payment designs. No proof or vault authority.

Run with python3 -B dreggference/scripts/row_proposal.py [row-fixture-dir ...].
The optional browser fixtures turn on transcript and opening controls.
"""
from itertools import product
from math import ceil, log2
from pathlib import Path
from random import Random
import struct
import sys

import row_program as ir
from row_accumulate import Map
from row_ports import port_runs


def pack(xs, radix):
    return sum(x * radix**i for i, x in enumerate(xs))


def tables():
    column, lane, chi, iota = {}, {}, {}, {}
    for ds in product(range(6), repeat=4):
        v = pack([d % 2 for d in ds], 6)
        column[pack(ds, 6)] = (v, v % 216 * 6, v // 216)
    for ds in product(range(4), repeat=4):
        for shift in range(4):
            v = pack([d % 2 for d in ds], 5) * 5**shift
            lane[pack(ds, 6), shift] = (v % 625, v // 625)
    for ds in product(range(5), repeat=4):
        chi[pack(ds, 5)] = pack([int(d in (2, 3)) for d in ds], 6)
    for a, mask in product(range(16), repeat=2):
        iota[nibble(a), mask] = nibble(a ^ mask)
    # Check all five-digit boolean inputs to the proposed chi identity too.
    for a, b, c in product(range(32), repeat=3):
        u = 2*nibble(a, 5, 5) + nibble(31-b, 5, 5) + nibble(c, 5, 5)
        assert sum(int(u // 5**i % 5 in (2, 3)) << i for i in range(5)) == a ^ (~b & c)
    return column, lane, chi, iota


def nibble(a, radix=6, width=4):
    return pack([(a >> i) & 1 for i in range(width)], radix)


def sparse_round(words, rc, lookups):
    column, lane, chi, iota = lookups
    a = [[nibble(w >> (4*z)) for z in range(16)] for w in words]
    col = [[column[sum(row[z] for row in a[x::5])] for z in range(16)] for x in range(5)]
    b = [[0]*16 for _ in a]
    for k, t in enumerate(ir.RHO):
        x, y = k % 5, k // 5
        left, right = col[(x-1) % 5], col[(x+1) % 5]
        target = b[y + 5*((2*x + 3*y) % 5)]
        for z, v in enumerate(a[k]):
            theta = v + left[z][0] + right[z][1] + right[z-1][2]
            lo, hi = lane[theta, t % 4]
            j = (z+t//4) % 16
            target[j] += lo
            target[(j+1) % 16] += hi
    decode = {nibble(i): i for i in range(16)}
    out = []
    for i, row in enumerate(b):
        u, v = [b[i//5*5 + (i+j) % 5] for j in (1, 2)]
        vals = [chi[2*w + 156 - u[z] + v[z]] for z, w in enumerate(row)]
        if i == 0:
            vals = [iota[w, (rc >> (4*z)) & 15] for z, w in enumerate(vals)]
        out.append(pack([decode[w] for w in vals], 16))
    return out


def dense_round(a, rc):
    def rot(v, t):
        return ((v << t) | (v >> (64-t))) & ((1 << 64)-1)
    c = [a[i] ^ a[i+5] ^ a[i+10] ^ a[i+15] ^ a[i+20] for i in range(5)]
    d = [c[x-1] ^ rot(c[(x+1) % 5], 1) for x in range(5)]
    b = [rot(a[i] ^ d[i % 5], ir.RHO[i])
         for y in range(5) for x in range(5) for i in [(x + 3*y) % 5 + 5*x]]
    out = [v ^ (~b[i//5*5 + (i+1) % 5] & b[i//5*5 + (i+2) % 5]) for i, v in enumerate(b)]
    out[0] ^= rc
    return out


def sparse():
    lut = tables()
    rng = Random(20261215)
    rounds = 0
    for i in range(16):
        a = [rng.getrandbits(64) for _ in range(25)]
        if i == 0:
            a = [1] + [0]*15 + [1 << 63] + [0]*8
        for rc in ir.RC[-24 if i < 10 else -12:]:
            b = sparse_round(a, rc, lut)
            a = dense_round(a, rc)
            assert a == b
            rounds += 1
        if i == 0:
            assert struct.pack('<4Q', *a[:4]).hex() == (
                'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470')
    sizes = list(map(len, lut))
    assert rounds == 312 and sum(sizes) == 3201
    print('sparse Keccak rounds, lookup tables, requests, requests/slice:',
          rounds, sizes, rounds*16*(5+25+25+1), 2*(5+25+25+1))
    for r in [4, 10]:
        bits = r/2-log2(1+1/18)
        print('log blowup, q for 105.67, query bits at q17 incl 22 grind, masked LDE MiB:',
              r, ceil((105.67-22)/bits), round(17*bits+22, 2), (4096*2*115*4 << r)/2**20)


def descriptor():
    words = [2, 3, 1, 0, 0, 19, 48]
    for n, first in struct.iter_unpack('>BH', port_runs()):
        words.extend(first + (0 if n & 128 else i) for i in range(n & 127))
    words.extend([5, 6])
    return struct.pack(f'<{len(words)}Q', *words)


def pair(n):
    return 2*(1+n//136)


def fixture(root, model):
    ir.check(root, model.outputs)
    read = lambda name: (root / f'row-{name}.bin').read_bytes()
    bind, trace, tree, proof = map(read, ('bind', 'trace', 'tree', 'proof'))
    frames = []
    while trace:
        n, = struct.unpack_from('<I', trace)
        assert 72 <= n <= len(trace)-4 and trace[4] == 4
        frames.append(trace[4:4+n])
        trace = trace[4+n:]
    assert len(frames) == 264 and len(frames[78]) == 46208
    assert frames[78][72:112] == proof[5592:5632]
    desc = descriptor()
    assert len(desc) == 46056 and frames[78][112:112+len(desc)] == desc
    assert len(bind) == 142312 and bind[-2560:] == proof[23392:25952]
    assert int.from_bytes(bind[1024:1032], 'little') == 2890
    idx = 64
    for slot in range(578):
        start = 1032 + 240*slot
        v = struct.unpack_from('<5Q', bind, start+8)
        assert any(v)
        for j in range(5):
            assert struct.unpack_from('<6Q', bind, start+48*j) == (idx, *v)
            a, b, c, d, e = v
            v = e, a, b ^ e, c, d
            idx += 1
            if not idx % 256:
                idx += 64
    prefix = sum(pair(len(f)) for f in frames)
    # Keep six parameters and the port count, replace the 5748 port
    # words by a 32-byte pinned digest. Keep the post-port fields too.
    smaller = prefix - pair(len(frames[78])) + pair(len(frames[78])-5748*8+32)
    bank = pair(len(bind))+2
    compact = pair(len(bind)-2890*48)+2
    leaves = int.from_bytes(tree[48:80], 'big')
    sib, rem = divmod(len(tree)-80-288*leaves, 48)
    assert not rem and proof[21688:21736] == tree[:48]
    draws = {b'JSPER42\0': 42, b'JSPQR56\0': 56}[proof[:8]]
    suffix = 5*pair(72+80) + pair(72+456*40+8) + 2*(draws//8)
    tree_cost = 4*leaves + 2*(leaves+sib-1)
    print(root.name, 'prefix, bank, tree, suffix, total, compact prefix/bank/total:',
          prefix, bank, tree_cost, suffix, prefix+bank+tree_cost+suffix,
          smaller, compact, smaller+compact+tree_cost+suffix)
    print('payload frames, bytes:', sum(len(f)>72 for f in frames), sum(len(f)-72 for f in frames))
    print('observed leaves, siblings:', leaves, sib)
    hint = lambda cols, width: (cols-leaves)*width + 8*leaves
    holo = 256+34400+leaves*(256+8)+sib*(48+32)+384*40+hint(384, 40)
    print('hypothetical batch bytes with these paths, hint:', holo, hint(384, 40))
    width = 16 if draws == 42 else 32
    # Favorable: even allow 32-byte siblings for the short extension.
    for leaf_bytes in (216, 256):
        tree_bytes = leaves*leaf_bytes + sib*(32 if width == 16 else 48)
        opening = tree_bytes + 144*width + hint(144, width)
        print('binary v2 conditional leaf width, tree, tree+Y+hint, with 571 sends:',
              leaf_bytes, tree_bytes, opening, opening + 571*width)


def main():
    model = Map.payment()
    live = model.slice(model.outputs)
    sizes = [32+len(p) for p in ir.pages(model.outputs)]
    print('linked program page bytes:', sizes, sum(sizes))
    print('live products, XORs:', sum(row[1] for row in live), sum(not row[1] for row in live))
    for name, outputs in [('word', model.maps[:5]), ('keccak', model.maps[5:18]),
                          ('pointer', model.maps[18:20]), ('layout', model.maps[20:])]:
        print(name, 'map products in isolation:', sum(row[1] for row in model.slice(outputs)))
    print('padded quarter GKR instances now and at 39 permutations:',
          *(1 << (n-1).bit_length() for n in (42*4+6*2, 39*4)))
    for width in (2, 4):
        print('extension limbs, words for checkpoints and same mask count, vs capacity:',
              width, 3900+width*578, 32*144)
    print('batch bytes, tight slots, aligned slots:', 32*384*8, 32*384//5, 32*384//8)
    for name in sys.argv[1:]:
        fixture(Path(name), model)
    sparse()


if __name__ == '__main__':
    main()
