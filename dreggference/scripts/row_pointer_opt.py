"""Exact pointer weights for the existing JSP2 Quarter join-split circuit.

The segment pairing follows dsig-solana-wire/src/row_bank/pointer.rs.
Here the EVM also groups address and port prefixes, factors correlation
into eight-lane blocks, and shares padding XORs across all four states.
All plans use fixed public data. None depend on the transcript values.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import gzip
import struct


def read_ports(root):
    path = root/'dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_evm_d16_q.jsp.gz'
    raw = gzip.decompress(path.read_bytes())
    assert raw[:4] == b'JSP2'
    ports, offset = [], 4
    for p in range(48):
        port = []
        for state in range(5 if p < 42 else 3):
            words = struct.unpack_from('<25I', raw, offset)
            offset += 100
            count = 25 if state else 17
            assert words[:count] == tuple(range(words[0], words[0]+count))
            port.append(words)
        ports.append(port)
    return ports


@lru_cache(maxsize=1)
def mask_plan(masks):
    """Greedily extract a shared pair of XOR operands until none repeat."""
    rows = [{i for i in range(64) if mask >> i & 1} for mask in masks]
    counts = Counter(pair for row in rows for pair in combinations(sorted(row), 2))
    ops = []
    while (best := max(counts.values())) > 1:
        a, b = min(pair for pair, n in counts.items() if n == best)
        new = len(ops)+64
        counts[a, b] = 0
        for row in rows:
            if a in row and b in row:
                row.remove(a)
                row.remove(b)
                for i in row:
                    counts[min(i, a), max(i, a)] -= 1
                    counts[min(i, b), max(i, b)] -= 1
                    counts[i, new] += 1
                row.add(new)
        ops.append((a, b))
    return ops, [sorted(row) for row in rows]


def pad_words(ir, point):
    ops, rows = mask_plan(tuple(mask for state in ir.padding() for mask in state))
    basis = ir.eq(point)
    for a, b in ops:
        basis.append(basis[a] ^ basis[b])
    return [ir.total(basis[i] for i in row) for row in rows]


def shifts(ir, x, r, lengths):
    """Return mass at address minus lane = d, with index 32+d.

    For N in {17,25}, [0,N-1) consists of complete eight-lane blocks.
    Compute their low difference histogram once. Convolve against each
    upper histogram with stride eight, then add the singleton lane N-1.
    """
    diff = {0: ir.one}
    for k in range(3):
        half = 1 << k
        both = r[k]*x[k]
        nxt = defaultdict(lambda: ir.zero)
        for d, value in diff.items():
            lo = value*(r[k]^both)
            hi = value*(x[k]^both)
            nxt[d-half] ^= lo
            nxt[d] ^= value^lo^hi
            nxt[d+half] ^= hi
        diff = nxt

    high_x, high_r = ir.eq(x[3:]), ir.eq(r[3:])
    words = ir.eq(x)
    tables = {}
    for length in lengths:
        assert length in (17, 25)
        table = [ir.zero]*64
        upper = defaultdict(lambda: ir.zero)
        for i, u in enumerate(high_x):
            for j, v in enumerate(high_r[:length//8]):
                upper[i-j] ^= u*v
        for s, b in upper.items():
            for t, v in diff.items():
                table[32+8*s+t] ^= b*v
        last = length-1
        singleton = ir.prod(z if last >> j & 1 else ir.one^z for j, z in enumerate(r))
        for i, v in enumerate(words):
            table[32+i-last] ^= v*singleton
        tables[length] = table
    return tables


def pointer(ir):
    ch, top = ir.ch, ir.top
    ports = read_ports(ir.ROOT)
    beta = ch[221]
    beta2 = beta*beta
    # The low 5 bits go into shifts, then a middle 5-bit table. Delay
    # the 3 high bits and the upper 2 port bits until after grouping.
    high = ir.eq(ch[233:238])
    outer = ir.eq(ch[238:241])
    weight = pad = ir.zero
    for is_input in (True, False):
        point = ch[210:221]+ch[190:196] if is_input else top[:17]
        port = ir.eq(point[11:15])
        block = ir.eq(point[15:17])
        bits = ir.match(point[:6], ch[222:228])

        def sum_ports(indices):
            return ir.total(w*ir.total(port[i%16] for i in indices if i//16 == b)
                            for b, w in enumerate(block))

        if not is_input:
            lane = ir.eq(point[6:11])
            words = pad_words(ir, point[:6])
            for segment in range(4):
                missing = ir.one^sum_ports(range(42 if segment < 2 else 48))
                z = ir.total(lane[i]*words[25*segment+i] for i in range(25))
                pad = pad*beta^missing*z

        runs = shifts(ir, ch[228:233], point[6:11], [17, 25] if is_input else [25])

        def run(length, base):
            # Supply coefficients of high addresses h and h+1, before
            # multiplying by the address selectors. The second is a carry.
            h, s = divmod(base, 32)
            table = runs[length]
            return {h: table[32+s], h+1: table[s]}

        pairs = []
        for first in (int(not is_input), 1+int(not is_input)):
            # Long ports contribute beta² * segment j + segment (j+2).
            # Short ports have only segments 2 and 3, stored at 0 and 1.
            groups = defaultdict(list)
            for p, states in enumerate(ports):
                coeff = run(17 if first == 0 else 25, states[first][0])
                if p < 42:
                    coeff = {k: b*beta2 for k, b in coeff.items()}
                    for h, b in run(25, states[first+2][0]).items():
                        coeff[h] = coeff.get(h, ir.zero)^b
                for d in sorted({h//32 for h in coeff}):
                    local = ir.total(high[h%32]*v for h, v in coeff.items() if h//32 == d)
                    groups[p//16, d].append(port[p%16]*local)
            terms = [block[c]*outer[d]*ir.total(values) for (c, d), values in groups.items()]
            if first == 0:
                # Each initial capacity uses the zero word at 859, except
                # five continued sponges that read eight consecutive words.
                zero = ir.prod(x if 859 >> i & 1 else ir.one^x for i, x in enumerate(ch[228:241]))
                cap = zero*ir.total(ir.eq(point[6:11])[17:25])
                for lo, hi, scale in [(0, 42, beta2), (42, 48, ir.one)]:
                    carried, zeros = [], []
                    for p in range(lo, hi):
                        tail = ports[p][0][17:]
                        if tail == (859,)*8:
                            zeros.append(p)
                        else:
                            assert tail == tuple(range(tail[0], tail[0]+8))
                            base = tail[0]-17
                            upper, lower = run(25, base), run(17, base)
                            adjust = ir.total(high[h%32]*outer[h//32]*(upper[h]^lower[h])
                                              for h in upper)
                            carried.append(port[p%16]*block[p//16]*adjust)
                    terms.append(scale*(ir.total(carried)^sum_ports(zeros)*cap))
            pairs.append(ir.total(terms))
        weight = weight*(beta2*beta2)^bits*(pairs[0]*beta^pairs[1])
    return weight, pad
