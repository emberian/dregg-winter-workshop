"""Census of compiled fixed-point routes. Run with Python 3, no dependencies."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from struct import calcsize, unpack_from

BOOK = (Path(__file__).resolve().parents[2] /
        "panzk/crates/panzk-zkvm/artifacts/sem_vm/fixed_point_semvm_verifier.sembook")


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def get(self, fmt):
        fields = unpack_from("<" + fmt, self.data, self.pos)
        self.pos += calcsize("<" + fmt)
        return fields

    def byte(self):
        return self.get("B")[0]

    def n(self):
        return self.get("I")[0]

    def vec(self):
        return self.get(f"{self.n()}I")

    def blob(self):
        return self.get(f"{self.n()}s")[0]

    def done(self):
        assert self.pos == len(self.data), "unexpected trailing bytes"


def constants(wprg, active):
    """Conservative forward propagation on WPRG v1 rows A & B = C."""
    r = Reader(wprg)
    magic, version, _, _, _, _, rows, muls, terms = r.get("4s8I")
    assert (magic, version) == (b"WPRG", 1)
    n = 3 * rows + 4 * muls
    cs = r.get(f"{n}Q")
    offsets = r.get(f"{n+1}I")
    ts = [r.get("IBB") for _ in range(terms)]
    r.done()
    mask = (1 << 64) - 1
    known = {active: mask}

    def reduce_lin(i):
        v, rest = cs[i], []
        for w, op, shift in ts[offsets[i]:offsets[i+1]]:
            if w not in known or op > 2:
                rest.append((w, op, shift))
            else:
                x = known[w]
                v ^= (x, (x << shift) & mask, x >> shift)[op]
        return v, rest

    while True:
        prev = len(known)
        for i in range(0, 3 * rows, 3):
            a, sa = reduce_lin(i)
            b, sb = reduce_lin(i + 1)
            # add64Row has an implicit result word. All self-dependencies
            # other than C's unshifted result are strictly left-shifted.
            if len(sa) == 1 and sa == sb and sa[0][1:] == (1, 1):
                c, sc = reduce_lin(i + 2)
                word = sa[0][0]
                if sorted(sc) == [(word, 0, 0), (word, 1, 1)]:
                    value = 0
                    for _ in range(64):
                        sh = (value << 1) & mask
                        value = c ^ sh ^ ((a ^ sh) & (b ^ sh))
                    known[word] = value
                    continue
            if not sa and not sb:
                ab = a & b
            elif (a == 0 and not sa) or (b == 0 and not sb):
                ab = 0
            else:
                continue
            c, sc = reduce_lin(i + 2)
            if not sc:
                assert c == ab
            elif len(sc) == 1 and sc[0][1] == 0:
                known[sc[0][0]] = c ^ ab
        if len(known) == prev:
            return known


def decode(data):
    r = Reader(data)
    assert r.get("4sI") == (b"SVB6", 6)
    assert r.blob() == b"fixed_point_semvm_verifier"
    assert r.get("BB") == (1, 1)
    regs = []
    for idx in range(r.n()):
        assert r.get("Q")[0] == idx
        name = r.blob().decode()
        r.get("Q")  # cost
        wprg, record = r.blob(), r.vec()
        const = constants(wprg, record[0])
        calls, reads, effects = [], [], Counter()
        for _ in range(r.n()):
            tag = r.byte()
            if tag == 0:
                words, carry, kind = r.get("8I"), r.vec(), r.byte()
                en, dst = words[:2]
                if kind == 2:
                    assert r.n() == const[dst]
                calls.append((kind, const.get(dst), len(words + carry)))
            elif tag == 1:
                en, addr, _, _ = r.get("4I")
                reads.append(const.get(addr))
            elif tag == 2:
                r.get("2I")
                count = r.n()
                effects["alloc"] += count
                r.get(f"{3*count}I")
            elif tag == 3:
                r.n(), r.vec(), r.vec()
                effects["hash"] += 1
            elif tag == 4:
                r.get("4I")
            elif tag == 5:
                r.get("2I")
            elif tag == 6:
                inputs, outputs = r.vec(), r.vec()
                effects[len(inputs), len(outputs)] += 1
            else:
                raise ValueError(f"new effect {tag} in {name}, revisit route census")
        ports = {}
        for group in ("exec", "adjacent", "static", "arena", "hash", "aligned"):
            ports[group] = []
            for _ in range(r.n()):
                r.n()
                if r.byte():
                    r.n()
                ports[group].append(len(r.vec()))
        r.n(), r.blob()  # field block
        for kind, group in enumerate(("exec", "adjacent", "static")):
            assert sorted(ports[group]) == sorted(w for k, _, w in calls if k == kind)
        assert len(ports["arena"]) == len(reads) + effects["alloc"]
        assert len(ports["hash"]) == effects["hash"]
        assert len(ports["aligned"]) == effects[8, 4] + effects[25, 25]
        regs.append((name, len(record), calls, reads, effects))
    r.done()
    return regs


def main():
    data = BOOK.read_bytes()
    print(BOOK.name, len(data), "bytes", sha256(data).hexdigest())
    regs = decode(data)
    totals, widths, incoming = Counter(), Counter(), Counter()
    print("id name                           literal other alloc hash perm   calls (target:width, + adjacent, @ row0)")
    for i, (name, _, calls, reads, effects) in enumerate(regs):
        labels = []
        for kind, dst, width in calls:
            if dst is not None:
                assert regs[dst][1] == width
            if kind == 0:
                widths[width] += 1
                incoming[dst] += 1
            totals[("pointer", "adjacent", "row0")[kind]] += 1
            labels.append(f"{('', '+', '@')[kind]}{dst}:{width}")
        lit = sum(a is not None for a in reads)
        counts = dict(literal=lit, other=len(reads)-lit, alloc=effects["alloc"],
                      hash=effects[8, 4], perm=effects[25, 25], pointer_hash=effects["hash"])
        totals.update(counts)
        print(f"{i:2} {name:30} {lit:5} {len(reads)-lit:5} {counts['alloc']:5}"
              f" {counts['hash']:4} {counts['perm']:4}   {' '.join(labels)}")
        if lit:
            print("  literal cell indices:", sorted(a for a in reads if a is not None))
    # A call can bind row 0 if no earlier entry call can reach that
    # callee. Later calls may still use pointer links to other rows.
    # Include every declared edge because an enable can depend on the witness.
    def reachable(start):
        seen, pending = set(), [start]
        while pending:
            r = pending.pop()
            if r is None:
                return set(range(len(regs)))
            if r not in seen:
                seen.add(r)
                pending.extend(dst for _, dst, _ in regs[r][2])
        return seen

    heads, earlier = {}, set()
    for kind, dst, width in regs[0][2]:
        if kind == 0 and dst is not None and dst not in earlier:
            heads[dst] = width
        earlier.update(reachable(dst))
    assert None not in incoming, "recheck reachability for unresolved callees"
    assert all(k != 1 or dst == i for i, reg in enumerate(regs) for k, dst, _ in reg[2])
    print("Entry row-0 candidates (destination:width)", heads)
    print("Remaining wide pointer widths", sorted(set(widths - Counter(heads.values())) - {8}))
    print("Totals", dict(totals))
    print("Pointer widths", dict(sorted(widths.items())))
    print("Incoming pointer sites by destination", dict(incoming))


if __name__ == "__main__":
    main()
