"""Exact source and routing control for the public HOL matrix fixture. See the adjacent note."""
from collections import Counter
from hashlib import sha256, shake_256
from pathlib import Path
import argparse
import os
import tempfile
import struct
import sys
from statistics import median
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "dreggference/scripts"))
from p3_panzk import SELECTED, check, ext, mid, mul

RECEIPT = "76659ab727c99f072a77e735a67b0b6b9f9794f4860ce616521e25fcc33f3496"
REGISTRY = "88b9d27b5aa1ab11554b9b30b55921b2705e2d4a5628bec4c54a5fb1bc171650"
BOOK = "3e57492f4fce767f9e4abc26fa72c9a8b18f4dd9b88418f4fa73df823ebb094c"


def inputs(folder):
    receipt = (folder / "pair.fp").read_bytes()
    raw = (folder / "pan-constants.bin").read_bytes()
    assert sha256(receipt).hexdigest() == RECEIPT
    if sha256(raw).hexdigest() != REGISTRY:
        # Current p3_panzk.rs includes an extra u64 for wiring width.
        canonical = bytearray(raw[:48])
        pos = 48
        for _ in range(12):
            n, = struct.unpack_from("<Q", raw, pos+72)
            canonical.extend(raw[pos:pos+64]+raw[pos+72:pos+80+24*n])
            pos += 80+24*n
        assert pos == len(raw)
        raw = bytes(canonical)
    assert sha256(raw).hexdigest() == REGISTRY
    assert receipt[8:56] == raw[:48]
    # The initial registry export lacks the later wiring-width field.
    raw = raw[48:]
    for index in range(12):
        region, r, n = struct.unpack_from("<3Q", raw, 48)
        assert region == index and (n - 1).bit_length() == r
        constants = list(struct.iter_unpack("<3Q", raw[72:72+24*n]))
        key = mid(b"const", raw[:48])
        raw = raw[72+24*n:]
        assert receipt.count(key) == (index != 11)
        if index == 11:
            continue
        start = receipt.index(key)
        width = r + 8
        record = receipt[start:start+56+40*(width+1)]
        assert struct.unpack_from("<Q", record, 48)[0] == 2
        words = [int.from_bytes(record[i:i+40], "little") for i in range(56, len(record), 40)]
        yield region, constants, words[:-1], words[-1], record
    assert not raw


def refs(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def gather(mask, values):
    value = 0
    for i in refs(mask):
        value ^= values[i]
    return value


def pairs(width, axis):
    step = 1 << axis
    for base in range(0, width, 2*step):
        for x in range(base, base+step):
            yield x, x+step


class Circuit:
    """Affine forms are bitsets over one, point coordinates and earlier products."""
    def __init__(self, dimensions):
        self.d = dimensions
        self.gates = []
        self.order = []

    def fold(self, tables, axes, greedy):
        axes = list(axes)
        while axes:
            size = 1 << len(axes)
            def price(axis):
                # A constant term in a derivative costs only an XOR with q.
                diffs = {(t[a] ^ t[b]) & ~1 for t in tables for a,b in pairs(size, axis)}
                if greedy != 2:
                    return len(diffs-{0})
                basis={}
                for diff in diffs:
                    while diff:
                        pos=diff.bit_length()-1
                        if pos not in basis:
                            basis[pos]=diff
                            break
                        diff ^= basis[pos]
                return len(basis)
            axis = min(range(len(axes)), key=price) if greedy else 0
            coordinate = axes.pop(axis)
            self.order.append(coordinate)
            q = 1 << (1+coordinate)
            cache = {0:0}
            basis={}
            def combine(a,b):
                delta = (a ^ b) & ~1
                if greedy == 2 and delta not in cache:
                    value,mask=0,delta
                    while mask:
                        pos=mask.bit_length()-1
                        if pos not in basis:
                            symbol=1 << (1+self.d+len(self.gates))
                            basis[pos]=(mask,symbol)
                            self.gates.append((q,mask))
                        mask ^= basis[pos][0]
                        value ^= basis[pos][1]
                    cache[delta]=value
                if delta not in cache:
                    cache[delta] = 1 << (1 + self.d + len(self.gates))
                    self.gates.append((q, delta))
                return a ^ (q if (a ^ b) & 1 else 0) ^ cache[delta]
            tables = [[combine(t[a], t[b]) for a,b in pairs(size, axis)] for t in tables]
        return [t[0] for t in tables]

    def compile(self, constants, greedy):
        words = sorted({w for row in constants for w in row} | {0})
        columns = [[(w >> bit) & 1 for bit in range(64)] for w in words]
        bits = self.fold(columns, range(6), greedy)
        forms = dict(zip(words, bits, strict=True))
        slots = 1 << (self.d - 8)
        table = [0] * (4 * slots)
        for i,row in enumerate(constants):
            for j,w in enumerate(row):
                table[j*slots+i] = forms[w]
        self.output, = self.fold([table], range(6,self.d), greedy)
        return self

    def emit(self, point):
        values = [1,*point]
        rows = []
        for left,right in self.gates:
            a,b = gather(left, values), gather(right, values)
            c = mul(a,b)
            values.append(c)
            rows.append((a,b,c))
        return rows, gather(self.output, values)

    def wired(self, point, rows, target):
        # Separate linear check. It deliberately never multiplies supplied A and B.
        values = [1,*point]
        for (left,right),(a,b,c) in zip(self.gates,rows,strict=True):
            if (a,b) != (gather(left, values),gather(right, values)):
                return False
            values.append(c)
        return gather(self.output, values) == target

    def layout(self):
        return b''.join(struct.pack(f"<{1+mask.bit_count()}H", mask.bit_count(), *refs(mask))
                        for mask in [x for row in self.gates for x in row]+[self.output])


def products(rows):
    return all(mul(a,b) == c for a,b,c in rows)


def replay(subject, wire, rows):
    # Only consumes encoded files. Regenerate subject and map independently
    # from pinned fixtures before accepting an untrusted transport.
    assert subject[:8] == b"PANHOL02"
    assert sha256(wire).digest() == subject[104:136]
    pos, code, cursor = 424, 0, 0
    n, = struct.unpack_from("<I", subject, pos)
    pos += 4
    assert n == 11
    for expected in range(n):
        region, width, count = struct.unpack_from("<III", subject, pos)
        assert region == expected and width <= 19
        pos += 12+56  # region header, matrix ID and source count
        point = [int.from_bytes(subject[j:j+40],"little") for j in range(pos,pos+40*width,40)]
        pos += 40*width
        values = [1,*point]
        def read_form():
            nonlocal code
            length, = struct.unpack_from("<H",wire,code)
            ids = struct.unpack_from(f"<{length}H",wire,code+2)
            code += 2 + 2*length
            assert tuple(sorted(set(ids))) == ids and all(i < len(values) for i in ids)
            out = 0
            for i in ids:
                out ^= values[i]
            return out
        for _ in range(count):
            a,b = read_form(),read_form()
            assert rows[cursor:cursor+80] == ext(a)+ext(b)
            values.append(int.from_bytes(rows[cursor+80:cursor+120],"little"))
            cursor += 120
        assert ext(read_form()) == subject[pos:pos+40]
        pos += 40
    assert (pos,code,cursor) == (len(subject),len(wire),len(rows))


def publish(destination, files):
    # Build on the destination filesystem. Each writer only publishes a
    # complete nonempty directory. A second invocation never replaces it.
    if os.path.lexists(destination):
        raise FileExistsError(f"export destination already exists: {destination}")
    with tempfile.TemporaryDirectory(dir=destination.parent, prefix=".provenance-") as staging:
        ready = Path(staging) / "export"
        ready.mkdir()
        for name, data in files:
            with (ready / name).open("xb") as stream:
                stream.write(data)
        ready.rename(destination)


def main(folder,export):
    receipt = (folder / "pair.fp").read_bytes()
    packet = bytearray(b"PANHOL01"+bytes.fromhex(RECEIPT)+bytes.fromhex(BOOK)+receipt[:288])
    packet.extend(struct.pack("<I",len(SELECTED)))
    raw = bytearray()
    costs = Counter()
    greedy_xors = 0
    wire,products_out,records = bytearray(),bytearray(),bytearray()
    linear_control = bytearray()
    print("region raw nonunit fixed greedy rank best references wire_bytes output_terms")
    for region,constants,point,target,record in inputs(folder):
        value,trace = check(point,constants)
        assert value == target
        count = len(trace)//120
        nonunit = sum(trace[i:i+40] != ext(1) and trace[i+40:i+80] != ext(1)
                      for i in range(0,len(trace),120))
        if region in SELECTED:
            packet.extend(struct.pack("<III",region,len(point),count)+record)
            raw.extend(trace)
        trials = [Circuit(len(point)).compile(constants,x) for x in (0,1,2)]
        for circuit in trials:
            rows,out = circuit.emit(point)
            assert out == target and circuit.wired(point,rows,target)
        for trial in trials:
            assert all(f for pair in trial.gates for f in pair) and trial.output
        # Charge one XOR for each reference after the first in each form.
        greedy = trials[1]
        greedy_xors += sum(f.bit_count() - 1 for pair in greedy.gates for f in pair)
        greedy_xors += greedy.output.bit_count() - 1
        c = min(trials, key=lambda t: len(t.gates))
        # Check that this program also works on different coordinates.
        fresh = shake_256(b"product-provenance/control/v1" + bytes([region])).digest(40 * len(point))
        another = [int.from_bytes(fresh[k:k+40], "little") for k in range(0, len(fresh), 40)]
        for elsewhere in (another, [0]*len(point), [1]*len(point)):
            assert c.emit(elsewhere)[1] == check(elsewhere, constants)[0]
        rows,out = c.emit(point)
        assert products(rows)
        layout = c.layout()
        refs_count = len(layout)//2 - (2*len(rows)+1)
        assert all(mask for gate in c.gates for mask in gate) and c.output
        wire.extend(layout)
        records.extend(struct.pack("<III",region,len(point),len(rows))+record)
        products_out.extend(b"".join(ext(x) for row in rows for x in row))
        # Swapping which operand fills each port leaves even the product column unchanged.
        changed = [(b,a,z) for a,b,z in rows]
        assert products(changed) and not c.wired(point,changed,target)
        # Recompute a valid table for a different source point.
        bad_point = [point[0]^1,*point[1:]]
        changed,other = c.emit(bad_point)
        assert products(changed) and c.wired(bad_point,changed,other)
        assert not c.wired(point,changed,target)
        assert not c.wired(point,rows,target^1)
        # Conversely, change one product not used directly by the final
        # linear form. Recompute all A and B from those C values. Every wire
        # and the target still match. Only a product check detects the change.
        pivot = next(i for i in range(len(rows))
                     if not c.output >> (1+c.d+i) & 1)
        values = [1,*point]
        invalid = []
        for i, (left,right) in enumerate(c.gates):
            a,b = gather(left,values),gather(right,values)
            z = rows[i][2] ^ (i == pivot)
            values.append(z)
            invalid.append((a,b,z))
        assert c.wired(point,invalid,target) and not products(invalid)
        linear_control.extend(b"".join(ext(x) for row in invalid for x in row))
        counts = dict(raw=count, nonunit=nonunit, fixed=len(trials[0].gates),
                      greedy=len(trials[1].gates), rank=len(trials[2].gates),
                      best=len(rows), references=refs_count, wire_bytes=len(layout),
                      output_terms=c.output.bit_count())
        print(region,*counts.values(),flush=True)
        costs.update(counts)
    assert raw == (folder / "rows.bin").read_bytes()
    assert packet == (folder / "packet.bin").read_bytes()
    subject = (b"PANHOL02"+bytes.fromhex(RECEIPT+BOOK+REGISTRY)+sha256(wire).digest()
               +receipt[:288]+struct.pack("<I",11)+records)
    replay(subject,wire,products_out)
    replay(subject,wire,linear_control)
    # A second table of valid products for a completely different workload.
    def fails(data):
        try:
            replay(subject,wire,data)
        except AssertionError:
            return
        raise AssertionError("unexpected valid wiring")
    fails(bytes(len(products_out)))
    swapped = b''.join(products_out[i+40:i+80]+products_out[i:i+40]+products_out[i+80:i+120]
                       for i in range(0,len(products_out),120))
    fails(swapped)
    elapsed = []
    for _ in range(9):
        start = perf_counter()
        replay(subject,wire,products_out)
        elapsed.append(perf_counter()-start)
    print("Python median serialized wire replay (ms)",round(median(elapsed)*1000,3))
    print("totals",dict(costs))
    print("XORs greedy", greedy_xors, "selected", costs["references"]-2*costs["best"]-11)
    files = (("rows.bin", products_out), ("packet.bin", subject), ("map.bin", wire))
    if export:
        publish(export, files)
    for name, data in files:
        print(name, len(data), sha256(data).hexdigest())



if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    if not __debug__:
        parser.error("enable assertions")
    parser.add_argument('--out', type=Path, help='new directory under an existing parent')
    args = parser.parse_args()
    main(args.folder,args.out)
