"""Host test for a single binary Keccak and AND trace. No Plonky3 proof.

Pass the compiled member_witness.rs deterministic test generator via
--fixture. No wallet or user secrets are read. --p3 checks the two
source constants in a read-only Plonky3 checkout.
"""
import argparse
import re
import struct
import subprocess
from pathlib import Path

from member_cut import MASK, read
from row_program import RC, RHO
from row_proposal import dense_round

HEIGHT, WIDTH = 2048, 1609
ROUND_BITS = [0, 1, 3, 7, 15, 31, 63]


def check_constants(p3):
    text = (p3 / "keccak-air/src/constants.rs").read_text()
    table = text.split("const R:")[1].split("= [")[1].split("];")[0]
    rot = list(map(int, re.findall(r"\d+", table)))
    assert [rot[5*x + y] for y in range(5) for x in range(5)] == RHO
    table = text.split("const RC:")[1].split("= [")[1].split("];")[0]
    assert [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", table)] == RC


def evaluate(words, side):
    v, terms = side
    for i, tag, n in terms:
        x = words[i]
        if tag == 0:
            term = x
        elif tag == 1:
            term = (x << n) & MASK
        elif tag == 2:
            term = x >> n
        elif tag == 3:
            term = MASK if x >> 63 else 0
        else:
            assert tag == 5
            term = (x >> n) | ((x << (64-n)) & MASK)
        v ^= term
    return v


class Layout:
    def __init__(self):
        self.ports, rows = read()
        self.nonlinear, self.linear = [], []
        for row in rows:
            a, b, _ = row
            (self.nonlinear if a[1] and b[1] else self.linear).append(row)
        self.starts, self.schedule = [], []
        for p in self.ports:
            first = 24 - 6*(len(p)-1)
            self.starts.append(len(self.schedule))
            self.schedule.extend((1, 0, rc) for rc in RC[first:])
            self.schedule.append((0, 0, 0))
        self.logic = len(self.schedule)
        self.schedule.extend([(0, 1, 0)]*len(self.nonlinear))
        self.base = len(self.schedule)
        self.used = self.base + (860+24)//25
        self.schedule.extend([(0, 0, 0)]*(HEIGHT-self.base))
        assert set(k for rc in RC for k in range(64) if rc >> k & 1) == set(ROUND_BITS)
        assert self.used == 1824 and len(self.schedule) == HEIGHT
        # Allocate each original word once. The only repeated references
        # are 344 zero-capacity words and 40 two-block capacity copies.
        address = {i: (self.base+i//25, i%25) for i in range(860)}
        self.copies = []
        for p, start in zip(self.ports, self.starts, strict=True):
            for block, state in enumerate(p):
                for lane, i in enumerate(state):
                    here = (start + 6*block, lane)
                    if i in address:
                        self.copies.append((address[i], here))
                    else:
                        address[i] = here
        self.address = [address[i] for i in range(6176)]
        assert len(set(self.address)) == 6176 and len(self.copies) == 384
        assert sum(src == self.address[859] for src, _ in self.copies) == 344
        # The verifier must enforce this many affine output coordinates.
        self.affine = 64*(len(self.copies)+44+1+len(self.linear)+3*len(self.nonlinear))
        print(f"hash rows={self.logic} AND rows={len(self.nonlinear)} linear rows={len(self.linear)}"
              f" used={self.used} spare={HEIGHT-self.used} packed B={WIDTH*HEIGHT//8}"
              f" affine bits={self.affine} schedule bits={HEIGHT*9}")

    def build(self, words):
        trace = [[0]*25 for _ in range(HEIGHT)]
        for addr, x in zip(self.address, words, strict=True):
            trace[addr[0]][addr[1]] = x
        for p, start in zip(self.ports, self.starts, strict=True):
            trace[start] = [words[j] for j in p[0]]
            for i in range(start, start+6*(len(p)-1)):
                after = dense_round(trace[i], self.schedule[i][2])
                if (i+1-start) % 6 == 0:
                    assert trace[i+1] == after
                trace[i+1] = after
        for i, row in enumerate(self.nonlinear, self.logic):
            trace[i][:3] = [evaluate(words, side) for side in row]
        return trace

    def local(self, trace):
        # Word-parallel Boolean evaluation of the 1600 cubic constraints.
        for i, (round_on, mul_on, rc) in enumerate(self.schedule):
            if round_on and dense_round(trace[i], rc) != trace[i+1]:
                return False
            if mul_on:
                a, b, c = trace[i][:3]
                if a & b != c:
                    return False
        return True

    def affine_ok(self, trace, public):
        words = [trace[i][j] for i, j in self.address]
        if words[:44] != list(public) or words[859] != 0:
            return False
        for (i, j), (k, l) in self.copies:
            if trace[i][j] != trace[k][l]:
                return False
        for a, b, c in self.linear:
            if evaluate(words, a) & evaluate(words, b) != evaluate(words, c):
                return False
        for i, row in enumerate(self.nonlinear, self.logic):
            if trace[i][:3] != [evaluate(words, side) for side in row]:
                return False
        return True

    def test(self, words):
        trace = self.build(words)
        public = list(words[:44])
        assert self.local(trace) and self.affine_ok(trace, public)
        # Alter each public word independently while keeping the hash
        # trace. This includes recipient and memo, not used by Keccak.
        for k in range(44):
            public[k] ^= 1
            assert not self.affine_ok(trace, public)
            public[k] ^= 1
        # Change the input of one short hash or the capacity in a second
        # absorb. Recompute all its rounds. Local constraints still pass.
        for index, lane in [(42, 0), (1, 17)]:
            altered = [row.copy() for row in trace]
            start = self.starts[index]
            altered[start][lane] ^= 1
            for i in range(start, start+6*(len(self.ports[index])-1)):
                altered[i+1] = dense_round(altered[i], self.schedule[i][2])
            assert self.local(altered) and not self.affine_ok(altered, public)
        altered = [row.copy() for row in trace]
        altered[self.logic][2] ^= 1
        assert not self.local(altered)
        altered[1][0] ^= 1
        altered[self.logic][2] ^= 1
        assert not self.local(altered)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--p3", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("checks require assertions")
    if args.p3:
        check_constants(args.p3)
    plan = Layout()
    if args.fixture:
        raw = subprocess.check_output([args.fixture.resolve()])
        assert len(raw) == 3*6176*8
        for w in struct.iter_unpack("<6176Q", raw):
            plan.test(w)
        print("3 synthetic native witnesses, 144 negative controls passed")
