"""Compile the direct Boolean Pool5 payment relation from public gate data.

The static DRGBOOL1 encoding stores the round constants, rotations, map
from 6,176 native words to grid addresses, 384 aliases and 2,195 ordinary
word equations. Rust expands the repeated 25-lane Keccak template and 45
statement/zero equations, so there are no prover-selected gate flags.

From the repository root run with a warm row-lab wire rlib and a new output
directory. A test-only member_witness.rs binary produces three deterministic
examples. --fixture can be omitted to emit just the fixed plan.

    DSIG_THREADS=2 rustc --edition=2024 -C codegen-units=1 -L dependency=target/debug/deps \
      --extern dreggference_wire="$lib" dreggference/scripts/member_witness.rs -o "$tmp/member"
    python3 -B dreggference/scripts/p3_native_trace.py --out "$tmp" --fixture "$tmp/member"
    rustc --edition=2024 --test -O -C codegen-units=1 dreggference/scripts/p3_native_trace.rs -o "$tmp/test"
    P3_NATIVE_FIXTURES="$tmp" "$tmp/test" --ignored --test-threads 1

No prior proof, key or verifier is executed. The optional witness generator
is the deterministic member_witness.rs testing executable. Never publish the
test trace files or use this fixture driver to transport real note data.
"""

import argparse
import struct
import subprocess
from pathlib import Path

from member_cut import MASK, read
from p3_payment_shape import evaluate
from row_program import RC, RHO
from row_proposal import dense_round

MAGIC = b"DRGBOOL1"
START = 49152
COPY = 53248
PUBLIC = 53760
ZERO = 859
GATES = 1 << 16
WITNESS = 1 << 17
CASES = ("transfer", "partial", "withdraw")


# Keep the final 16 words of each of the three complete 256-word
# ordinary blocks available as mask coordinates. Preserve all public
# words at their original addresses, and the constrained zero at 859.
HOLES = tuple(i for i in range(768) if i % 256 >= 240)
RELOCATED = dict(zip(HOLES, range(860, 908), strict=True))


def first(p):
    return 0 if p < 42 else 12


def linear(lanes):
    def rot(x, amount):
        return ((x << amount) & MASK) ^ (x >> (64 - amount))

    c = [
        lanes[x] ^ lanes[5 + x] ^ lanes[10 + x] ^ lanes[15 + x] ^ lanes[20 + x]
        for x in range(5)
    ]
    d = [c[x - 1] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
    return [
        rot(lanes[j] ^ d[j % 5], RHO[j])
        for y in range(5)
        for x in range(5)
        for j in [(x + 3 * y) % 5 + 5 * x]
    ]


class Plan:
    def __init__(self):
        ports, rows = read()
        address = {i: START + RELOCATED.get(i, i) for i in range(ZERO + 1)}
        self.copies = []
        for p, checkpoints in enumerate(ports):
            for k, state in enumerate(checkpoints):
                for j, i in enumerate(state):
                    here = 1024 * p + 32 * (first(p) + 6 * k) + j
                    if i in address:
                        self.copies.append((here, address[i]))
                    else:
                        address[i] = here
        self.address = [address[i] for i in range(6176)]
        assert len(set(self.address)) == 6176
        assert self.address[:44] == list(range(START, START + 44))
        assert self.address[ZERO] == START + ZERO
        assert set(self.address).isdisjoint(START + i for i in HOLES)
        assert len(self.copies) == 384
        assert sum(i == START + ZERO for _, i in self.copies) == 344

        def remap(side):
            const, terms = side
            return const, tuple((address[i], tag, arg) for i, tag, arg in terms)

        self.words = [tuple(map(remap, row)) for row in rows]
        assert (
            len(self.words) == 2195
            and sum(len(t) for row in self.words for _, t in row) == 5397
        )

    def encode(self):
        data = bytearray(MAGIC)
        data.extend(struct.pack("<24Q", *RC))
        data.extend(bytes(RHO))
        data.extend(struct.pack("<6176H", *self.address))
        for here, source in self.copies:
            data.extend(struct.pack("<HH", here, source))
        for triple in self.words:
            for constant, terms in triple:
                data.extend(struct.pack("<QB", constant, len(terms)))
                for word, tag, arg in terms:
                    data.extend(struct.pack("<HBB", word, tag, arg))
        return bytes(data)

    def build(self, words):
        assert len(words) == 6176
        trace = [0] * WITNESS
        for at, x in zip(self.address, words, strict=True):
            trace[at] = x
        for here, source in self.copies:
            trace[here] = trace[source]
        for p in range(48):
            for t in range(first(p), 24):
                pos = p * 1024 + t * 32
                state = dense_round(trace[pos : pos + 25], RC[t])
                if (t + 1) % 6 == 0:
                    assert trace[pos + 32 : pos + 57] == state
                trace[pos + 32 : pos + 57] = state
        return trace

    def gates(self, trace, public):
        assert len(trace) == WITNESS and len(public) == 44
        gates = [(0, 0, 0)] * GATES
        for p in range(48):
            for t in range(first(p), 24):
                pos = 1024 * p + 32 * t
                b = linear(trace[pos : pos + 25])
                for j in range(25):
                    u = 5 * (j // 5) + (j + 1) % 5
                    v = 5 * (j // 5) + (j + 2) % 5
                    c = trace[pos + 32 + j] ^ b[j] ^ (RC[t] if j == 0 else 0)
                    gates[pos + j] = MASK ^ b[u], b[v], c
        for i, sides in enumerate(self.words):
            gates[START + i] = tuple(evaluate(trace, side) for side in sides)
        for i, (here, source) in enumerate(self.copies):
            gates[COPY + i] = MASK, trace[here], trace[source]
        for i, value in enumerate(public):
            gates[PUBLIC + i] = MASK, trace[START + i], value
        gates[PUBLIC + 44] = MASK, trace[START + ZERO], 0
        return gates


def write(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError(path)
    else:
        with path.open("xb") as f:
            f.write(data)


def samples(plan, exe, out):
    raw = subprocess.check_output([exe.resolve()])
    for name, w in zip(CASES, struct.iter_unpack("<6176Q", raw), strict=True):
        trace = plan.build(w)
        gates = plan.gates(trace, w[:44])
        assert all((x & y) == z for x, y, z in gates)
        root = out / name
        root.mkdir(mode=0o700, exist_ok=True)
        write(root / "words.bin", struct.pack("<6176Q", *w))
        write(root / "public.bin", struct.pack("<44Q", *w[:44]))
        write(root / "trace.bin", struct.pack(f"<{WITNESS}Q", *trace))
        write(root / "gates.bin", b"".join(struct.pack("<3Q", *g) for g in gates))
        for i, k in enumerate("abc"):
            write(root / f"{k}.bin", struct.pack(f"<{GATES}Q", *(g[i] for g in gates)))
        # Every private derivation or linked capacity can be changed
        # consistently with every local hash equation. The remaining
        # constraints must distinguish these from an authorized spend.
        linked = {j // 1024 for j, source in plan.copies if source < START}
        assert linked == {1, 19, 37, 39, 41}
        for p in sorted(linked | set(range(42, 48))):
            altered = trace.copy()
            altered[1024 * p + 32 * first(p) + (17 if p < 42 else 0)] ^= 1
            for t in range(first(p), 24):
                j = 1024 * p + 32 * t
                altered[j + 32 : j + 57] = dense_round(altered[j : j + 25], RC[t])
            bad = [
                i
                for i, (x, y, z) in enumerate(plan.gates(altered, w[:44]))
                if (x & y) != z
            ]
            assert bad and min(bad) >= START
            if p in linked:
                assert any(COPY <= i < COPY + 384 for i in bad)
        print(
            name,
            "direct witness and gates matched; 11 unrelated hash traces refused",
            flush=True,
        )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--fixture", type=Path)
    args = ap.parse_args()
    if not __debug__:
        ap.error("require Python assertions")
    plan = Plan()
    args.out.mkdir(mode=0o700, parents=True, exist_ok=True)
    write(args.out / "plan.bin", plan.encode())
    print("static bytes", len(plan.encode()))
    if args.fixture:
        samples(plan, args.fixture, args.out)
