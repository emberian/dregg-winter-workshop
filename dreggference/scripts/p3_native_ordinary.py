"""Public MLE of the ordinary Pool5 wiring for direct Plonky3.

The 22 gate coordinates and 23 witness coordinates arrive low bit first.
Each input element is three little-endian GF64 limbs. The two return
words are in the packed Poly192 EVM basis, constant then variable.
The regular Keccak block and all other proof terms are separate.
The circuit is used only to synthesize the static matrix. No earlier proof
or prover output supplies weights. The caller derives the three points
and the 44 public u64 words from its own transcript and statement.

Run directly for random and Boolean tests. Also pass --meta and --public
to compare to the direct wiring prover's 53-element reference vector.
"""

import argparse
import json
import struct
import subprocess
from collections import defaultdict
from functools import lru_cache, reduce
from operator import xor
from pathlib import Path
from unittest.mock import patch

import row_program as ir
from member_cut import MASK, PLAN
from p3_constraints import basis
from p3_fold import arithmetic, mul, pack
from p3_native_trace import COPY, PUBLIC, START, ZERO, Plan
from row_effects import local_osaka, transaction_sender
from row_word_opt import const_map, linear_forms, shifts

SIZE = 46 * 24 + 352


@lru_cache(maxsize=1)
def descriptor():
    p = Plan()
    constants = defaultdict(list)
    matrix = defaultdict(list)
    for i, row in enumerate(p.words):
        for side, (k, terms) in enumerate(row):
            if k:
                constants[side, k].append(i)
            for w, tag, n in terms:
                matrix[side, tag, n].append((i, w))
    for i, (dst, src) in enumerate(p.copies, COPY - START):
        matrix[1, 0, 0].append((i, dst))
        matrix[2, 0, 0].append((i, src))
    for i in range(45):
        matrix[1, 0, 0].append((PUBLIC - START + i, START + (i if i < 44 else ZERO)))
    return constants, matrix


def factor(matrix, a, b):
    # Separate each destination into low (3+3), middle (4+2), then
    # high (7+11) row/word index pairs. Reduce repeated binary
    # incidences in both outer axes before ranking the remaining
    # low-pair matrix for each side and shift.
    terms = defaultdict(list)
    for key, entries in sorted(matrix.items()):
        for i, w in entries:
            h = (i >> a, w >> b)
            m = ((i >> 3) & ((1 << (a - 3)) - 1)) << (b - 3) | (
                (w >> 3) & ((1 << (b - 3)) - 1)
            )
            terms[(h,), (m,)].append((key, (i % 8) * 8 + (w % 8)))
    terms = PLAN["reduce_axis"](PLAN["reduce_axis"](terms))
    pairs = sorted(terms)
    f = defaultdict(list)
    for j, p in enumerate(pairs):
        for key, l in terms[p]:
            f[key].append((l, j))
    rows = [(k, x, y) for k, s in sorted(f.items()) for x, y in PLAN["rank_pairs"](s)]
    return pairs, rows


@lru_cache(maxsize=1)
def compile_map():
    # The shared symbolic builder assigns integer node IDs. Do not leave
    # them in the caller's compiler context once this fixed program exists.
    with patch.multiple(
        ir, create=True, inputs=[], ops=[], memo={}, zero=None, one=None
    ):
        result = _compile_map()
        return len(ir.inputs), tuple(ir.ops), result


def _compile_map(a=7, b=5):
    # The gate word starts at 3*2^14. Its top two bits select this
    # entire block. A witness word is shared by XOR in both halves.
    ir.inputs = list(range(2 + 46 + 44))
    ir.ops = []
    ir.memo = {}
    x = list(map(ir.Node, ir.inputs))
    ir.zero, ir.one = x[:2]
    u, v, gamma, pub = x[2:24], x[24:47], x[47], x[48:]
    r, s = u[6:20], v[6:22]
    constants, matrix = descriptor()
    pairs, rank = factor(matrix, a, b)
    # The final 44 coordinates are known public bit projections in
    # calldata order. The 45th (the zero word) is constant zero.
    bits = ir.eq(u[:6])
    public = pub
    for t in r[:6]:
        if len(public) % 2:
            public.append(ir.zero)
        public = [
            x ^ t * (x ^ y) for x, y in zip(public[::2], public[1::2], strict=True)
        ]
    select = lambda pos, n: ir.prod(
        y if (pos - START) >> j & 1 else ir.one ^ y for j, y in enumerate(r[n:], n)
    )
    fixed = select(COPY, 9) * (ir.one ^ r[7] * r[8])
    fixed ^= select(PUBLIC, 6) * ir.total(bits_i for bits_i in ir.eq(r[:6])[:45])
    fixed ^= select(PUBLIC, 6) * gamma * gamma * public[0]
    hi_r = ir.eq(r[a:])
    c = const_map(constants, u[:6], r, hi_r, a, gamma)
    const = (c ^ fixed) * u[20] * u[21]

    hi_lo = ir.eq(s[b:10])
    hi_hi = ir.eq(s[10:])

    # Compute the high witness selector first to share it across rows.
    def high(i, j):
        return hi_r[i] * (hi_hi[j >> (10 - b)] * hi_lo[j % (1 << (10 - b))])

    low = ir.eq(s[:3] + r[:3])
    mid = ir.eq(s[3:b] + r[3:a])
    upper = [
        ir.total(high(i, j) for i, j in hs) * ir.total(mid[m] for m in ms)
        for hs, ms in pairs
    ]
    x = linear_forms(low, [x for _, x, _ in rank])
    y = linear_forms(upper, [y for _, _, y in rank])
    groups = defaultdict(lambda: ir.zero)
    for (key, _, _), l, h in zip(rank, x, y, strict=True):
        groups[key] ^= l * h
    variables = [ir.zero] * 3
    shift = shifts(matrix, u[:6], v[:6])
    for (side, tag, n), w in groups.items():
        variables[side] ^= shift[tag, n] * w
    lin = (variables[0] ^ gamma * (variables[1] ^ gamma * variables[2])) * u[20] * u[21]
    return bits, const, lin


def program():
    n, source_ops, (bits, const, matrix) = compile_map()
    # Eliminate unused basis directions before serializing the schedule.
    needed = set(bits + [const, matrix])
    keep = []
    for dst, (op, a, b) in reversed(list(enumerate(source_ops, n))):
        if dst in needed:
            needed.update((a, b))
            keep.append((dst, op, a, b))
    rename = {i: i for i in range(n)}
    ops = []
    for dst, op, a, b in reversed(keep):
        rename[dst] = len(rename)
        ops.append((op, rename[a], rename[b]))
    bits = [rename[i] for i in bits]
    const, matrix = rename[const], rename[matrix]
    # Assign one 32-byte packed slot per result. Each 32-bit instruction
    # gives a product flag and two 15-bit slot numbers; the destination
    # is implicit in its position in the stream.
    assert len(ops) + n < 32768
    assert [i for i in bits] == list(range(bits[0], bits[0] + 32)) + list(
        range(bits[32], bits[32] + 32)
    )
    code = b"".join(struct.pack(">I", (op << 31) | (a << 16) | b) for op, a, b in ops)
    assert len(code) + 1 <= 24576
    return code, int(const), int(matrix), list(map(int, bits))


# The fallback memory before the registers contains Solidity's four
# scratch words, the bytes length word and a 256-word basis table.
REG_BASE = 5 + 256


def scheduled(code, n, bits, const, matrix):
    """Topologically group all remaining products and XORs into runs.

    An XOR has even level and a product odd. The level of each instruction
    is the first level of that parity no earlier than either operand.
    Within a level preserve the original program order. An operand may
    therefore read a previous result of its own level. Each run starts with
    a two-byte byte count. Empty levels still get headers.

    The bit equality weights must be available before publicData runs.
    Leave that prefix in place and keep its original tagged instruction ABI.
    """
    cut = max(bits) + 1
    levels = defaultdict(list)
    depth = [0] * cut
    split = (cut - n) * 4
    for i, (x, y) in enumerate(struct.iter_unpack(">HH", code[split:]), cut):
        op, x = x >> 15, x & 32767
        d = max(depth[x], depth[y])
        if d % 2 != op:
            d += 1
        depth.append(d)
        levels[d].append((i, x, y))

    tape = bytearray(code[:split])
    loc = {i: i for i in range(cut)}
    for d in range(max(levels) + 1):
        tape.extend(struct.pack(">H", 4 * len(levels[d])))
        for i, x, y in levels[d]:
            # Pre-add the register base, so the evaluator extracts an
            # absolute memory address directly from each instruction.
            tape.extend(struct.pack(">HH", REG_BASE + loc[x], REG_BASE + loc[y]))
            loc[i] = len(loc)
    assert len(loc) == n + len(code) // 4 and len(loc) + REG_BASE < 32768
    assert len(tape) + 1 <= 24576
    return bytes(tape), loc[const], loc[matrix]


def grouped_loop():
    """Unroll sixteen steps of a single opcode before updating cursors."""
    width = 16

    def run(op):
        def step(i):
            return f"""
                {{
                    let ins:=mload(add(start,{i * 4}))
                    let x:=mload(and(shr(235,ins),0xfffe0))
                    let y:=mload(and(shr(219,ins),0xfffe0))
                    mstore(add(dst,{i * 32}),{op}(x,y))
                }}"""

        return f"""
            {{
                let limit:=shr(240,mload(start))
                start:=add(start,2)
                limit:=add(start,limit)
                for {{}} lt(add(start,{width * 4 - 1}),limit) {{start:=add(start,{width * 4})}} {{
                    {"".join(step(i) for i in range(width))}
                    dst:=add(dst,{width * 32})
                }}
                for {{}} lt(start,limit) {{start:=add(start,4)}} {{
                    {step(0)}
                    dst:=add(dst,32)
                }}
            }}
        """

    return f"""
        function grouped(start,end,dst) {{
            for {{}} lt(start,end) {{}} {{
                {run("xor")}
                if eq(start,end) {{ break }}
                {run("times")}
            }}
        }}
    """


def source():
    code, const, matrix, bits = program()
    n = compile_map()[0]
    lut, conversion = basis()
    assert len(lut) == 256 * 64
    slots = n + len(code) // 4
    code, const, matrix = scheduled(code, n, bits, const, matrix)
    first = 4 * (max(bits) + 1 - n)
    # Each row of the nibble table handles four consecutive bit weights.
    # Input words are the LE64 slices of the canonical public fields.
    nibble = []
    for j in range(16):
        low = (j // 2) * 8
        shift = 248 - low + (4 if j % 2 else 0)
        nibble.append(
            f"v:=xor(v,mload(add(add(tab,{512 * j}),and(shr({shift - 5},x),480))))"
        )
    return f'''// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3NativeOrdinary {{
    address private immutable program;
    constructor() {{
        // Init copies a STOP-prefixed tape of fixed operations, no data
        // pointer is supplied by the verifier's caller.
        bytes memory code=hex"61{len(code) + 1:04x}80600a5f395ff300{code.hex()}";
        address book;
        assembly ("memory-safe") {{
            book:=create(0,add(code,32),mload(code))
            if iszero(eq(extcodesize(book),{len(code) + 1})) {{revert(0,0)}}
        }}
        program=book;
    }}

    fallback() external {{
        address book=program;
        bytes memory basisTable=hex"{lut}";
        assembly ("memory-safe") {{
            if or(callvalue(),iszero(eq(calldatasize(),{SIZE}))) {{revert(0,0)}}
            {arithmetic()}
            {conversion}
            function run(regs,start,end,dst) {{
                for {{}} lt(start,end) {{start:=add(start,4)}} {{
                    let instruction:=mload(start)
                    let x:=mload(add(regs,and(shr(235,instruction),0xfffe0)))
                    let y:=mload(add(regs,and(shr(219,instruction),0xfffe0)))
                    switch shr(255,instruction)
                    case 0 {{ mstore(dst,xor(x,y)) }}
                    default {{ mstore(dst,times(x,y)) }}
                    dst:=add(dst,32)
                }}
            }}
            {grouped_loop()}
            function publicData(tab,regs) {{
                for {{let j:=0}} lt(j,16) {{j:=add(j,1)}} {{
                    let p:=add(tab,mul(j,512))
                    let input:=add(add(regs,{bits[0] * 32}),mul(128,j))
                    if gt(j,7) {{input:=sub(input,{(bits[0] + 32 - bits[32]) * 32})}}
                    mstore(p,0)
                    for {{let d:=32}} lt(d,512) {{d:=shl(1,d)}} {{
                        let w:=mload(input)
                        for {{let i:=0}} lt(i,d) {{i:=add(i,32)}} {{
                            mstore(add(add(p,i),d),xor(mload(add(p,i)),w))
                        }}
                        input:=add(input,32)
                    }}
                }}
                let dest:=add(regs,{32 * 48})
                for {{let i:={46 * 24}}} lt(i,{SIZE}) {{i:=add(i,8)}} {{
                    let x:=calldataload(i)
                    let v:=0
                    {" ".join(nibble)}
                    mstore(dest,v)
                    dest:=add(dest,32)
                }}
            }}
            let tab:=add(basisTable,32)
            if gt(mload(64),{REG_BASE * 32}) {{ revert(0,0) }}
            let regs:={REG_BASE * 32}
            let tape:=add(regs,{32 * slots})
            extcodecopy(book,tape,1,{len(code)})
            mstore(regs,0)
            mstore(add(regs,32),1)
            for {{let i:=0}} lt(i,46) {{i:=add(i,1)}} {{
                mstore(add(add(regs,64),mul(i,32)),readFold192(tab,mul(i,24)))
            }}
            run(regs,tape,add(tape,{first}),add(regs,{n * 32}))
            publicData(tab,regs)
            grouped(add(tape,{first}),add(tape,{len(code)}),add(regs,{32 * (n + first // 4)}))
            mstore(0,mload(add(regs,{const * 32})))
            mstore(32,mload(add(regs,{matrix * 32})))
            return(0,64)
        }}
    }}
}}
'''


def compile_ordinary(compiler=None):
    if compiler is None:
        compiler = Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
    obj = json.loads(
        subprocess.check_output(
            [
                compiler,
                "--via-ir",
                "--optimize",
                "--optimize-runs",
                "10000",
                "--evm-version",
                "cancun",
                "--combined-json",
                "bin,bin-runtime",
                "-",
            ],
            input=source().encode(),
        )
    )["contracts"]
    (contract,) = obj.values()
    assert len(contract["bin-runtime"]) <= 2 * 24576
    assert len(contract["bin"]) <= 2 * 49152, len(contract["bin"]) // 2
    return bytes.fromhex(contract["bin"])


def reference(data):
    """Evaluate each original gate term directly, without a rank reduction."""
    assert len(data) == SIZE
    scalars = [int.from_bytes(data[i : i + 24], "little") for i in range(0, 1104, 24)]
    public = struct.unpack_from("<44Q", data, 1104)
    u, v, gamma = scalars[:22], scalars[22:45], scalars[45]

    def weights(point):
        vs = [1]
        for t in point:
            hi = [mul(x, t) for x in vs]
            vs = [x ^ y for x, y in zip(vs, hi, strict=True)] + hi
        return vs

    uu, vv = map(weights, (u[:6], v[:6]))

    def coord(point):
        chunks = [weights(point[i : i + 6]) for i in range(0, len(point), 6)]

        @lru_cache(None)
        def get(i):
            x = 1
            for ch in chunks:
                x = mul(x, ch[i % 64])
                i >>= 6
            assert i == 0
            return x

        return get

    row, col = coord(u[6:]), coord(v[6:22])

    @lru_cache(None)
    def shape(op, bits):
        result = 0
        for i, x in enumerate(uu):
            j = {0: i, 1: i - bits, 2: i + bits, 3: 63, 5: (i + bits) % 64}[op]
            if 0 <= j < 64:
                result ^= mul(x, vv[j])
        return result

    p = Plan()
    constants = [0, 0, 0]
    matrices = [0, 0, 0]

    def gate(i, side, k, terms):
        r = row(i)
        if k:
            c = reduce(xor, (a for j, a in enumerate(uu) if (k >> j) & 1), 0)
            constants[side] ^= mul(r, c)
        m = 0
        for w, op, bits in terms:
            m ^= mul(col(w), shape(op, bits))
        if m:
            matrices[side] ^= mul(r, m)

    for i, triple in enumerate(p.words, START):
        for side, (k, terms) in enumerate(triple):
            gate(i, side, k, terms)
    for i, (dst, src) in enumerate(p.copies, COPY):
        gate(i, 0, MASK, ())
        gate(i, 1, 0, ((dst, 0, 0),))
        gate(i, 2, 0, ((src, 0, 0),))
    for j, k in enumerate((*public, 0)):
        gate(PUBLIC + j, 0, MASK, ())
        gate(PUBLIC + j, 1, 0, ((START + (j if j < 44 else ZERO), 0, 0),))
        gate(PUBLIC + j, 2, k, ())

    def combine(v):
        return v[0] ^ mul(gamma, v[1] ^ mul(gamma, v[2]))

    return combine(constants), combine(matrices)


def wire(result):
    return b"".join(pack(v).to_bytes(32, "big") for v in result)


def evaluate(data):
    _, ops, (_bits, c, m) = compile_map()
    t = [int.from_bytes(data[i : i + 24], "little") for i in range(0, 46 * 24, 24)]
    vals = [0, 1] + t
    bits = [1]
    for x in t[:6]:
        hi = [mul(v, x) for v in bits]
        bits = [v ^ h for v, h in zip(bits, hi, strict=True)] + hi
    for w in struct.unpack_from("<44Q", data, 1104):
        vals.append(reduce(xor, (v for j, v in enumerate(bits) if w >> j & 1), 0))
    for op, a, b in ops:
        vals.append(mul(vals[a], vals[b]) if op else vals[a] ^ vals[b])
    return vals[c], vals[m]


def payload(u, v, gamma, public):
    if len(u) != 22 or len(v) != 23 or len(public) != 352:
        raise ValueError("expected 22+23 Poly192 coordinates and 352 public bytes")
    return b"".join(x.to_bytes(24, "little") for x in [*u, *v, gamma]) + public


def check_schedule():
    """Reconstruct every symbolic slot ID from the deployed tape alone."""
    tape, const, matrix, bits = program()
    n = compile_map()[0]
    new, left, right = scheduled(tape, n, bits, const, matrix)
    cut = max(bits) + 1
    off = 4 * (cut - n)
    assert new[:off] == tape[:off]
    addresses = list(range(cut))
    expressions = {
        (x >> 15, x & 32767, y): j
        for j, (x, y) in enumerate(struct.iter_unpack(">HH", tape), n)
    }
    assert len(expressions) == len(tape) // 4
    op = 0
    while off < len(new):
        (length,) = struct.unpack_from(">H", new, off)
        off += 2
        assert off + length <= len(new)
        for x, y in struct.iter_unpack(">HH", new[off : off + length]):
            assert min(x, y) >= REG_BASE
            addresses.append(
                expressions[op, addresses[x - REG_BASE], addresses[y - REG_BASE]]
            )
        op ^= 1
        off += length
    assert sorted(addresses) == list(range(n + len(tape) // 4))
    assert (addresses[left], addresses[right]) == (const, matrix)
    return len(new), len(tape) // 4, sum(i >> 7 for i in tape[::4])


def test(code, meta=None, public=None):
    from random import Random

    rng = Random(4053)
    with local_osaka() as rpc:
        submit = transaction_sender(rpc)
        setup = submit(code)
        target = setup["contractAddress"]

        def view(data):
            return bytes.fromhex(
                rpc("eth_call", {"to": target, "data": "0x" + data.hex()}, "latest")[2:]
            )

        sample = rng.randbytes(SIZE)
        vectors = [("random", sample, None)]
        if meta is not None:
            assert public and len(meta) == 53 * 24
            raw = meta[:528] + meta[24 * 24 : 47 * 24] + meta[528:552] + public
            expect = tuple(
                int.from_bytes(meta[24 * i : 24 * i + 24], "little") for i in [49, 50]
            )
            vectors.append(("wallet", raw, expect))
        for name, data, expected in vectors:
            dense = reference(data)
            assert expected is None or expected == dense
            assert dense == evaluate(data)
            checked = view(data)
            assert checked == wire(dense)
            changed = bytearray(data)
            changed[-1] ^= 1
            changed_result = view(changed)
            assert (
                checked[:32] != changed_result[:32]
                and checked[32:] == changed_result[32:]
            )
            changed = bytearray(data)
            changed[44 * 24] ^= 1
            assert (
                view(changed) == checked
            )  # both halves use the exact same coefficient
            gas = int(submit(data, target)["gasUsed"], 16)
            print(
                name,
                "receipt gas",
                gas,
                "less intrinsic",
                gas - 21000 - 16 * len(data) + 12 * data.count(0),
            )
        for bad in [sample[:-1], sample + b"\0"]:
            submit(bad, target, False)

        # On a Boolean point the MLE selects exactly one affine gate,
        # testing the public byte order and both boundary indices.
        def pick(i, n):
            return [(i >> j) & 1 for j in range(n)]

        def bit_call(i, j, gamma, words):
            return view(payload(pick(i, 22), pick(j, 23), gamma, words))

        for i in range(44):
            b = (i * 19) % 64
            field = bytearray(352)
            field[i * 8 + b // 8] = 1 << (b % 8)
            gate = 64 * (PUBLIC + i) + b
            index = 64 * (START + i) + b
            assert bit_call(gate, index, 1, field) == wire((0, 1))
            assert bit_call(gate, index + 1, 1, field) == wire((0, 0))
            assert bit_call(gate, index, 1, bytes(352)) == wire((1, 1))
        zero = 64 * (PUBLIC + 44)
        assert bit_call(zero, 64 * (START + ZERO), 1, sample[-352:]) == wire((1, 1))
        assert bit_call(0, 0, 1, sample[-352:]) == bytes(64)
        assert bit_call(2**22 - 1, 2**23 - 1, 1, sample[-352:]) == bytes(64)
        for j in [0, 128, 383]:
            here, source = Plan().copies[j]
            gate = 64 * (COPY + j) + 13
            assert bit_call(gate, 64 * here + 13, 2, bytes(352)) == wire((1, 2))
            assert bit_call(gate, 64 * source + 13, 2, bytes(352)) == wire((1, 4))
        # Select a whole ordinary address at random gate and lane
        # coordinates. The 48 pad positions must contribute zero, while
        # each relocated word must remain reachable in the linear map.
        plan = Plan()
        words = [rng.getrandbits(192) for _ in range(46)]
        for i in range(768):
            if i % 256 < 240:
                continue
            for j in [START + i, plan.address[i]]:
                v = words[22:28] + pick(j, 16) + [words[44]]
                data = payload(words[:22], v, words[45], sample[-352:])
                assert (view(data)[32:] == bytes(32)) == (j == START + i)
        size, operations, products = check_schedule()
        print("Boolean public, zero, copy and boundary controls passed")
        print(
            "deployment",
            int(setup["gasUsed"], 16),
            "tape",
            size,
            "ops",
            operations,
            "products",
            products,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--meta", type=Path)
    parser.add_argument("--public", type=Path)
    parser.add_argument("--warm", type=Path)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    if bool(args.meta) != bool(args.public):
        parser.error("--meta requires --public and vice versa")
    code = args.warm.read_bytes() if args.warm else compile_ordinary()
    test(
        code,
        args.meta and args.meta.read_bytes(),
        args.public and args.public.read_bytes(),
    )
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(code)
