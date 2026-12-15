"""Extract GF320 product triples from a verified PanZK two-goal HOL receipt.

Runs the registered test verifier first. The small packet provides public
identifiers and claims. Full guest verification stays on the host.
"""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from row_program import RC
from row_proposal import dense_round
from row_word import mul

SELECTED = (0, 1, 2, 3, 4, 5, 8, 9, 10)


def mid(kind, digest):
    domain = b"dsig-slab/matrix/word-system-" + kind + b"/v2"
    body = struct.pack("<Q", len(domain)) + domain + digest
    assert len(body) < 135
    pre = (body + b"\x2f").ljust(135, b"\0") + b"\x80" + bytes(64)
    state = list(struct.unpack("<25Q", pre))
    for rc in RC[12:]:
        state = dense_round(state, rc)
    return struct.pack("<25Q", *state)[:48]


def registry(lib):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "registered"
        subprocess.run(["rustc", "--edition=2024", "-C", "codegen-units=1",
                        "-L", f"dependency={lib.parent}", "--extern", f"panzk_zkvm={lib}",
                        Path(__file__).with_suffix(".rs"), "-o", exe], check=True)
        data = subprocess.check_output([exe])
    leaf, data = data[:48], data[48:]
    systems = {}
    while data:
        digest = data[:48]
        index, rv, wv, n = struct.unpack_from("<4Q", data, 48)
        constants = list(struct.iter_unpack("<3Q", data[80:80+24*n]))
        assert len(constants) == n and (n-1).bit_length() == rv
        systems[mid(b"const", digest)] = index, 8+rv, constants
        systems[mid(b"wiring", digest)] = index, 14+rv+wv, None
        data = data[80+24*n:]
    return leaf, systems


def ext(x):
    return x.to_bytes(40, "little")


def check(point, constants):
    trace = bytearray()

    def product(a, b):
        c = mul(a, b)
        trace.extend(ext(a)+ext(b)+ext(c))
        return c

    def eq(coords):
        table = [1]
        for x in coords:
            hi = [product(x, v) for v in table]
            table = [v ^ h for v, h in zip(table, hi, strict=True)] + hi
        return table

    side = eq(point[-2:])
    bit = eq(point[:6])
    row = eq(point[6:-2])
    answer = 0
    for i, triple in enumerate(constants):
        weight = product(1, row[i])  # flat_scale is 1 in a flat system
        for constant, scale in zip(triple, side[:3], strict=True):
            if constant and scale:
                v = 0
                while constant:
                    v ^= bit[(constant & -constant).bit_length()-1]
                    constant &= constant-1
                answer ^= product(product(weight, scale), v)
    return answer, trace


def extract(receipt, book_hash, leaf, systems):
    assert receipt[:8] == b"DRGFP002" and receipt[8:56] == leaf
    assert struct.unpack_from("<3Q", receipt, 56) == (128, 20, 2)
    n, = struct.unpack_from("<Q", receipt, 280)
    assert n == 22
    cursor = 288
    claims = {}
    last = b""
    for _ in range(n):
        key = receipt[cursor:cursor+48]
        assert last < key
        last = key
        region, width, constants = systems[key]
        count, = struct.unpack_from("<Q", receipt, cursor+48)
        assert count == 2
        end = cursor + 56 + 40*(width+1)
        if constants is not None:
            points = [int.from_bytes(receipt[i:i+40], "little") for i in range(cursor+56,end-40,40)]
            answer, rows = check(points, constants)
            assert ext(answer) == receipt[end-40:end], region
            claims[region] = width, receipt[cursor:end], rows
        cursor = end
    size, = struct.unpack_from("<Q", receipt, cursor)
    assert cursor + 8 + size == len(receipt) and len(claims) == 11
    packet = bytearray(b"PANHOL01"+hashlib.sha256(receipt).digest()+book_hash+receipt[:288])
    packet.extend(struct.pack("<I", len(SELECTED)))
    products = bytearray()
    for region in SELECTED:
        width, record, rows = claims[region]
        packet.extend(struct.pack("<III", region, width, len(rows)//120) + record)
        products.extend(rows)
        print(f"region={region} variables={width} products={len(rows)//120}",flush=True)
    assert 1 <= len(products)//120 <= 8192
    return products, packet


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cold","verifier","rlib","out"):
        parser.add_argument("--"+name,type=Path,required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    root = args.cold.resolve()
    receipt = (root/"pair.fp").read_bytes()
    book = (root/"fp_with_leaf.sembook").read_bytes()
    env = dict(os.environ, DSIG_THREADS="2", DWW_HOL_DIR=str(root), DWW_FP_PCS_INLINE=str(root))
    test = "fixed_point_recursion::hol_pair::reopen"
    result = subprocess.check_output([args.verifier.resolve(),"--exact","--ignored",test,"--nocapture"],env=env)
    assert b"1 passed" in result and test.encode() in result
    assert receipt == (root/"pair.fp").read_bytes() and book == (root/"fp_with_leaf.sembook").read_bytes()
    leaf, systems = registry(args.rlib.resolve())
    bound = hashlib.sha256(book).digest()
    rows, packet = extract(receipt, bound, leaf, systems)
    # Hold the successful native check fixed. Ensure the arithmetic reader
    # independently rejects changes to the first constant-matrix claim.
    first = receipt[288:336]
    region, width, constants = systems[first]
    assert constants is not None and region in SELECTED
    for offset in [344, 344+40*width]:
        altered = bytearray(receipt)
        altered[offset] ^= 1
        try:
            extract(bytes(altered), bound, leaf, systems)
        except AssertionError as e:
            assert e.args == (region,)
        else:
            raise AssertionError("changed matrix claim accepted")
    args.out.mkdir(parents=True,exist_ok=True)
    for name, data in (("rows",rows),("packet",packet)):
        with (args.out/f"{name}.bin").open("xb") as f:
            f.write(data)
        print(name,len(data),hashlib.sha256(data).hexdigest())
