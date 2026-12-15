"""One-claim Plonky3 bit commitment transcript, raw LE Poly64/Poly192.

Pinned to Plonky3 0d803737b681774186cd283b1fd2d8e493655c82. Only
23 bit variables, 17 packed, log inverse rate 5, first reduction 2, folds
4/4/4/5, target 104, no grinding, initial OOD. No proof authority.

Input is p3_wrapper.py's unframed raw fields in WIRE order (3,696 bytes).
Output is 32 GF192 scalars in draw order (zero-based):
0..7 ring-switch coordinates, 8 claim batching, 9/15/21 OOD points,
10/16/22 batching, 11..14/17..20/23..26 folds and 27..31 closing folds.
Then 43+31+22 unsigned 32-bit big-endian positions in draw order, with
duplicates preserved. Caller must separately constrain the supplied point,
tensor reading, all sumchecks and each tree against these same bytes.
In --words mode replace the 1,536-byte tensor by the public 24-byte value.
The first nine output slots are reserved zeros. The other slots keep their
roles and offsets but use the new transcript, so all challenge values change.

Use --self-check for shared-schedule parity only. Export requires
--oracle or --rlib, or the --words kernel recording.

Example (set RUSTUP_TOOLCHAIN to the version that produced the rlibs):
python3 -B p3_transcript.py --rlib /path/libp3_binary_field-xxx.rlib \
    --solc /path/solc-0.8.30 --export /path/wallet /path/panzk
"""

import argparse
import struct
import subprocess
from pathlib import Path

from p3_profile import NORMAL

# Public protocol labels, field codecs, shape and hierarchy fingerprints
# from P3. Extracted from p3_transcript.rs, checked against every recorded
# byte by --oracle. No root, evaluation, opening, challenge or index is fixed.
COMMIT = bytes.fromhex(
    "65000000000000000170332d73756d636865636b2d6c61796f75742d636f6d6d69746d656e740000"
    "000000000000000000000000000000000000000000000000000000000000001dde2644dafc9d326c"
    "94bcd3346ad8cdb2ce615d4d185a524fd7d11e4be51e82560000000080000000"
)
CLAIMS = bytes.fromhex(
    "81000000000000000170332d73756d636865636b2d6269742d72696e672d7377697463682d636c61"
    "696d7300000000000000000000000000000000000000000000000000000000224b94f67acfecff83"
    "de19e472b83b6342b3bb50742cae91294f46b5915b3fe2790000001c000000080000000000000001"
    "000000086465666572726564000000008000000000000000"
)
OOD = bytes.fromhex(
    "9f000000000000000170332d73756d636865636b2d6c61796f75742d6f6f64000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000016569d6ec819448967"
    "27d06922bf1fa0e10072e5bc5129a66890329b5c95eea3440000003a000000080000000000000011"
    "00000001000000000101000000080000000000000001000000080000000000000011000000080000"
    "0000000000018000"
)
WHIR = bytes.fromhex(
    "9a010000000000000370332d77686972000000000000000000000000000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000007ea95c31e1b601979"
    "1d1c1d14943509ea387290c5e58cb9ac496bb9d504b2153100000135000000080000000000000011"
    "00000008000000000000000100000008000000000000000000000008000000000000001000000008"
    "00000000000000680000000800000000000000000000000800000000000000050000000800000000"
    "000000010000002470332d776869722d646f6d61696e3a63616e746f722d6e6f76656c2d62617369"
    "732d7631000000010100000008000000000000000100000008000000000000000400000008000000"
    "00000000040000000800000000000000040000000800000000000000000000000800000000000000"
    "05000000080000000000000000000000080000000000000002000000080000000000000007000000"
    "08000000000000000400000008000000000000000000000008000000000000000a00000008000000"
    "000000000400000008000000000000000080000000000000b7000000000000000170332d73756d63"
    "6865636b2d6c61796f75742d6261746368696e670000000000000000000000000000000000000000"
    "0000000000000000000000000000001bc5b08fb9601db47b9b2985bcaf2bc0295c2b6bdadc132df1"
    "ddf83f88cdbaad9c0000005200000008000000000000001100000001000000000101000000080000"
    "00000000000100000008000000000000001100000008000000000000000100000008000000000000"
    "00000000000800000000000000018000"
)
QUAD = bytes.fromhex(
    "6a000000000000000170332d73756d636865636b2d71756164726174696300000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000015735109baf6f0236f"
    "2b7586f9a8c82f51162c83e4a6217b1d156e33767e3e881800000005000000010080000000000000"
)
LAST = bytes.fromhex(
    "6a000000000000000170332d73756d636865636b2d71756164726174696300000000000000000000"
    "00000000000000000000000000000000000000000000000000000000000000159bfa85350d2308fb"
    "2b38ff3ffde7e76da281be85ade9e5cd42fc63f08114215800000005000000010080000000000000"
)

WIRE = (
    ("tree0-root", 32),
    ("point", 408),
    ("tensor", 1536),
    ("tree0-ood", 24),
    ("pcs-sumcheck0", 192),
    ("tree1-root", 32),
    ("tree1-ood", 24),
    ("pcs-sumcheck1", 192),
    ("tree2-root", 32),
    ("tree2-ood", 24),
    ("pcs-sumcheck2", 192),
    ("final-poly", 768),
    ("pcs-sumcheck3", 240),
)
QUERIES = [(43, 18), (31, 16), (22, 15)]
LOW = b"".join((1 << i).to_bytes(24, "little") for i in range(64))


WORD_WIRE = tuple(("value", 24) if k == "tensor" else (k, n) for k, n in WIRE)
WORD_DOMAIN = b"Dregg/WHIR/words/v1....."


def payload(path, words=False):
    data = bytearray()
    for name, size in WORD_WIRE if words else WIRE:
        part = (Path(path) / (name + ".bin")).read_bytes()
        if len(part) != size:
            raise ValueError(f"wrong length for {name}")
        data += part
    return bytes(data)


def schedule(words=False, profile=NORMAL):
    # Each step starts with an absorb, cancelling unused output. Across
    # adjacent draws with no absorb, P3 consumes the remaining digest.
    wire = WORD_WIRE if words else WIRE
    fields = {
        name: (sum(n for _, n in wire[:i]), size) for i, (name, size) in enumerate(wire)
    }
    if words:
        yield (
            [
                COMMIT,
                fields["tree0-root"],
                WORD_DOMAIN,
                fields["point"],
                fields["value"],
                OOD,
            ],
            1,
            None,
        )
    else:
        yield (
            [
                COMMIT,
                fields["tree0-root"],
                CLAIMS,
                fields["point"],
                LOW,
                fields["tensor"],
            ],
            9,
            None,
        )
        yield [OOD], 1, None
    yield [fields["tree0-ood"], profile.whir(WHIR)], 1, None
    for r, num in enumerate((4, 4, 4, 5)):
        start, _ = fields[f"pcs-sumcheck{r}"]
        for i in range(num):
            tag = (LAST if r == 3 else QUAD) if i == 0 else b""
            yield [tag, (start + 48 * i, 48)], 1, None
        if r < 2:
            yield [fields[f"tree{r + 1}-root"]], 1, None
            yield [fields[f"tree{r + 1}-ood"]], 1, profile.queries[r]
        elif r == 2:
            yield [fields["final-poly"]], 0, profile.queries[2]


def strata(count, width):
    # One low-bit sample per subtree, by decreasing summand depth.
    for depth in reversed(range(count.bit_length())):
        if count >> depth & 1:
            yield (1 << depth), width - depth


def cast_hash(data):
    return bytes.fromhex(
        subprocess.check_output(["cast", "keccak"], input=("0x" + data.hex()).encode())
        .decode()
        .strip()[2:]
    )


def replay(data, digest=cast_hash, trace=None, words=False, profile=NORMAL):
    expected = 2184 if words else 3696
    if len(data) != expected:
        raise ValueError(f"expected {expected} transcript bytes")
    h = b""
    values, positions = bytearray(216 if words else 0), bytearray()
    for fields, n, q in schedule(words, profile):
        msg = h + b"".join(
            x if isinstance(x, bytes) else data[x[0] : sum(x)] for x in fields
        )
        count = q[0] if q else 0
        stream = bytearray()
        while len(stream) < 24 * n + 8 * count:
            h = digest(msg)
            if trace is not None:
                trace.extend(struct.pack("<I", len(msg)) + msg + h)
            stream += h[::-1]
            msg = h
        cursor = 0
        if q:
            for size, bits in strata(*q):
                for j in range(size):
                    (x,) = struct.unpack_from("<Q", stream, cursor)
                    positions += struct.pack(
                        ">I", (j << bits) | (x & ((1 << bits) - 1))
                    )
                    cursor += 8
        values += stream[cursor : cursor + 24 * n]
    assert len(values) == 768 and len(positions) == profile.draws - 768
    return bytes(values + positions)


def index_text(response, profile=NORMAL):
    indices = iter(struct.unpack(f">{sum(profile.counts)}I", response[768:]))
    return "".join(
        " ".join(str(next(indices)) for _ in range(n)) + "\n"
        for n, _ in profile.queries
    )


def source(words=False, profile=NORMAL):
    constants = bytearray()
    starts = {}
    script = []

    def copy(offset, part):
        if isinstance(part, bytes):
            if not part:
                return ""
            if part not in starts:
                starts[part] = len(constants)
                constants.extend(part)
            return f"mcopy(add(buf,{offset}),add(tags,{32 + starts[part]}),{len(part)})"
        return f"calldatacopy(add(buf,{offset}),{part[0]},{part[1]})"

    dest, query_dest = (216 if words else 0), 768
    if words:
        # Preserve the bit-mode output coordinates for the shared WHIR tail.
        script.append("calldatacopy(result,calldatasize(),216)")
    for j, (fields, n, q) in enumerate(schedule(words, profile)):
        size = 32 if j else 0
        for x in fields:
            script.append(copy(size, x))
            size += len(x) if isinstance(x, bytes) else x[1]
        nbytes = 8 * q[0] if q else 0
        script.append(f"squeeze(buf,tmp,raw,{size},{(24 * n + nbytes + 31) // 32})")
        if q:
            k = 0
            for count, width in strata(*q):
                script.append(
                    f"stratum(raw,add(result,{query_dest}),{k},{count},{width})"
                )
                query_dest += 4 * count
                k += count
        if n:
            script.append(f"mcopy(add(result,{dest}),add(tmp,{nbytes}),{24 * n})")
            dest += 24 * n
    assert (dest, query_dest) == (768, profile.draws)
    reverse = []
    for shift in [8, 16, 32, 64, 128]:
        mask = hex((2**256 - 1) // (2**shift + 1))
        reverse.append(f"x:=or(shl({shift},and(x,{mask})),and(shr({shift},x),{mask}))")
    return (
        """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3Transcript {
    // Exactly one raw proof transcript. Outputs are challenges, never acceptance.
    fallback() external {
        require(msg.data.length==@SIZE@);
        bytes memory tags=hex"@TAGS@";
        assembly ("memory-safe") {
            function reverse(x) -> y {
                @REVERSE@
                y:=x
            }
            function squeeze(buf,tmp,raw,len,n) {
                for {let i:=0} lt(i,n) {i:=add(i,1)} {
                    let d:=keccak256(buf,len)
                    mstore(buf,d)
                    len:=32
                    mstore(add(raw,shl(5,i)),d)
                    mstore(add(tmp,shl(5,i)),reverse(d))
                }
            }
            function stratum(raw,dst,start,n,bits) {
                let mask:=sub(shl(bits,1),1)
                for {let i:=0} lt(i,n) {i:=add(i,1)} {
                    let j:=add(i,start)
                    let h:=mload(add(raw,shl(5,shr(2,j))))
                    let rand:=shr(shl(6,and(j,3)),h)
                    mstore(add(dst,shl(2,i)),shl(224,or(shl(bits,i),and(mask,rand))))
                }
            }
            let buf:=mload(64)
            let tmp:=add(buf,3776)
            let raw:=add(tmp,384)
            let result:=add(raw,384)
            @SCRIPT@
            return(result,@DRAWS@)
        }
    }
}
""".replace("@DRAWS@", str(profile.draws))
        .replace("@SIZE@", "2184" if words else "3696")
        .replace("@TAGS@", constants.hex())
        .replace("@REVERSE@", "\n".join(reverse))
        .replace("@SCRIPT@", "\n".join(script))
    )


def compile_solc(solc, words=False):
    import json

    obj = json.loads(
        subprocess.check_output(
            [
                str(solc),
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
            input=source(words).encode(),
        )
    )
    (c,) = obj["contracts"].values()
    return bytes.fromhex(c["bin"]), bytes.fromhex(c["bin-runtime"])


def compile_oracle(lib, exe):
    deps = [
        "p3_binary_pcs",
        "p3_challenger",
        "p3_symmetric",
        "p3_keccak",
        "p3_multilinear_util",
        "postcard",
    ]
    externs = ["--extern", f"p3_binary_field={lib}"]
    for name in deps:
        (dependency,) = lib.parent.glob(f"lib{name}-*.rlib")
        externs.extend(["--extern", f"{name}={dependency}"])
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "-C",
            "target-cpu=native",
            "-C",
            "codegen-units=1",
            "-L",
            f"dependency={lib.parent}",
            *externs,
            Path(__file__).with_suffix(".rs"),
            "-o",
            exe,
        ],
        check=True,
    )


def reference_mode(args):
    if args.self_check:
        if args.export or args.words or args.oracle or args.rlib:
            raise ValueError("--self-check is only for unexported bit transcripts")
        return "self-comparison only (shared Python schedule, no independent oracle)"
    if args.words:
        if args.oracle or args.rlib:
            raise ValueError("--words uses the recording produced by p3_words.py")
        return "recorded direct-word transcript"
    if args.oracle or args.rlib:
        return "independent Rust transcript oracle"
    raise ValueError("bit mode requires --oracle or --rlib, or explicitly select --self-check")


def test(args):
    print("Coverage:", reference_mode(args), flush=True)
    from row_effects import local_osaka, transaction_sender

    creation, runtime = compile_solc(args.solc, args.words)
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        target = send(creation)["contractAddress"]
        print("P3Transcript", len(runtime), "runtime bytes")

        def view(data):
            return bytes.fromhex(
                rpc("eth_call", {"to": target, "data": "0x" + data.hex()}, "latest")[2:]
            )

        def digest(data):
            return bytes.fromhex(rpc("web3_sha3", "0x" + data.hex())[2:])

        for path in args.fixtures:
            wire = payload(path, args.words)
            trace = bytearray()
            answer = replay(wire, digest, trace, words=args.words)
            if args.words:
                assert trace == (path / "trace.bin").read_bytes()
            if args.oracle:
                assert trace == subprocess.check_output([args.oracle, path])
            assert view(wire) == answer
            if args.export:
                for name, blob in [
                    ("indices.txt", index_text(answer).encode()),
                    ("draws.bin", answer),
                    ("transcript-input.bin", wire),
                ]:
                    f = path / name
                    if f.exists():
                        assert f.read_bytes() == blob
                    else:
                        with f.open("xb") as dst:
                            dst.write(blob)
            gas = int(send(wire, target)["gasUsed"], 16)
            print(
                path.name,
                "gas",
                gas,
                "floor",
                21000 + 40 * len(wire) - 30 * wire.count(0),
                "above intrinsic",
                gas - 21000 - 16 * len(wire) + 12 * wire.count(0),
            )
            # Every public field changes at least one challenge. Altering a
            # late message must leave the already sampled positions intact.
            p = 0
            for _, size in WORD_WIRE if args.words else WIRE:
                changed = bytearray(wire)
                changed[p] ^= 1
                other = view(changed)
                assert other != answer and other == replay(
                    changed, digest, words=args.words
                )
                if p == len(wire) - 240:
                    assert other[768:] == answer[768:]
                p += size
            send(wire[:-1], target, False)
            send(wire + b"\0", target, False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", nargs="+", type=Path)
    reference = parser.add_mutually_exclusive_group()
    reference.add_argument("--self-check", action="store_true",
                           help="exercise the shared Python/Yul schedule without a Rust reference")
    reference.add_argument(
        "--oracle", type=Path, help="prebuilt p3_transcript.rs verifier"
    )
    reference.add_argument(
        "--rlib", type=Path, help="warm p3_binary_field rlib to compile the oracle"
    )
    parser.add_argument(
        "--words",
        action="store_true",
        help="direct 17-coordinate Poly64 claim (p3_words.py)",
    )
    parser.add_argument("--export", action="store_true")
    parser.add_argument("--solc", default="solc")
    from tempfile import TemporaryDirectory

    args = parser.parse_args()
    try:
        reference_mode(args)
    except ValueError as error:
        parser.error(str(error))
    if not __debug__:
        parser.error("enable assertions")
    with TemporaryDirectory() as directory:
        if args.rlib:
            args.oracle = Path(directory) / "oracle"
            compile_oracle(args.rlib.resolve(), args.oracle)
        test(args)
