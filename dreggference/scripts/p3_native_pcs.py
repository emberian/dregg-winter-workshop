"""Native WHIR bit opening for a 23-variable Boolean point.

Fixtures use point.bin in most-significant-first order, 23 little-endian
Poly192 values. The transcript takes 3840 bytes: root, full point, tensor,
then the shared WHIR body. Its immutable P3NativeRing derives 64 low
weights from the final six coordinates. The bit verifier sees these in
place of the old polynomial-basis selector. No JSP2 input or product table.
The upstream commitment is transparent, with no hiding layer.
"""

import argparse
import json
import os
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import p3_transcript as transcript
from p3_fold import mul
from p3_profile import NORMAL, PROFILES

RUNNER = r"""
#[path="@MODULE@"]
mod pcs;
use p3_binary_field::{Poly64 as K,Poly192 as F};
use std::path::PathBuf;
const ONE:F=F::new([K::new(1),K::new(0),K::new(0)]);
const ZERO:F=F::new([K::new(0);3]);
fn main(){
    let args:Vec<_>=std::env::args().collect();
    let path=PathBuf::from(&args[1]);
    let rate:usize=args[2].parse().unwrap();
    let save=|key:&str,bytes:&[u8]|std::fs::write(path.join(key),bytes).unwrap();
    if args[3]=="ring"{
        let read=|key:&str|std::fs::read(path.join(key)).unwrap();
        let decode=|x:&[u8]|F::new(std::array::from_fn(|i|K::from_le_bytes(x[i*8..i*8+8].try_into().unwrap())));
        let point:Vec<_>=read("point.bin").chunks_exact(24).map(decode).collect();
        let value=decode(&read("value.bin"));
        let draws=read("draws.bin");
        let folds:Vec<_>=(11..15).chain(17..21).chain(23..32).map(|i|decode(&draws[i*24..])).collect();
        let root=read("tree0-root.bin").try_into().unwrap();
        let proof=read("opening.bin");
        pcs::verify(root,rate,&point,value,&proof).unwrap();
        let closing=pcs::ring_reference(root,rate,&point,value,&proof,&folds).unwrap();
        save("ring.bin",&pcs::fields(&closing));
        return;
    }
    let mut seed=2381364u64;
    let mut random=|| {seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;seed};
    let table: Vec<u64>=(0..pcs::WORDS).map(|_| random()).collect();
    let prover=pcs::commit(&table,rate).unwrap();
    let root=prover.root();
    let mut point:Vec<F>=(0..23).map(|_|F::new([();3].map(|_|K::new(random())))).collect();
    // Independent extension from individual bit coordinates. Adjacent
    // positions differ in the final coordinate. Fold that one first.
    let mut weights=vec![ONE];
    for &t in point[17..].iter().rev(){
        for i in 0..weights.len(){
            let high=weights[i]*t; weights[i]+=high; weights.push(high);
        }
    }
    let mut vals:Vec<F>=table.iter().map(|word|{
        let mut sum=ZERO;
        for (j,&w) in weights.iter().enumerate(){ if word>>j&1!=0 {sum+=w;} }
        sum
    }).collect();
    for &t in point[..17].iter().rev(){
        for i in 0..vals.len()/2 { vals[i]=vals[2*i]+t*(vals[2*i]+vals[2*i+1]); }
        vals.truncate(vals.len()/2);
    }
    let value=vals[0];
    let opened=prover.open(&point,value).unwrap();
    pcs::verify(root,rate,&point,value,&opened.proof).unwrap();
    assert!(pcs::verify(root,rate,&point,value+ONE,&opened.proof).is_err());
    for i in [0,16,17,22]{
        point[i]+=ONE;
        assert!(pcs::verify(root,rate,&point,value,&opened.proof).is_err());
        point[i]+=ONE;
    }
    let mut wrong=root;
    wrong[0]^=1;
    assert!(pcs::verify(wrong,rate,&point,value,&opened.proof).is_err());
    assert!(pcs::verify(root,rate,&point,value,&opened.proof[1..]).is_err());
    save("root.bin",&root);save("opening.bin",&opened.proof);
    save("trace.bin",&opened.trace);save("opening.json",&opened.json);
    save("point.bin",&pcs::fields(&point));save("value.bin",&pcs::fields(&[value]));
    save("rust-low.bin",&pcs::fields(&weights));save("rust-wire.bin",&opened.wire);
    for (i,tree) in opened.trees.into_iter().enumerate(){
        save(&format!("rust-{i}-root.bin"),&tree.root);
        save(&format!("rust-{i}-rows.bin"),&tree.rows);
        save(&format!("rust-{i}-siblings.bin"),&tree.siblings);
    }
}
"""


def compile_runner(lib, tmp):
    deps = [
        "p3_binary_pcs",
        "p3_challenger",
        "p3_keccak",
        "p3_multilinear_util",
        "p3_symmetric",
        "p3_sumcheck",
        "p3_whir",
        "postcard",
        "serde_json",
    ]
    externs = ["--extern", f"p3_binary_field={lib}"]
    for dep in deps:
        (file,) = lib.parent.glob(f"lib{dep}-*.rlib")
        externs.extend(["--extern", f"{dep}={file}"])
    path = tmp / "driver.rs"
    path.write_text(
        RUNNER.replace("@MODULE@", str(Path(__file__).resolve().with_suffix(".rs")))
    )
    exe = tmp / "driver"
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "-C",
            "target-cpu=native",
            "-C",
            "codegen-units=1",
            "-C",
            "opt-level=1",
            "-L",
            f"dependency={lib.parent}",
            *externs,
            path,
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


WIRE = tuple((name, 552 if name == "point" else size) for name, size in transcript.WIRE)


def payload(path):
    data = bytearray()
    for name, size in WIRE:
        part = (Path(path) / (name + ".bin")).read_bytes()
        if len(part) != size:
            raise ValueError(f"wrong size for {name}")
        data.extend(part)
    return bytes(data)


def low_weights(data):
    if len(data) != 144:
        raise ValueError("expected six Poly192 values")
    # Most significant coordinate first. The final variable chooses
    # neighboring bits of one Poly64 word.
    table = [1]
    for i in reversed(range(6)):
        x = int.from_bytes(data[24 * i : 24 * (i + 1)], "little")
        high = [mul(x, v) for v in table]
        table = [v ^ w for v, w in zip(table, high, strict=True)] + high
    return b"".join(x.to_bytes(24, "little") for x in table)


def replay(data, digest=transcript.cast_hash, trace=None, profile=NORMAL):
    if len(data) != 3840:
        raise ValueError("expected 3840 bytes")
    low = low_weights(data[440:584])
    # Only the first absorption changes. Keep the existing labels and
    # challenge schedule, but bind actual low weights in the statement.
    offset = len(transcript.COMMIT) + 32 + len(transcript.CLAIMS) + 408
    first = True

    def absorb(msg):
        nonlocal first
        if first:
            assert msg[offset : offset + 1536] == transcript.LOW
            msg = msg[:offset] + low + msg[offset + 1536 :]
            first = False
        h = digest(msg)
        if trace is not None:
            trace.extend(struct.pack("<I", len(msg)) + msg + h)
        return h

    return transcript.replay(data[:440] + data[584:], digest=absorb, profile=profile)


def export(path, rate=5):
    """Derive all EVM inputs from the caller's verified public PCS export."""
    path = Path(path)
    profile = PROFILES[rate]
    proof = json.loads((path / "opening.json").read_bytes())
    cap = (path / "root.bin").read_bytes()
    if len(cap) == 33 and cap[0] == 1:
        cap = cap[1:]
    if len(cap) != 32:
        raise ValueError("expected one Merkle root")

    def put(name, data):
        target = path / name
        if target.exists():
            if target.read_bytes() != data:
                raise ValueError(f"inconsistent {name}")
        else:
            with target.open("xb") as f:
                f.write(data)

    def words(seq):
        if isinstance(seq, int):
            return struct.pack("<Q", seq)
        return b"".join(words(x) for x in seq)

    def hashes(seq):
        assert all(len(h) == 32 for h in seq)
        return b"".join(bytes(h) for h in seq)

    (claim,) = proof["reduction"]["claims"]
    assert claim["successor"] is None
    put("tensor.bin", words(claim["tensor"]))
    point = (path / "point.bin").read_bytes()
    put("point-high.bin", point[:408])
    put("point-low.bin", point[408:])
    lw = low_weights(point[408:])
    put("low-weights.bin", lw)
    o = proof["opening"]
    rounds = o["rounds"]
    caps = [cap, *[hashes(r["commitment"]["cap"]) for r in rounds]]
    openings = [r["openings"] for r in rounds] + [o["final_openings"]]
    answers = [o["initial_ood_answers"]] + [r["ood_answers"] for r in rounds]
    sums = (
        [o["initial_sumcheck"]]
        + [r["sumcheck"] for r in rounds]
        + [o["final_sumcheck"]]
    )
    shape = {
        "bit_variables": 23,
        "packed_variables": 17,
        "log_inverse_rate": rate,
        "first_reduction": 2,
        "pcs_security_parameter": 104,
        "scalar_bytes": 24,
        "trees": [],
        "sumcheck_folds": [4, 4, 4, 5],
        "pcs_opening_bytes": (path / "opening.bin").stat().st_size,
    }
    put("final-poly.bin", words(o["final_poly"][0]))
    for i, s in enumerate(sums):
        assert not s["pow_witnesses"]
        put(f"pcs-sumcheck{i}.bin", words(s["polynomial_evaluations"]))
    for i, (root, query, answer, depth) in enumerate(
        zip(caps, openings, answers, profile.depths, strict=True)
    ):
        ((kind, batch),) = query.items()
        rows = words(batch["rows"])
        assert len(rows) == profile.rows[i]
        siblings = hashes(batch["proof"]["sibling_hashes"])
        for field, blob in (
            ("rows", rows),
            ("siblings", siblings),
            ("root", root),
            ("ood", words(answer)),
        ):
            put(f"tree{i}-{field}.bin", blob)
            rust = path / f"rust-{i}-{field}.bin"
            if rust.is_file():
                assert rust.read_bytes() == blob
        shape["trees"].append(
            {
                "index": i,
                "field": kind,
                "leaf_count": 2**depth,
                "depth": depth,
                "row_bytes": (128 if i == 0 else 384),
                "opened_leaves": len(batch["rows"]),
                "sibling_count": len(siblings) // 32,
                "sibling_bytes": len(siblings),
            }
        )
    data = payload(path)
    trace = bytearray()
    draws = replay(data, trace=trace, profile=profile)
    assert trace == (path / "trace.bin").read_bytes()
    for name, expected in [("rust-low.bin", lw), ("rust-wire.bin", data)]:
        if (path / name).is_file():
            assert (path / name).read_bytes() == expected
    put("shape.json", (json.dumps(shape, indent=2) + "\n").encode())
    put("indices.txt", transcript.index_text(draws, profile).encode())
    put("draws.bin", draws)
    put("transcript-input.bin", data)
    return draws


def source(profile=NORMAL):
    """Keep P3's exact bit transcript with dynamic equality weights."""
    import re

    src = transcript.source(profile=profile)
    src = src.replace(
        "contract P3Transcript {",
        """contract P3NativeTranscript {
    address private immutable ring;
    constructor(address r) {ring=r;}""",
    )
    src = src.replace(
        "require(msg.data.length==3696);",
        """require(msg.data.length==3840);
        (bool ok,bytes memory low)=ring.staticcall(msg.data[440:584]);
        require(ok && low.length==1536);""",
    )
    # Remove the old static basis bytes from the tag pool, then adjust the
    # references to later tags. All fields following the point move 144 bytes.
    before = 32 + len(transcript.COMMIT) + len(transcript.CLAIMS)
    assert src.count(transcript.LOW.hex()) == 1
    src = src.replace(transcript.LOW.hex(), "")

    def tag(m):
        pos = int(m[1])
        if pos == before:
            return "add(low,32)"
        return f"add(tags,{pos - 1536 if pos > before else pos})"

    src = re.sub(r"add\(tags,(\d+)\)", tag, src)

    def calldata(m):
        pos = int(m[2])
        return m[1] + str(pos + 144 if pos >= 440 else pos) + ","

    src = re.sub(r"(calldatacopy\(add\(buf,\d+\),)(\d+),", calldata, src)
    assert src.count("add(low,32)") == 1 and "3840" in src and "584,1536" in src
    return src


def check_evm(path, profile, solc, ring_init):
    from row_effects import local_osaka, transaction_sender, word

    code = json.loads(
        subprocess.check_output(
            [
                solc,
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
            input=source(profile).encode(),
        )
    )
    (contract,) = code["contracts"].values()
    data = payload(path)
    expected = (path / "draws.bin").read_bytes()
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        ring = send(ring_init.read_bytes())["contractAddress"]
        target = send(bytes.fromhex(contract["bin"]) + word(int(ring, 16)))[
            "contractAddress"
        ]

        def view(data):
            return bytes.fromhex(
                rpc("eth_call", {"to": target, "data": "0x" + data.hex()}, "latest")[2:]
            )

        def digest(data):
            return bytes.fromhex(rpc("web3_sha3", "0x" + data.hex())[2:])

        assert view(data) == expected
        for position in (0, 32, 439, 440, 583, 584, 3839):
            changed = bytearray(data)
            changed[position] ^= 1
            out = view(changed)
            assert out != expected and replay(changed, digest, profile=profile) == out
        send(data[:-1], target, False)
        send(data + b"\0", target, False)
        gas = int(send(data, target)["gasUsed"], 16)
        print(
            "P3NativeTranscript",
            path,
            profile.rate,
            len(contract["bin-runtime"]) // 2,
            "runtime bytes",
            gas,
            "gas",
        )


def closing(exe, path, rate):
    subprocess.run(
        [exe, path, str(rate), "ring"],
        check=True,
        env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1"),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixture", type=Path)
    cli.add_argument("--rate", type=int, choices=PROFILES, default=5)
    cli.add_argument(
        "--synthetic",
        action="store_true",
        help="generate a random public table control in a new directory",
    )
    cli.add_argument("--solc", default="solc")
    cli.add_argument(
        "--ring-init",
        type=Path,
        help="creation code for P3NativeRing, to run Osaka controls",
    )
    driver = cli.add_mutually_exclusive_group()
    driver.add_argument("--exe", type=Path)
    driver.add_argument("--rlib", type=Path)
    args = cli.parse_args()
    if not __debug__:
        cli.error("enable assertions")
    if args.synthetic and not (args.exe or args.rlib):
        cli.error("provide --exe or --rlib to generate a synthetic proof")
    with TemporaryDirectory() as tmp:
        exe = compile_runner(args.rlib, Path(tmp)) if args.rlib else args.exe
        if args.synthetic:
            args.fixture.mkdir()
            subprocess.run(
                [exe, args.fixture, str(args.rate), "prove"],
                check=True,
                env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1"),
            )
        export(args.fixture, args.rate)
        if exe:
            closing(exe, args.fixture, args.rate)
        if args.ring_init:
            check_evm(args.fixture, PROFILES[args.rate], args.solc, args.ring_init)
