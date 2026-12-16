"""Check every byte on private Osaka against blake3. Run from workshop root.

Install consensus/agave/requirements.txt, or set BLAKE3_RLIB to a local
blake3 rlib built by the current Rust toolchain with its deps alongside.
"""
import gzip
import json
import os
import re
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from row_effects import compile_control, local_osaka, sig, transaction_sender, word


def reference(work):
    if "BLAKE3_RLIB" not in os.environ:
        from blake3 import blake3
        return lambda data: blake3(data).digest(2048)
    lib = Path(os.environ["BLAKE3_RLIB"]).resolve()
    source = work / "reference.rs"
    source.write_text("""
use std::io::{Read, Write};
fn main() {
    let mut data = Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    let mut output = [0; 2048];
    blake3::Hasher::new().update(&data).finalize_xof().fill(&mut output);
    std::io::stdout().write_all(&output).unwrap();
}
""")
    exe = work / "reference"
    sp.run(["rustc", "--edition=2021", "--extern", f"blake3={lib}", "-L",
            f"dependency={lib.parent}", str(source), "-o", str(exe)], check=True)
    return lambda data: sp.check_output([exe], input=data)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    source = (HERE / "AccountXof.sol").read_text()
    laws = (HERE / "AccountXof.lean").read_text()
    # Connect the lane lemmas to the mask literals actually being compiled.
    for n in (16, 12, 8, 7):
        k = sum(1 << (40*i) for i in range(6))
        lo = k * (2**(32-n)-1)
        hi = k * (2**32-2**(32-n))
        x = "D" if n in (16, 8) else "B"
        assert f"and(shr({n},{x}),{hex(lo)})" in source
        assert f"and(shl({32-n},{x}),{hex(hi)})" in source
        assert f"rot x {n} {hex(lo)} {hex(hi)}" in " ".join(laws.split())
    permutation = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
    order = bytes(8*i for i in range(16))
    tables = re.findall(r"case (\d+) \{ order:=0x([0-9a-f]+) \}", source)
    assert len(tables) == 7
    for i, (idx, table) in enumerate(tables):
        assert int(idx) == i and bytes.fromhex(table) == order
        order = bytes(order[k] for k in permutation)
    code = compile_control(source, "AccountXof")
    digest = sig("digest(bytes)")
    chunk = sig("chunk(bytes,uint64)")
    bulk = sig("chunks4(bytes,uint64)")
    parent = sig("compress(bytes32,bytes,uint64,uint32,uint32)")
    expand = sig("expand(bytes32,bytes,uint32,uint32)")
    iv = bytes.fromhex("67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b")
    buf = bytes(i % 251 for i in range(8192))

    def dynamic(b):
        # Nonzero adjacent bytes must not leak into the padded final block.
        return word(len(b)) + b + b"\xab" * (-len(b) % 32)

    with TemporaryDirectory() as tmp, local_osaka() as rpc:
        xof = reference(Path(tmp))
        send = transaction_sender(rpc)
        creation = send(code)
        to = creation["contractAddress"]
        print("init_bytes", len(code), "deploy_gas", int(creation["gasUsed"], 16))

        def check(data, name=None):
            r = rpc("eth_call", {"to": to, "data": "0x"+data.hex()}, "latest")
            if name:
                print(name, int(send(data, to)["gasUsed"], 16))
            return bytes.fromhex(r[2:])

        def full(b, name=None):
            assert check(digest + word(32) + dynamic(b), name) == word(32)+word(2048)+xof(b)

        for n in (0, 1, 31, 32, 33, 63, 64, 65, 127, 128, 129, 174, 1023, 1024):
            full(buf[:n])
        full(bytes([255])*1024)
        with gzip.open(ROOT / "consensus/agave/changes.json.gz") as f:
            records = json.load(f)
        markers = 0
        for name in ("fill.json", "credit.json", "expire.json"):
            for row in records[name]["changes"]:
                image = row["new"]
                if image is None or len(image["data"]) != 202:
                    continue
                b = (image["lamports"].to_bytes(8,"little") + bytes.fromhex(image["data"])
                     + bytes([image["executable"]]) + bytes.fromhex(image["owner"]+row["key"]))
                full(b, name)
                markers += 1
        assert markers == 4

        # Check every SIMD lane against the scalar API, then independently
        # check the composed tree against the full upstream XOF.
        cvs = []
        for start in (0, 4):
            b = buf[start*1024:][:4096]
            got = check(bulk + word(64) + word(start) + dynamic(b), "chunks4")
            for i in range(4):
                cv = check(chunk + word(64)+word(start+i)+dynamic(b[i*1024:][:1024]),
                           "chunk" if i == 0 else None)
                assert cv == got[i*32:][:32]
                cvs.append(cv)
        while len(cvs) > 2:
            cvs = [check(parent + iv + word(160)+word(0)+word(64)+word(4)
                         + dynamic(a+b)) for a,b in zip(cvs[::2], cvs[1::2], strict=True)]
        got = check(expand + iv + word(128)+word(64)+word(4)+dynamic(b"".join(cvs)), "expand")
        assert got == word(32)+word(2048)+xof(buf)
        for bad in (digest + word(32)+dynamic(buf[:1025]),
                    bulk + word(64)+word(0)+dynamic(buf[:4095]),
                    bulk + word(64)+word(2**32-3)+dynamic(buf[:4096]),
                    parent + iv + word(160)+word(0)+word(64)+word(8)+dynamic(buf[:64])):
            send(bad, to, success=False)
        print("15 boundary inputs, 4 Agave markers, 8-chunk tree and 4 refusals passed")


if __name__ == "__main__":
    main()
