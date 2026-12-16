"""Compare the Lean tree projection to actual captured SHA inputs.

Run from the workshop root with python3 -B dreggference/scripts/bank_gate/check_bank_footer.py.
The finite oracle contains the exact SHA-256 evaluations from the reference
openings, not a verified SHA-256 primitive.
"""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from bank_footer import HERE, ROOT

sys.path.insert(0, str(ROOT / "consensus/research/bank"))
import footer


def vector(w):
    """Construct a finite map from visible serialized preimages to their prefixes."""
    f = w["footer"]
    slot, version = w["slot"], w["version"]
    block = bytes.fromhex(w["block"])
    bank, last, _ = footer.extract(slot, version, block, f)
    rows = []
    roots = list(map(bytes.fromhex, f["prefix"]))
    n = len(roots) + 3
    start = (n-2)*32
    prev, _ = footer.packet_root(slot, version, start-1, f["shreds"][0], 0x40)
    roots.append(prev[:20])
    prior = roots.copy()
    parent = struct.pack("<Q", f["parent"][0]) + bytes.fromhex(f["parent"][1])

    def val(b):
        return str(int.from_bytes(b[:20], "big"))

    def data(b):
        return "(ByteArray.mk #[" + ",".join(map(str, b)) + "])"

    def pair(a, b):
        h = footer.pair(a, b)
        rows.append(f"(.node {val(a)} {val(b)}, {val(h)})")
        return h

    shreds = []
    paths = []
    for i, content in [(1, bank), (3, last)]:
        header, body, tail = map(bytes.fromhex, f["shreds"][i])
        assert body[14:46] == content if i == 1 else body[16:48] == content
        leaf = header + body.ljust(963 if header[0] == 0x96 else 899, b"\0") + tail[:32]
        root = footer.h(b"\x00SOLANA_MERKLE_SHREDS_LEAF" + leaf)
        shreds.append(data(leaf))
        rows.append(f"(.shred {data(leaf)}, {val(root)})")
        path = [tail[i:i+20] for i in range(32, 152, 20)]
        for sibling in path:
            root = pair(root, sibling)
        paths.append(path)
        roots.append(root)
    link = footer.h(parent + struct.pack("<I", n))
    rows.append(f"(.link {n} {data(parent)}, {val(link)})")
    roots.append(link)
    while len(roots) > 1:
        if len(roots) & 1:
            roots.append(roots[-1])
        roots = [pair(a, b) for a, b in zip(roots[::2], roots[1::2])]
    assert roots == [block]

    def seq(bs):
        return "(fun i => (#[" + ",".join(map(val, bs)) + "] : Array Digest)[i]?.getD 0)"

    return f"""
def witness : View :=
  ⟨{n}, by decide, {data(parent)}, {seq(prior)},
   {shreds[0]}, {shreds[1]}, {seq(paths[0])}, {seq(paths[1])}⟩
def calls : List (Input × Digest) := [{','.join(rows)}]
def query (a : Input) : Option Digest := (calls.find? fun x => x.1 == a).map Prod.snd
def oracle (a : Input) : Digest := (query a).getD 0
#guard (inputs oracle (tree witness)).all (fun a => (query a).isSome)
#guard digest oracle (tree witness) == {val(block)}
"""


def main():
    import gzip
    import json
    with gzip.open(ROOT / "consensus/agave/changes.json.gz") as f:
        cases = json.load(f)
    cases["archived"] = dict(slot=footer.SLOT, version=footer.VERSION,
                             block=footer.BLOCK.hex(), footer=json.loads(footer.WITNESS.read_text()))
    src = (HERE / "BankFooter.lean").read_text() + "\nopen BankFooter\n"
    for i, w in enumerate(cases.values()):
        src += f"namespace Case{i}\n" + vector(w) + f"end Case{i}\n"
    with tempfile.TemporaryDirectory() as work:
        file = Path(work) / "Check.lean"
        file.write_text(src)
        subprocess.run(["lean", "+leanprover/lean4:v4.37.0-rc2", "-j2", file], check=True, cwd=work,
                       env=dict(os.environ, LEAN_NUM_THREADS="2"))
    print("Agave tree prefix agreement on", len(cases), "blocks/openings")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    main()
