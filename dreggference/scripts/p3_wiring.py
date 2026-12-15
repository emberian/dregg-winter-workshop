"""Project all bank operands onto the committed product rows of p3_wrapper.

The public sources and target words here are fixture oracles. Their derivation,
the rest of JSP2 and a cheap on-chain evaluation of the fixed map are separate.
"""
import argparse
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import row_program as ir
from row_accumulate import Map, encode
import row_pointer_opt
import row_word_opt


N = 8192
OUTPUTS = 579


def indices(form):
    while form:
        bit = form & -form
        yield bit.bit_length()-1
        form ^= bit


def terms(form, vals):
    result = 0
    for i in indices(form):
        result ^= vals[i]
    return result


def rank(rows):
    """Exact elimination on GF2 row bitsets. Also the rank in any binary extension."""
    pivots = {}
    for x in rows:
        while x:
            pos = x.bit_length()-1
            if pos not in pivots:
                pivots[pos] = x
                break
            x ^= pivots[pos]
    return len(pivots)


def pack(forms):
    out = bytearray()
    for form in forms:
        size = form.bit_count()
        out += struct.pack(f"<{size+1}H", size, *indices(form))
    return out


def compile_maps(m):
    # Products are fresh symbols. XORs are symmetric differences, so a wire
    # read twice in one expression cancels. Keep the two operands ordered.
    public = len(m.inputs) + 571
    wires = {i:1<<i for i in range(len(m.inputs))}
    left, right = [], []

    def gate(a,b):
        left.append(a)
        right.append(b)
        return 1 << (public+len(left)-1)

    for dst,kind,a,b in m.slice(m.outputs):
        wires[dst] = gate(wires[a],wires[b]) if kind else wires[a]^wires[b]
    outputs = [wires[i] for i in m.outputs]
    # The first target includes the send dot. Seven non-send slots are
    # present in the 578 weights but have no paired masked send.
    sent = [v for i,v in enumerate(outputs[1:]) if i not in (97,521,524,527,530,533,536)]
    assert len(sent) == 571
    for i,v in enumerate(sent):
        outputs[0] ^= gate(v,1<<(len(m.inputs)+i))
    n = len(left)
    assert n == 7636 and len(outputs) == OUTPUTS
    left += [0]*(N-n)
    right += [0]*(N-n)
    forms = left+right+outputs
    raw = pack(forms)
    total = sum(x.bit_count() for x in forms)
    print(f"equations {len(forms)}, references {total}, fixed bytes {len(raw)}, maximum fan-in {max(x.bit_count() for x in forms)}",flush=True)
    c = [f >> public for f in forms]
    source = [f & ((1 << public)-1) for f in forms]
    combined = [c[i] ^ c[N+i] ^ (c[2*N+i] if i < OUTPUTS else 0) for i in range(N)]
    print("C / source references",sum(x.bit_count() for x in c),sum(x.bit_count() for x in source),
          "ranks",rank(c),rank(source),"C rank at tau=1",rank(combined),flush=True)
    return forms,raw


def packet(m, forms, raw, original, folder, honest):
    proof = (original/"row-proof.bin").read_bytes()
    assert proof == (folder/"packet.bin").read_bytes()
    sends = [int.from_bytes(proof[i:i+40],"little") for i in ir.sends()]
    inputs = ir.source_values(original,m.inputs) + sends
    bind = (original/"row-bind.bin").read_bytes()
    outputs = [int.from_bytes(bind[i:i+40],"little") for i in [984,*range(1040,139752,240)]]
    products = (folder/"products.bin").read_bytes()
    assert len(products) == 7636*120
    columns = [[int.from_bytes(products[i:i+40],"little") for i in range(40*j,len(products),120)] for j in range(3)]
    vals = inputs+columns[2]
    expected = columns[0]+[0]*(N-7636)+columns[1]+[0]*(N-7636)+outputs
    results = [terms(f,vals) for f in forms]
    mismatches = [sum(a!=b for a,b in zip(results[i:j],expected[i:j],strict=True))
                  for i,j in [(0,N),(N,2*N),(2*N,len(forms))]]
    assert (not any(mismatches)) == honest
    print(folder.name,"wrong A, B, outputs",mismatches,flush=True)
    return (struct.pack("<I",int(honest)) + (folder/"root.bin").read_bytes()
            + encode(inputs+outputs) + raw + products + proof)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--rlib",type=Path,required=True)
    cli.add_argument("--original",type=Path,required=True)
    cli.add_argument("--wallet",type=Path,required=True)
    cli.add_argument("--zero",type=Path)
    cli.add_argument("--kernel",type=Path)
    args = cli.parse_args()
    ir.pointer = lambda: row_pointer_opt.pointer(ir)
    ir.word = row_word_opt.word
    m = Map.payment()
    forms,raw = compile_maps(m)
    with TemporaryDirectory() as directory:
        lib = args.rlib.resolve()
        exe = args.kernel.resolve() if args.kernel else Path(directory)/"kernel"
        if not exe.exists():
            flags = ["--extern",f"p3_binary_field={lib}"]
            for d in ("p3_binary_pcs","p3_keccak","p3_multilinear_util","postcard"):
                dep, = lib.parent.glob(f"lib{d}-*.rlib")
                flags += ["--extern",f"{d}={dep}"]
            subprocess.run(["rustc","--edition=2024","-C","codegen-units=1","-C","target-cpu=native",
                            "-C","opt-level=0","-L",f"dependency={lib.parent}",*flags,
                            Path(__file__).with_suffix(".rs"),"-o",exe],check=True)
        for path,honest in [(args.wallet,True),(args.zero,False)]:
            if path is not None:
                subprocess.run([exe],input=packet(m,forms,raw,args.original,path,honest),check=True)
