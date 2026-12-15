"""Exercise a GF320 product sumcheck on public JSP2 bank traces with Plonky3's own fields.

Use the existing native-target p3-binary-field release rlib. No Cargo workspace build.
This does not supply the wiring or full payment verifier.
"""
import argparse
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from row_accumulate import Map, encode
import row_program as ir


def trace(model, root):
    values = ir.source_values(root, model.inputs)
    read = lambda key: (root / f"row-{key}.bin").read_bytes()
    prefix, bind, fs, proof = map(read, ("trace", "bind", "fs", "proof"))
    assert len(bind) == 142312 and len(fs) == 480
    sends = [v for i, v in enumerate(model.outputs[1:]) if i not in (97,521,524,527,530,533,536)]
    ops = model.slice(model.outputs)
    wires = b"".join(struct.pack("<4I", *x) for x in ops)
    indices = b"".join(struct.pack("<2I", v, off) for v,off in zip(sends,ir.sends(),strict=True))
    assert len(indices) == 8 * 571
    return b"".join([
        struct.pack("<5I",len(values),len(model.ops),len(ops),len(prefix),len(proof)),
        wires, struct.pack("<579I",*model.outputs), indices, encode(values),prefix,bind,fs,proof,
    ])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixtures",type=Path,nargs="+")
    cli.add_argument("--rlib",type=Path,required=True)
    cli.add_argument("--reduce",action="store_true")
    cli.add_argument("--sweep",action="store_true")
    args=cli.parse_args()
    if args.reduce:
        import row_pointer_opt
        import row_word_opt
        ir.pointer=lambda:row_pointer_opt.pointer(ir)
        ir.word=row_word_opt.word
    model=Map.payment()
    with TemporaryDirectory() as tmp:
        lib=args.rlib.resolve()
        exe=Path(tmp)/"kernel"
        deps = ["p3_binary_pcs", "p3_keccak", "p3_multilinear_util", "postcard"]
        externs = ["--extern", f"p3_binary_field={lib}"]
        for name in deps:
            dependency, = lib.parent.glob(f"lib{name}-*.rlib")
            externs.extend(["--extern", f"{name}={dependency}"])
        subprocess.run(["rustc","--edition=2024","-C","target-cpu=native","-C","codegen-units=1",
                        "-C","opt-level=1","-L",f"dependency={lib.parent}",
                        *externs,Path(__file__).with_suffix(".rs"),"-o",exe],check=True)
        for root in args.fixtures:
            print(root.name,flush=True)
            subprocess.run([exe]+(["--sweep"] if args.sweep else []),input=trace(model,root),check=True)
