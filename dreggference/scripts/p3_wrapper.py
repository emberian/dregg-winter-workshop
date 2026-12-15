"""Exercise a GF320 product sumcheck on public JSP2 bank traces with Plonky3's own fields.

Use the existing native-target p3-binary-field release rlib. No Cargo workspace build.
This does not supply the wiring or full payment verifier.
"""

import argparse
import json
import os
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import row_program as ir
from p3_profile import NORMAL, PROFILES
from row_accumulate import Map, encode


def trace(model, root):
    values = ir.source_values(root, model.inputs)
    read = lambda key: (root / f"row-{key}.bin").read_bytes()
    prefix, bind, fs, proof = map(read, ("trace", "bind", "fs", "proof"))
    assert len(bind) == 142312 and len(fs) == 480
    sends = [
        v
        for i, v in enumerate(model.outputs[1:])
        if i not in (97, 521, 524, 527, 530, 533, 536)
    ]
    ops = model.slice(model.outputs)
    wires = b"".join(struct.pack("<4I", *x) for x in ops)
    indices = b"".join(
        struct.pack("<2I", v, off) for v, off in zip(sends, ir.sends(), strict=True)
    )
    assert len(indices) == 8 * 571
    return b"".join(
        [
            struct.pack(
                "<5I", len(values), len(model.ops), len(ops), len(prefix), len(proof)
            ),
            wires,
            struct.pack("<579I", *model.outputs),
            indices,
            encode(values),
            prefix,
            bind,
            fs,
            proof,
        ]
    )


def export_shape(root, *, direct_words=False, profile=NORMAL):
    """Split the verified opening into raw unframed LE inputs for the EVM tests."""
    # p3_words.rs writes the verified scalar separately from opening.json.
    if direct_words:
        if (root / "tensor.bin").exists():
            raise ValueError("mixed bit and word exports")
        if (root / "value.bin").stat().st_size != 24:
            raise ValueError("expected the direct-word kernel's 24-byte scalar")
    decoded = json.loads((root / "opening.json").read_text())
    proof = decoded if direct_words else decoded["opening"]
    cap = (root / "root.bin").read_bytes()
    assert len(cap) == 33 and cap[0] == 1
    initial = [list(cap[1:])]
    rounds = proof["rounds"]
    assert len(rounds) == 2
    caps = [initial, *[r["commitment"]["cap"] for r in rounds]]
    openings = [r["openings"] for r in rounds] + [proof["final_openings"]]
    ood = [proof["initial_ood_answers"]] + [r["ood_answers"] for r in rounds]
    sums = (
        [proof["initial_sumcheck"]]
        + [r["sumcheck"] for r in rounds]
        + [proof["final_sumcheck"]]
    )

    def words(seq):
        if isinstance(seq, int):
            return struct.pack("<Q", seq)
        return b"".join(words(v) for v in seq)

    def hashes(seq):
        assert all(len(x) == 32 for x in seq)
        return b"".join(bytes(x) for x in seq)

    def write(name, data):
        (root / (name + ".bin")).write_bytes(data)

    shape = {
        "product_rows": (root / "products.bin").stat().st_size // 120,
        "padded_rows": 8192,
        "scalar_bytes": 24,
        "product_rounds": 13,
        "pcs_opening_bytes": (root / "opening.bin").stat().st_size,
        "pcs_security_parameter": 104,
        "log_inverse_rate": profile.rate,
        "first_reduction": 2,
        "sumcheck_folds": [len(s["polynomial_evaluations"]) for s in sums],
        "ood_counts": [len(v) for v in ood],
        "final_coefficients": len(proof["final_poly"][0]),
        "indices": "Derive from the challenger. No indices are carried by the proof.",
        "encoding": "Each GF64 is a u64 LE. GF192 is three consecutive GF64s. Hashes are raw 32 bytes.",
        "trees": [],
    }
    assert shape["sumcheck_folds"] == [4, 4, 4, 5]
    if direct_words:
        shape["direct_words"] = True
    else:
        assert len(decoded["reduction"]["claims"]) == 1
        (tensor,) = decoded["reduction"]["claims"]
        assert tensor["successor"] is None and len(tensor["tensor"]) == 192
        write("tensor", words(tensor["tensor"]))
    write("final-poly", words(proof["final_poly"][0]))
    for i, s in enumerate(sums):
        assert not s["pow_witnesses"]
        write(f"pcs-sumcheck{i}", words(s["polynomial_evaluations"]))
    for i, (cap, query, values, depth) in enumerate(
        zip(caps, openings, ood, profile.depths, strict=True)
    ):
        ((kind, batch),) = query.items()
        width = {"Base": 8, "Extension": 24}[kind]
        rows = batch["rows"]
        siblings = batch["proof"]["sibling_hashes"]
        raw = words(rows)
        assert (
            len(cap) == 1
            and len(rows) == profile.counts[i]
            and all(len(r) == 16 for r in rows)
        )
        assert len(raw) == len(rows) * 16 * width
        prefix = f"tree{i}-"
        write(prefix + "root", hashes(cap))
        write(prefix + "rows", raw)
        write(prefix + "siblings", hashes(siblings))
        write(prefix + "ood", words(values))
        shape["trees"].append(
            {
                "index": i,
                "field": kind,
                "leaf_count": 2**depth,
                "depth": depth,
                "cap_length": len(cap),
                "row_bytes": 16 * width,
                "opened_leaves": len(rows),
                "sibling_count": len(siblings),
                "sibling_bytes": 32 * len(siblings),
            }
        )
    (root / "shape.json").write_text(json.dumps(shape, indent=2) + "\n")


def compile_kernel(lib, exe):
    deps = [
        "p3_binary_pcs",
        "p3_keccak",
        "p3_multilinear_util",
        "postcard",
        "serde_json",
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
            "-C",
            "opt-level=1",
            "-L",
            f"dependency={lib.parent}",
            *externs,
            Path(__file__).with_suffix(".rs"),
            "-o",
            exe,
        ],
        check=True,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixtures", type=Path, nargs="*")
    cli.add_argument("--rlib", type=Path)
    cli.add_argument("--reduce", action="store_true")
    cli.add_argument("--sweep", action="store_true")
    cli.add_argument("--rate", type=int, choices=PROFILES, default=5)
    args = cli.parse_args()
    if args.rate != 5 and "P3_EXPORT" not in os.environ:
        cli.error("--rate changes the export profile only")
    external = os.getenv("P3_PRODUCT_ROWS") is not None
    if external != ("P3_PACKET" in os.environ) or external == bool(args.fixtures):
        cli.error("supply either browser exports or P3_PRODUCT_ROWS and P3_PACKET")
    if external and (args.reduce or "P3_EXPORT" not in os.environ):
        cli.error("raw products need P3_EXPORT and no --reduce")
    if "P3_EXPORT" in os.environ and (len(args.fixtures) > 1 or args.sweep):
        cli.error("export only one case per run")
    if args.reduce:
        import row_pointer_opt
        import row_word_opt

        ir.pointer = lambda: row_pointer_opt.pointer(ir)
        ir.word = row_word_opt.word
    model = None if external else Map.payment()
    with TemporaryDirectory() as tmp:
        exe = Path(os.environ.get("P3_KERNEL", Path(tmp) / "kernel")).resolve()
        if not exe.exists():
            if not args.rlib:
                cli.error("--rlib is required to build the driver")
            compile_kernel(args.rlib.resolve(), exe)
        if external:
            subprocess.run([exe, str(args.rate)], check=True)
        for root in args.fixtures:
            print(root.name, flush=True)
            subprocess.run(
                [exe, str(args.rate)] + (["--sweep"] if args.sweep else []),
                input=trace(model, root),
                check=True,
            )
        if "P3_EXPORT" in os.environ:
            export_shape(Path(os.environ["P3_EXPORT"]), profile=PROFILES[args.rate])
