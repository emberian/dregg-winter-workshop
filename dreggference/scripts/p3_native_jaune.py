"""Link the entire DirectP3Lab circuit in one Lean EvmDsl run.

Only public circuit constants, the WHIR schedule and local CREATE addresses
enter the compiler. The prover supplies none of the verifier's programs.
"""

import os
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

import p3_native_ordinary as ordinary
from p3_native_air import hash256, key

LEAN = Path(__file__).resolve().parents[1] / "lean"
EVM = LEAN / "Dreggference/Evm"
NAMES = (
    "ring",
    "transcript",
    "merkle",
    "fold",
    "constraints",
    "pcs",
    "regular",
    "book",
    "ordinary",
    "air",
    "router",
)


JOINT = ("project", "combined", "joint", "axis", "wiring")


def schedule(book):
    raw, constant, matrix, bits = ordinary.program()
    n = ordinary.compile_map()[0]
    tape, constant, matrix = ordinary.scheduled(raw, n, bits, constant, matrix)
    slots = n + len(raw) // 4
    assert ordinary.REG_BASE == 261
    assert (ordinary.REG_BASE + slots) * 32 <= 0x30000
    assert len(tape) <= 0x6000 and (max(bits) + 1 + ordinary.REG_BASE) * 32 <= 0x5000
    words = [
        int.from_bytes(tape[i : i + 32].ljust(32, b"\0"), "big")
        for i in range(0, len(tape), 32)
    ]
    fields = [
        len(tape),
        int.from_bytes(hash256(tape), "big"),
        n,
        4 * (max(bits) + 1 - n),
        slots,
        bits[0],
        bits[32],
        constant,
        matrix,
    ]
    return (
        f"P3NativeOrdinary.book {len(tape)} {words}",
        f"P3NativeOrdinary.prog {book} ⟨{', '.join(map(str, fields))}⟩",
    )


@contextmanager
def lean_slot():
    gate = Path("/tmp/dww-jaune-slot")
    deadline = time.monotonic() + 240
    while True:
        try:
            gate.mkdir()
            break
        except FileExistsError:
            if time.monotonic() > deadline:
                raise TimeoutError(f"busy Lean emitter {gate}")
            time.sleep(0.25)
    try:
        yield
    finally:
        gate.rmdir()


def compile_programs(names, specs):
    """Read the current sources and reuse existing DSL / Jaune artifacts."""
    imports = set()
    blocks = []
    for name in names:
        lines = (EVM / (name + ".lean")).read_text().splitlines()
        for line in lines:
            if line.startswith("import "):
                if line.split(".")[-1] not in names:
                    imports.add(line)
            else:
                blocks.append(line)
    outputs = [f'  emit dir "{name}" ({expr})' for name, expr in specs.items()]
    with TemporaryDirectory(prefix="direct-jaune-") as path:
        root = Path(path)
        runner = root / "Emit.lean"
        runner.write_text(
            "\n".join(sorted(imports) + blocks)
            + """
open Dreggference.Evm
private def emit (dir name : String) (p : EvmProg) : IO Unit := do
  let code ← match p.compile with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"{name}: {e}")
  let .ok init := wrapCreationBytecode code | throw (IO.userError name)
  IO.println s!"{name}: {code.size} bytes"
  IO.FS.writeBinFile s!"{dir}/{name}.bin" init
  IO.FS.writeBinFile s!"{dir}/{name}.runtime" code
def main (args : List String) : IO Unit := do
  let dir := args.head!
"""
            + "\n".join(outputs)
            + "\n"
        )
        with lean_slot():
            subprocess.run(
                ["lake", "env", "lean", "-j1", "-s65536", "--run", runner, root],
                cwd=LEAN,
                env=dict(os.environ, DSIG_THREADS="2", LEAN_NUM_THREADS="1"),
                check=True,
                stdout=sys.stderr,
            )
        return {
            k: (
                (root / (k + ".bin")).read_bytes(),
                (root / (k + ".runtime")).read_bytes(),
            )
            for k in specs
        }


def bundle(
    profile,
    folded,
    pool,
    addresses,
    *,
    joint=False,
    width=8,
    delivery=False,
    salted=False,
    chain_id=31337,
    include_vault=False,
    quote=False,
    atomic=False,
):
    if chain_id != 31337 and not (
        chain_id == 11155111 and salted and delivery and folded and not joint
    ):
        raise ValueError("only standalone S03 delivery is available on Sepolia")
    links = [int(a, 16) for a in [pool, *addresses]]
    if any(not 0 < a < 2**160 for a in links) or len(set(links)) != len(links):
        raise ValueError("invalid local deployment addresses")
    pool, ring, _, _, _, _, pcs, regular, book, ordinary_addr, air, _ = links[
        : 1 + len(NAMES)
    ]
    schedule_args = (profile.depths[0], *profile.counts)
    schedule_text = " ".join(map(str, schedule_args))
    vk = int.from_bytes(key(profile, folded, salted=salted), "big")
    book_prog, wire_prog = schedule(book)
    params = ", ".join(map(str, (*schedule_args, *links[1:6])))
    mode = str(folded).lower()
    rate = profile.rate
    programs = {
        "ring": f"P3NativeRing.prog {mode}",
        "transcript": f"P3NativeTranscript.prog {rate} {ring}",
        "merkle": f"P3Merkle.scheduled {schedule_text}",
        "fold": f"P3NativeFold.prog {rate}",
        "constraints": f"P3NativeConstraints.prog {rate}",
        "pcs": f"P3NativePCS.prog ⟨{mode}, {params}⟩ false",
        "regular": "P3NativeRegular.prog",
        "book": book_prog,
        "ordinary": wire_prog,
        "air": f"P3NativeAir.prog {vk} {regular} {ordinary_addr}",
        "router": f"NativePayment.prog ⟨{pool}, {air}, {pcs}, {vk}⟩",
    }
    assert tuple(programs) == NAMES
    names = [
        "P3Wide",
        "P3NativeRing",
        "P3NativeTranscript",
        "P3Merkle",
        "P3NativeFold",
        "P3NativeConstraints",
        "P3NativePCS",
        "P3NativeRegular",
        "P3NativeOrdinary",
        "P3NativeAir",
        "NativePayment",
    ]
    registry = 0
    if joint:
        from p3_joint import graph

        if not folded or width not in (8, 16):
            raise ValueError("folded profile and supported width required")
        prep, combined, both, axis, registry = links[1 + len(NAMES) :]
        digest = int.from_bytes(graph()[3], "big")
        names.extend(["P3BatchAxis", "P3WiringBook"])
        programs.update(
            {
                "project": wire_prog.replace("Ordinary.prog", "Ordinary.project"),
                "combined": wire_prog.replace("Ordinary.prog", "Ordinary.combined"),
                "joint": f"P3NativeRegular.joint {combined}",
                "axis": f"P3BatchAxis.prog {width.bit_length() - 1} {digest} {prep} {both}",
                "wiring": f"P3WiringBook.prog {axis} {str(width == 16).lower()}",
                "air": f"P3NativeAir.linked {vk} {regular} {ordinary_addr} {registry}",
                "router": f"NativePayment.linked ⟨{pool}, {air}, {pcs}, {vk}⟩ true",
            }
        )
        assert tuple(programs) == NAMES + JOINT
    if delivery:
        programs["router"] = (
            f"NativePayment.configured ⟨{pool}, {air}, {pcs}, {vk}⟩ {str(joint).lower()} true"
        )
    if salted:
        if not delivery or not folded:
            raise ValueError("S03 requires folded delivery")
        programs.update(
            {
                "transcript": f"P3NativeTranscript.profile {rate} {ring} {vk}",
                "merkle": f"P3Merkle.profile true {schedule_text}",
                "pcs": f"P3NativePCS.profile true ⟨{mode}, {params}⟩ false",
                "air": f"P3NativeAir.profile true {vk} {regular} {ordinary_addr} {registry}",
                "router": f"NativePayment.saltedDelivery ⟨{pool}, {air}, {pcs}, {vk}⟩ {str(joint).lower()}",
            }
        )
    if quote:
        if chain_id != 31337 or not (salted and delivery and folded) or joint or include_vault or rate != 8:
            raise ValueError("quotes require local, unbatched rate-8 S03 and the multi-asset vault")
        programs["router"] = f"NativePayment.saltedQuote ⟨{pool}, {air}, {pcs}, {vk}⟩"
    if chain_id == 11155111:
        programs["router"] = f"NativePayment.sepoliaDelivery ⟨{pool}, {air}, {pcs}, {vk}⟩"
    if atomic:
        if chain_id != 31337 or joint or quote or not (include_vault and delivery and salted and folded):
            raise ValueError("atomic publication requires standalone local S03 delivery")
        programs["router"] = f"NativePayment.atomicDelivery ⟨{pool}, {air}, {pcs}, {vk}⟩"
    if include_vault:
        if joint or not salted:
            raise ValueError("payment vault requires standalone S03 delivery")
        programs["vault"] = "NativePayment.paymentVault"
    programs = compile_programs(names, programs)
    return [
        {"name": name, "init": "0x" + code.hex(), "runtime": "0x" + runtime.hex()}
        for name, (code, runtime) in programs.items()
    ]


if __name__ == "__main__":
    import json

    if sys.argv[1:] != ["--quote-token"]:
        raise SystemExit("Use --quote-token for the local trade asset")
    token = compile_programs(["QuoteTestToken"], {"token": "QuoteTestToken.prog"})[
        "token"
    ]
    print(json.dumps(["0x" + part.hex() for part in token]))
