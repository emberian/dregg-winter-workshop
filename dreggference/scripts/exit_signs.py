"""Test a sign representation of the Exit2 Keccak trace and price one opening.

Synthetic data only. The EVM verifies a random MLE evaluation, without
checking the sign gates, statement, path, masks, or any payment effect.
"""
from itertools import product
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cost_host import Local, blob, local_osaka, sig, word
from p3_native_jaune import lean_slot
from row_program import RC, RHO
from whir_terminal import LEAN, SOURCE, deploy

ROOT = Path(__file__).resolve().parents[2]


def le(n):
    return n.to_bytes(8, "little")


def signs(raw):
    return [1 - 2 * ((b >> i) & 1) for b in raw for i in range(8)]


def chi(a, b, c):
    # Output multiplied by two, avoiding division in the constraint.
    return a * (1 - b + c + b * c)


def balanced(a, b, c, sign, out):
    """Degree five in signed input cells, including the round output."""
    x, y, z = a
    u, v, w = b
    i, j, k = c
    return 2*out*y*z*u*i == sign*x*((u-v*w)*i + (u+v*w)*j*k)


def mux(left, right, selector, out):
    # RHS = right * ((1-selector) + (1+selector)*right*left)
    return balanced((right, 1, 1), (1, selector, 1), (1, right, left), 1, out)


def test_identity():
    # The degree reduction assumes only the inputs are signs. The linear
    # coefficient on out is +/-2, invertible over every odd prime field.
    for left, right, selector in product((-1, 1), repeat=3):
        expected = left if selector == 1 else right
        assert mux(left, right, selector, expected)
        assert not mux(left, right, selector, -expected)
    for t in product((-1, 1), repeat=10):
        a, b, c, sign = t[:3], t[3:6], t[6:9], t[9]
        expected = sign * chi(a[0]*a[1]*a[2], b[0]*b[1]*b[2], c[0]*c[1]*c[2]) // 2
        assert balanced(a, b, c, sign, expected)
        for wrong in (-expected, 0, 2):
            assert not balanced(a, b, c, sign, wrong)


def permutation(message, table):
    assert len(message) in (40, 120, 112, 128)
    state = signs(message + b"\x01" + bytes(134 - len(message)) + b"\x80" + bytes(64))
    assert len(state) == 1600
    for rc in RC:
        columns = [state[i] * state[i+320] * state[i+640] * state[i+960] * state[i+1280]
                   for i in range(320)]
        table.extend(state + columns + [1] * 128)
        # The 1600 theta/rho/pi images are local cubic expressions in
        # committed signs. Never allocate a second table for those images.
        b = [0] * 1600
        for lane, rotation in enumerate(RHO):
            x, y = lane % 5, lane // 5
            target = 64 * (y + 5 * ((2*x + 3*y) % 5))
            for z in range(64):
                left = columns[64*((x-1) % 5) + z]
                right = columns[64*((x+1) % 5) + (z-1) % 64]
                b[target + (z+rotation) % 64] = state[64*lane + z] * left * right
        for i in range(1600):
            row = i // 320 * 320
            state[i] = chi(b[i], b[row + (i+64) % 320], b[row + (i+128) % 320]) // 2
        for i, factor in enumerate(signs(le(rc))):
            state[i] *= factor
    table.extend(state + [1] * 448)
    return bytes(sum((state[i+j] == -1) << j for j in range(8)) for i in range(0, 256, 8))


def trace(host, index=5, requests=None):
    assert index in (4, 5)
    test_identity()
    for x, y, z in product(range(2), repeat=3):
        a, b, c = (1-2*i for i in (x, y, z))
        assert chi(a, b, c) == 2 * (1 - 2 * (x ^ ((1-y) & z)))
    table = []

    def digest(*parts):
        message = b"".join(parts)
        out = permutation(message, table)
        assert out == host.hash(message)
        return out

    def sample(i):
        return host.hash(b"EXIT/KAT", le(i))

    key, asset = sample(1), bytes(32)
    salt, amount = (sample(2), le(739)+le(0)) if index == 5 else (sample(9), le(1)+le(0))
    vault = bytes.fromhex("5fbdb2315678afecb367f032d93f642f64180aa3")
    scope = host.hash(b"EXIT/EVM", le(31337), vault)
    owner = digest(b"EXIT/OWN", key)
    note = digest(b"EXIT/CMT", asset, amount, owner, salt)
    nf = digest(b"EXIT/NUL", scope, key, note, le(index))

    def prior(i):
        return host.hash(b"EXIT/CMT", asset, le(1), le(0), owner, sample(5+i))

    empty = bytes(32)
    root = note
    intermediate = []
    for level in range(16):
        children = [root, empty, empty, empty]
        if level == 0:
            children[:2] = [prior(4), host.hash(b"EXIT/CMT", asset, le(739), le(0), owner, sample(2))]
        elif level == 1:
            children[:2] = [host.hash(*(prior(i) for i in range(4))), root]
        assert children[(index >> (2*level)) & 3] == root
        lo = (index >> (2*level)) & 1
        intermediate.extend(signs(children[lo] + children[2+lo]))
        root = digest(*children)
        empty = host.hash(empty * 4)
    assert len(table) == 19 * 25 * 2048
    assert len(intermediate) == 8192
    table.extend(intermediate)
    assert set(table) == {-1, 1}
    table.extend([1] * ((1 << 20) - len(table)))
    request = scope + root + nf + asset + amount + le(12+index) + le(18) + le(19)
    # Cross-check the public statement against the original browser test
    # vector when supplied, including all 168 bytes.
    if requests is not None:
        requests.append(request)
    if index == 5 and "EXIT_REQUEST" in os.environ:
        assert request == Path(os.environ["EXIT_REQUEST"]).read_bytes()
    controls(table, request, index)
    return bytes((1 - x) // 2 for x in table)


def check_links(table, request):
    """Host checks only. The destination needs transcript binding in a proof."""
    def at(port, last=False):
        start = (25*port + (24 if last else 0))*2048
        return table[start:start + (256 if last else 1600)]

    assert len(request) == 168 and any(request[64:96]) and any(request[128:144])
    assert any(request[144:164]) and not any(request[164:])
    lengths = [40, 120, 112] + [128]*16
    for port, n in enumerate(lengths):
        first = at(port)
        assert all(balanced((1, v, v), (1, 1, 1), (1, 1, 1), 1, 1) for v in first)
        assert first[8*n:] == signs(b"\x01" + bytes(134-n) + b"\x80" + bytes(64))
    owner, note, nf = map(at, range(3))
    assert owner[:64] == signs(b"EXIT/OWN")
    assert note[:448] == signs(b"EXIT/CMT" + request[96:144])
    assert note[448:704] == at(0, True)
    assert nf[:320] == signs(b"EXIT/NUL" + request[:32])
    assert nf[320:576] == owner[64:320]
    assert nf[576:832] == at(1, True)
    assert nf[864:896] == [1]*32
    assert at(2, True) == signs(request[64:96])
    prev = at(1, True)
    for level in range(16):
        children = at(3+level)
        u, v = nf[832+2*level:834+2*level]
        start = 19*25*2048 + 512*level
        for z in range(256):
            left, right = table[start+z], table[start+256+z]
            assert mux(children[z], children[256+z], u, left)
            assert mux(children[512+z], children[768+z], u, right)
            assert mux(left, right, v, prev[z])
        prev = at(3+level, True)
    assert prev == signs(request[32:64])


def check_rounds(table):
    """Read inputs by inverse pi/rho, independently of the forward generator."""
    for port in range(19):
        for r, rc in enumerate(RC):
            start = 2048*(25*port+r)
            a = table[start:start+1600]
            c = table[start+1600:start+1920]
            for i in range(320):
                assert balanced((a[i+640], a[i], a[i+320]), (1, 1, 1),
                                (1, a[i+960], a[i+1280]), 1, c[i])
            for y in range(5):
                for z in range(64):
                    row = []
                    for x in range(5):
                        col = (x+3*y) % 5
                        src = col + 5*x
                        bit = (z-RHO[src]) % 64
                        row.append((a[64*src+bit], c[64*((col-1)%5)+bit],
                                    c[64*((col+1)%5)+(bit-1)%64]))
                    for x in range(5):
                        b0, b1, b2 = row[x], row[(x+1)%5], row[(x+2)%5]
                        sign = -1 if x == y == 0 and (rc >> z) & 1 else 1
                        out = table[start+2048+64*(5*y+x)+z]
                        assert balanced(b0, b1, b2, sign, out)


def controls(table, request, index):
    check_rounds(table)
    check_links(table, request)
    # Column parity, next state, secret domain, index, selected child and owner link.
    for check, pos in [(check_rounds, 1600), (check_rounds, 2048), (check_links, 64),
                       (check_links, 50*2048+832), (check_links, 75*2048+256*(index%4)),
                       (check_links, 25*2048+448), (check_links, 19*25*2048)]:
        prev = table[pos]
        table[pos] = 2 if pos == 64 else -prev
        try:
            if check is check_links:
                check(table, request)
            else:
                check(table)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"missed changed cell {pos}")
        finally:
            table[pos] = prev
    # A different nonzero destination also satisfies the hash equations.
    moved = bytearray(request)
    moved[144] ^= 1
    check_links(table, moved)


EMIT = """
open Dreggference.Evm Dreggference.Evm.WhirKeccak Dreggference.Evm.EvmDsl
def signPlans : List Kat.Profile := [
PLANS]
#guard signPlans.all profileFits
#guard signPlans.all fun p => vkOf p == p.vk
def main (args : List String) : IO Unit := do
  let .ok code := (whirKeccakProgFor signPlans).compile | throw (IO.userError "compile")
  let .ok init := wrapCreationBytecode code | throw (IO.userError "creation")
  IO.println s!"runtime bytes {code.size}"
  IO.FS.writeBinFile args.head! init
"""


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--extra", choices=[4, 5, 6, 7, 8], type=int, default=5)
    cli.add_argument("--pairs", action="store_true", help="pack sign pairs and verify the decoding sumcheck")
    cli.add_argument("--two-notes", action="store_true", help="combine two traces from a single synthetic wallet")
    cli.add_argument("--control", action="store_true", help="also open a trace with a wrong column")
    args = cli.parse_args()
    if args.two_notes:
        args.pairs = True
        if args.extra > 7:
            cli.error("two notes support up to --extra 7")
    if args.extra >= 7 and not args.pairs:
        cli.error("--extra 7 or 8 requires --pairs")
    with TemporaryDirectory(prefix="exit-signs-") as tmp:
        out = Path(tmp)
        with local_osaka() as rpc:
            host = Local(rpc)
            requests = []
            table = trace(host, 5, requests)
            if args.two_notes:
                table += trace(host, 4, requests)
                a, b = requests
                assert a[:64] == b[:64] and a[64:96] != b[64:96] and a[144:] != b[144:]
        print(19*len(requests), "hashes matched loopback Keccak. Sign cells", len(table))
        (out / "signs").write_bytes(table)
        proof_dir = out / "whir"
        env = dict(os.environ, WHIR_EXIT_SIGNS=str(out / "signs"), WHIR_TIER="Johnson106",
                   WHIR_PAIRS=str(int(args.pairs)), WHIR_TUNE=str(args.extra), DSIG_THREADS="2", RAYON_NUM_THREADS="1", LEAN_NUM_THREADS="1")
        capacity = os.getenv("WHIR_CAPACITY", ROOT / "target/debug/examples/whir_capacity")
        subprocess.run([capacity, proof_dir], check=True, env=env)
        meter(out, proof_dir, env, 19 if args.pairs and not args.two_notes else 20, args.control, capacity, table)


def meter(out, proof_dir, env, n, control=False, capacity=None, table=None):
    paired = (proof_dir / "unpack.bin").exists()
    suffix = 40 + 160*n
    plans = (proof_dir / "profiles.txt").read_text()
    assert plans.count("numVars :=") == 1 and f"numVars := {n}," in plans
    source = out / "Signs.lean"
    emitter = EMIT.replace("PLANS", plans)
    code = SOURCE.read_text()
    if paired:
        pair = SOURCE.with_name("ExitSignPair.lean").read_text().replace(
            "import Dreggference.Evm.WhirKeccakVerifier", ""
        )
        code += "\n" + pair
        emitter += """
  let .ok kernel := (ExitSignPair.prog DIMENSION 0x5fbdb2315678afecb367f032d93f642f64180aa3).compile
    | throw (IO.userError "unpack")
  let .ok deployPair := wrapCreationBytecode kernel | throw (IO.userError "unpack init")
  IO.println s!"adapter bytes {kernel.size}"
  IO.FS.writeBinFile (args[1]!) deployPair
  -- A separate counter build, excluded from receipts. Offset 0x600
  -- is between the DSL temporaries and the verifier's variables.
  let mul := { fExtMul with body := seqList [
    st 0x600 (eAdd (ld 0x600) (c 1)), fExtMul.body] }
  let original := whirKeccakProgFor signPlans
  let counted := { original with
    fns := original.fns.set! 0 mul
    main := seqList [decodeArgs, .callFn fnVerify, returnWords [ld 0x600]] }
  let .ok counter := counted.compile | throw (IO.userError "count")
  let .ok countInit := wrapCreationBytecode counter | throw (IO.userError "count init")
  IO.FS.writeBinFile (args[2]!) countInit
"""
    source.write_text(code + emitter.replace("DIMENSION", str(n)))
    with lean_slot():
        subprocess.run(["lake", "env", "lean", "-j1", "-s65536", "--run", source,
                        out / "Signs.init.bin", out / "Pairs.init.bin", out / "Counter.init.bin"], cwd=LEAN, check=True, env=env)
    fixture = (proof_dir / f"n{n}.bin").read_bytes()
    proof = fixture[64:]
    data = sig("verifyReceipt(bytes32,bytes32,bytes)") + fixture[:64] + word(96) + blob(proof)
    with local_osaka() as rpc:
        host = Local(rpc)
        target = deploy(host, out, "Signs")
        assert host.read(target, data) == word(1)
        for at in (4, 36, 132, 132 + 68 + n*40, 131 + len(proof)):
            bad = bytearray(data)
            bad[at] ^= 1
            host.reject(target, bytes(bad))
        host.send("Exit signs opening only", target, data, proof=len(proof))
        print(json.dumps(host.rows[-1]))

        if paired:
            assert target.lower() == "0x5fbdb2315678afecb367f032d93f642f64180aa3"
            check = deploy(host, out, "Pairs")
            counter = deploy(host, out, "Counter")
            products = int.from_bytes(host.read(counter, data), "big")
            assert products > 0
            print("WHIR general Ext5 kernel calls", products)
            combined = data[:132+len(proof)] + (proof_dir / "unpack.bin").read_bytes()
            assert host.read(check, combined) == word(1)
            for at in [0, 36, 132, 200, 200+40*n, len(combined)-suffix, len(combined)-suffix+40,
                       len(combined)-1520, len(combined)-1]:
                bad = bytearray(combined)
                bad[at] ^= 1
                host.reject(check, bytes(bad))
            host.reject(check, combined[:-1])
            host.reject(check, combined + b"\0")
            host.send("Paired reading + opening", check, combined, proof=len(proof)+suffix)
            print(json.dumps(host.rows[-1]))
        if control:
            wrong = bytearray(table)
            wrong[len(table) - (1 << 20) + 1600] ^= 1  # First column parity, rejected in controls().
            (out / "signs").write_bytes(wrong)
            subprocess.run([capacity, out / "wrong"], check=True, env=env)
            other = (out / "wrong" / f"n{n}.bin").read_bytes()
            assert other[:32] == fixture[:32] and other[32:64] != fixture[32:64]
            other_data = data[:4] + other[:64] + word(96) + blob(other[64:])
            assert host.read(target, other_data) == word(1)
            if paired:
                other_combined = other_data[:132+len(other)-64] + (out / "wrong/unpack.bin").read_bytes()
                assert host.read(check, other_combined) == word(1)
                host.reject(check, combined[:-suffix] + other_combined[-suffix:])
            print("Opening verified on a different commitment to an inconsistent trace")


if __name__ == "__main__":
    main()
