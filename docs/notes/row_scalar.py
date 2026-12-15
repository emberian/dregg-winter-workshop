"""Run python3 -B docs/notes/row_scalar.py with joined-row.md fixtures.

Arithmetic only. Rust Y, h and row challenges from the same spend.
Compare eager, deferred and split GF320 dots. The split path can run on
24 terms (three aligned evaluateY octets) at once. All consume the same
pre-spread inputs by default. The default arithmetic control preloads
all pairs, excluding memory expansion, h construction, transcript work
and conversions.

Pass --stream /path/to/fixture [...] to instrument the existing
RowQuotient.evaluateY at each readWire, before its destructive butterfly.
Compare 24 and 456 retained expanded pairs, including input conversions,
memory expansion and quotient verification in each gas measurement.
The expanded pair workspace is 23,040 or 437,760 bytes. The packed input
arrays, basis, quotient and other verifier scratch remain additional.
On the local transfer fixture this took 7,990,051 vs 8,795,039 gas with
Solc 0.8.30. The Standard128 fixture took 8,235,386 vs 9,077,432 gas.
These figures exclude h construction, hint generation, fixture loading,
the outer proof and the separate negative test. No vault action runs.

Rust bind also absorbs 2,890 (u64, Ext320) pairs on this schedule, or
138,720 internal bytes before eta. Derive and reuse that contiguous
buffer after absorption in a future shared verifier. The isolated
quotient harness owns no such buffer. Python and Forge check the five scalar
updates with the exported challenges. This does not derive the challenges
or the starting scalar on chain. Set ROW_FIXTURES to the Rust output path.
"""
from functools import reduce
from pathlib import Path
from shutil import copy
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'dreggference/scripts'))
from native_basis import add, product, transport, ZERO
from quotient_full import arithmetic
from test_tower_wire import layout
from tower_fold import EVM, M, product as prod_source, xor


def data(root=None, stream=False):
    import os
    root = root or Path(os.getenv('ROW_FIXTURES', EVM / 'test/fixtures'))
    def decode(buf):
        return [tuple(map(transport, words)) for words in iter_unpack('<5Q', buf)]
    y = decode((root / 'row-y.bin').read_bytes())
    scalar = decode((root / 'row-scalar.bin').read_bytes())
    fs = (root / 'row-fs.bin').read_bytes()
    assert len(scalar) == 518 and len(y) == 456
    sigma, challenges, h = scalar[0], scalar[1:6], scalar[6:]
    messages = decode(fs[72:72+400])
    for r, c0, c2 in zip(challenges, messages[::2], messages[1::2], strict=True):
        sigma = add(c0, product(r, add(add(sigma, c2), product(r, c2))))
    reduced = h[:72] + h[128:]
    expected = reduce(add, map(product, y[:72] + [ZERO]*56 + y[72:], h))
    assert expected == sigma
    assert expected == reduce(add, map(product, y, reduced))
    assert expected != reduce(add, map(product, y, h))
    if stream:
        from row_quotient import pack_tower
        raw = (root / 'row-scalar.bin').read_bytes()[6*40:]
        return raw[:72*40] + raw[128*40:] + pack_tower(sigma)
    rounds = [v for triple in zip(challenges, messages[::2], messages[1::2], strict=True)
              for v in triple]
    return b''.join(x.to_bytes(8, 'big') for a in y + reduced + [scalar[0]] + rounds for x in a)


def split_prod():
    # Three passes per tower slice. Keep five unreduced products on the
    # stack per pass. Distribute diagonals and reduce Y only after summing.
    ops = ["function split(y,h,end,out,scratch) {"]
    coeffs = [[] for _ in range(9)]
    for delta in range(3):
        ops.append("{")
        ops.extend(f"let c{i} := 0" for i in range(5))
        ops.append("for {let p := y let q := h} lt(p,end) {p := add(p,480) q := add(q,480)} {")
        for i in range(5):
            j = (i+delta) % 5
            def load(base):
                x = f"mload(add({base},{i*32}))"
                return f"xor({x},mload(add({base},{j*32})))" if delta else x
            ops.append(f"c{i} := xor(c{i},mulmod({load('p')},{load('q')},{M}))")
            coeffs[i+j].append(f"mload(add(scratch,{32*(5*delta+i)}))")
            if delta:
                coeffs[i+j].extend([f"d{i}", f"d{j}"])
        ops.append("}")
        ops.extend(f"mstore(add(scratch,{32*(5*delta+i)}),c{i})" for i in range(5))
        ops.append("}")
    ops.extend(f"let d{i} := mload(add(scratch,{32*i}))" for i in range(5))
    for i in reversed(range(5,9)):
        ops.append(f"let k{i} := {xor(coeffs[i])}")
        coeffs[i-5].append(f"k{i}")
        coeffs[i-3].append(f"k{i}")
    ops.extend(f"mstore(add(out,{32*i}),xor(mload(add(out,{32*i})),{xor(coeffs[i])}))" for i in range(5))
    return " ".join(ops) + " }"


def test_source():
    # prod emits 5 GF32 results. Accumulate the coefficients by XOR, not
    # integer addition. Taking each byte's parity commutes with XOR for
    # arbitrary dot lengths. No accumulated result feeds another product
    # until combine masks it. This does not apply to dependent Horner steps.
    acc = prod_source().replace('function prod(', 'function acc(')
    for off in range(0, 160, 32):
        old = f'mstore(add(out,{off}),'
        start = acc.index(old) + len(old)
        stop = acc.index(') ', start)
        acc = acc[:start] + f'xor(mload(add(out,{off})),' + acc[start:stop] + ')' + acc[stop:]
    finish = ' '.join(f'combine(add(dst,{i}),add(zero,{i}),add(tmp,{i}))'
                      for i in range(0, 160, 32))
    return f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {{function readFileBinary(string calldata path) external view returns(bytes memory);}}
contract Dot {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k,uint v);
    function test_dot() public {{
      bytes memory data = vm.readFileBinary("test/fixtures/dot.bin");
      uint updateGas;
      uint eager;
      uint lazy;
      uint splitGas;
      uint blockGas;
      uint workspaceEnd;
      assembly ("memory-safe") {{
        {layout()}
        {arithmetic()}
        {acc}
        {split_prod()}
        function check(dst,expected) {{
          for {{let i := 0}} lt(i,480) {{i := add(i,32)}} {{
            if xor(mload(add(dst,i)),mload(add(expected,i))) {{revert(0,0)}}
          }}
        }}
        let y := mload(0x40)
        let h := add(y,mul(456,480))
        let expected := add(h,mul(456,480))
        let tmp := add(expected,mul(16,480))
        let dst := add(tmp,480)
        let zero := add(dst,480)
        workspaceEnd := add(zero,480)
        mstore(0x40,workspaceEnd)
        let src := add(data,32)
        for {{let d := y}} lt(d,tmp) {{d := add(d,480)}} {{
          for {{let i := 0}} lt(i,160) {{i := add(i,32)}} {{
            let x := shr(192,mload(src))
            storePair(add(d,i),spread(x),spread(shr(32,x)))
            src := add(src,8)
          }}
        }}
        calldatacopy(tmp,calldatasize(),1440)
        // Evolve the starting claim in place, then compare every dot
        // implementation against that independently calculated value.
        function update(cur,end,scratch) {{
          for {{let r := add(cur,480)}} lt(r,end) {{r := add(r,1440)}} {{
            let c2 := add(r,960)
            madd(cur,r,c2,cur,scratch)
            for {{let i := 0}} lt(i,480) {{i := add(i,32)}} {{
              let d := add(cur,i)
              mstore(d,xor(mload(d),mload(add(c2,i))))
            }}
            madd(cur,r,cur,add(r,480),scratch)
          }}
        }}
        let then := gas()
        update(expected,tmp,tmp)
        updateGas := sub(then,gas())
        then := gas()
        for {{let p := y let q := h}} lt(p,h) {{p := add(p,480) q := add(q,480)}} {{
            madd(dst,p,q,dst,tmp)
        }}
        eager := sub(then,gas())
        check(dst,expected)
        calldatacopy(tmp,calldatasize(),960)
        then := gas()
        for {{let p := y let q := h}} lt(p,h) {{p := add(p,480) q := add(q,480)}} {{
            acc(p,q,tmp)
            acc(add(p,160),add(q,160),add(tmp,160))
            acc(add(p,320),add(q,320),add(tmp,320))
        }}
        {finish}
        lazy := sub(then,gas())
        check(dst,expected)
        calldatacopy(tmp,calldatasize(),960)
        then := gas()
        function batch(y0,h0,end,tmp0,dst0) {{
          split(y0,h0,end,tmp0,dst0)
          split(add(y0,160),add(h0,160),end,add(tmp0,160),dst0)
          split(add(y0,320),add(h0,320),end,add(tmp0,320),dst0)
        }}
        batch(y,h,h,tmp,dst)
        {finish}
        splitGas := sub(then,gas())
        check(dst,expected)
        calldatacopy(tmp,calldatasize(),960)
        then := gas()
        for {{let p := y let q := h}} lt(p,h) {{p := add(p,11520) q := add(q,11520)}} {{
            batch(p,q,add(p,11520),tmp,dst)
        }}
        {finish}
        blockGas := sub(then,gas())
        check(dst,expected)
      }}
      bytes memory afterDot = new bytes(64);
      assembly ("memory-safe") {{
        if lt(afterDot,workspaceEnd) {{ revert(0,0) }}
      }}
      emit log_named_uint("5 scalar updates",updateGas);
      emit log_named_uint("456 eager",eager);
      emit log_named_uint("456 deferred",lazy);
      emit log_named_uint("456 split",splitGas);
      emit log_named_uint("19 x 24",blockGas);
    }}
}}
"""


def streaming_source(window):
    """Instrument the actual quotient consumer at the eight readWire sites."""
    from row_quotient import code, first_three_rounds
    if window not in (24, 456):
        raise ValueError("expected 24 or 456 pairs")
    source = code()
    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"unexpected evaluateY layout near {old!r}")
        source = source.replace(old, new)

    replace("bytes memory hint) internal", "bytes memory hint, bytes memory dot) internal")
    replace("function evaluateY(tab,y,z,norms,t,tmp)",
            "function evaluateY(tab,y,z,norms,t,tmp,hWire)")
    replace("evaluateY(tab,add(coeff,32),z,r,add(r,512),tmp)",
            "evaluateY(tab,add(coeff,32),z,r,add(r,512),tmp,add(dot,32))")

    # The existing prepared multiplier region occupies [mat,mat+4320).
    # Copy each decoded y before its slot is reused by an octet butterfly.
    tap = []
    reads = 0
    for line in first_three_rounds().splitlines():
        tap.append(line)
        if line.startswith("readWire("):
            slot = reads.bit_count() * 480
            if not line.endswith(f",add(d,{slot}))"):
                raise ValueError("unexpected coefficient slot")
            tap.append(f"mcopy(add(nextPair,{480*reads}),add(d,{slot}),480)")
            reads += 1
    assert reads == 8
    replace(first_three_rounds(), "\n".join(tap))
    # Reuse the split dot primitive. The only live coefficient pairs are
    # [yy, hh) and [hh, sum). 'scratch' also holds the final result.
    start = "for {let d := p} lt(d,add(p,mul(57,480)))"
    replace(start, f"""
        let yy := add(mat,4320)
        let hh := add(yy,{480*window})
        let sum := add(hh,{480*window})
        let scratch := add(sum,480)
        let zero := add(scratch,480)
        calldatacopy(sum,calldatasize(),1440)
        let nextPair := yy
        {start}""")
    combine = arithmetic().split("function combine",1)[1].split("// dst",1)[0]
    replace("function evaluateY(", split_prod() + " function combine" + combine + "function evaluateY(")
    replace("y := add(y,320)", """
        y := add(y,320)
        nextPair := add(nextPair,3840)
        if eq(nextPair,hh) {
            for {let q := hh} lt(q,sum) {q := add(q,480)} {
                readWire(tab,hWire,q)
                hWire := add(hWire,40)
            }
            split(yy,hh,hh,sum,scratch)
            split(add(yy,160),add(hh,160),hh,add(sum,160),scratch)
            split(add(yy,320),add(hh,320),hh,add(sum,320),scratch)
            nextPair := yy
        }
    """)
    replace("t := add(t,1440)", """
        if iszero(eq(nextPair,yy)) {revert(0,0)}
        for {let j := 0} lt(j,160) {j := add(j,32)} {
            combine(add(scratch,j),add(zero,j),add(sum,j))
        }
        readTower(zero,hWire)
        for {let j := 0} lt(j,480) {j := add(j,32)} {
            if xor(mload(add(zero,j)),mload(add(scratch,j))) {revert(0,0)}
        }
        t := add(t,1440)
    """)
    replace("let tab := mload(0x40)", f"""
        if iszero(eq(mload(dot),{457*40})) {{revert(0,0)}}
        let tab := mload(0x40)
        mstore(0x40,add(tab,{65536+480+4096+29280+4320+window*960+1440}))
    """)
    return source + '''
interface Vm {function readFileBinary(string calldata path) external view returns(bytes memory);}
contract Stream is RowQuotient {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k,uint v);
    function verifyInput(bytes memory tree, bytes memory y, bytes memory claims, bytes memory hint,
                         bytes memory dot) external pure returns (bool) {
        return verifyQuotient(tree,y,claims,hint,dot);
    }
    function test_stream() public {
        bytes memory tree=vm.readFileBinary("test/fixtures/tree");
        bytes memory y=vm.readFileBinary("test/fixtures/y");
        bytes memory claims=vm.readFileBinary("test/fixtures/claims");
        bytes memory hint=vm.readFileBinary("test/fixtures/hint");
        bytes memory dot=vm.readFileBinary("test/fixtures/dot");
        uint g=gasleft();
        require(verifyQuotient(tree,y,claims,hint,dot));
        uint cost=g-gasleft();
        // The same quotient must fail the independent scalar check after
        // a change to a weight. Run this outside the measurement.
        dot[0] ^= bytes1(uint8(1));
        try this.verifyInput(tree,y,claims,hint,dot) returns (bool valid) {
            require(!valid);
        } catch {}
        emit log_named_uint("quotient + dot, ''' + str(window) + ''' pairs",cost);
    }
}
'''


def stream_check(fixtures):
    from row_quotient import make_hint
    with TemporaryDirectory() as d:
        root = Path(d)
        files = root / 'test/fixtures'
        files.mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        for name in ("tree", "y", "claims"):
            copy(fixtures / f"row-{name}.bin", files / name)
        hint = make_hint(*(files.joinpath(n).read_bytes() for n in ("tree", "y", "claims")))
        (files / "hint").write_bytes(hint)
        (files / "dot").write_bytes(data(fixtures, stream=True))
        for window in (24, 456):
            print(f"{window} pairs, {window*960:,} bytes of expanded pair workspace", flush=True)
            (root / 'test/Stream.t.sol').write_text(streaming_source(window))
            run(['forge', 'test', '-j2', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stream', nargs='+', type=Path, help='compare integrated quotient + dot on row fixture directories')
    args = parser.parse_args()
    if args.stream:
        for path in args.stream:
            print(path, flush=True)
            stream_check(path)
        sys.exit(0)
    with TemporaryDirectory() as d:
        root = Path(d)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        (root / 'test/fixtures/dot.bin').write_bytes(data())
        (root / 'test/Dot.t.sol').write_text(test_source())
        run(['forge', 'test', '-j2', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)
