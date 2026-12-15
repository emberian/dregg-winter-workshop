"""Run python3 -B docs/notes/row_scalar.py with joined-row.md fixtures.

Arithmetic only. Rust Y, h and row challenges from the same spend.
Compare eager, deferred and split GF320 dots. The split path can run on
24 terms (three aligned evaluateY octets) at once. All consume the same
pre-spread inputs. A streaming consumer could tap evaluateY between
readWire and its first destructive butterfly, retaining just 24 pairs
(23,040 bytes). This arithmetic control preloads all pairs, excluding
memory expansion, h construction, transcript work, and conversions.

Rust bind also absorbs 2,890 (u64, Ext320) pairs on this schedule, or
138,720 internal bytes before eta. Derive and reuse that contiguous
buffer after absorption. Python and Forge check the five scalar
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


def data():
    import os
    root = Path(os.getenv('ROW_FIXTURES', EVM / 'test/fixtures'))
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
      emit log_named_uint("5 scalar updates",updateGas);
      emit log_named_uint("456 eager",eager);
      emit log_named_uint("456 deferred",lazy);
      emit log_named_uint("456 split",splitGas);
      emit log_named_uint("19 x 24",blockGas);
    }}
}}
"""


if __name__ == '__main__':
    with TemporaryDirectory() as d:
        root = Path(d)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        (root / 'test/fixtures/dot.bin').write_bytes(data())
        (root / 'test/Dot.t.sol').write_text(test_source())
        run(['forge', 'test', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)
