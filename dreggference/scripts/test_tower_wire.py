"""Run native tower low-MLE and final-point kernel benchmarks in a temporary Forge project."""
from pathlib import Path
from shutil import copy
from struct import pack, unpack_from
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import add, domain, evaluate, point, scale, transport
from tower_fold import EVM, M, MASK, W, convert, kernel


def layout():
    # Separate groups of six by 48 bits, then spread six bits within each group.
    def copies(gap):
        return sum(1 << (gap * i) for i in range(6))

    groups = sum((63 if i < 5 else 3) << (48 * i) for i in range(6))
    for i in [MASK, *(1 << j for j in range(32))]:
        assert ((i * copies(42) & groups) * copies(7) & int(W, 16)) == sum(
            (i >> j & 1) << (8 * j) for j in range(32))
    gather = []
    for n in (1, 2, 4, 8, 16):
        mask = sum(((1 << (2*n)) - 1) << (16*n*i) for i in range(16//n))
        gather.append(f"x := and(or(x,shr({7*n},x)),{hex(mask)})")
    return f"""
    function spread(x) -> z {{
        z := and(mul(and(mul(and(x,0xffffffff),{hex(copies(42))}),{hex(groups)}),{hex(copies(7))}),{W})
    }}
    function gather(x) -> z {{ {' '.join(gather)} z := x }}
    function encode(tab,src,dst) {{
        let x := mload(src)
        let a := spread(x)
        let b := spread(shr(32,x))
        mstore(dst,a)
        mstore(add(dst,160),b)
        mstore(add(dst,320),xor(a,b))
    }}
    function decode(tab,src) -> z {{
        z := or(gather(mload(src)),shl(32,gather(mload(add(src,160)))))
    }}
    """


def low():
    code = kernel(6)
    assert code.count(convert(6)) == 1
    assert code.count('loadBasis(tab)') == code.count('loadInverse(tab)') == 2
    return code.replace(convert(6), layout()).replace('loadBasis(tab)', '').replace('loadInverse(tab)', '')


def queries(small):
    # Read-only coefficient array. Only the first pass reads it, subsequent passes use scratch.
    steps = '\n'.join(f'pair(add(dst,{i}),add(src,{i}),add(rhs,{i}),c,d)' for i in range(0, 160, 32))
    product = f"""
                let u := mulmod(a,c,{M})
                let v := and(mulmod(b,d,{M}),{W})
                let lo := and(xor(u,mulmod(v,{hex(1<<200)},{M})),{W})
                let hi := and(xor(u,mulmod(xor(a,b),xor(c,d),{M})),{W})"""
    if small:
        product = f"""
                let lo := and(mulmod(a,c,{M}),{W})
                let hi := and(mulmod(b,c,{M}),{W})"""
    return f"""
    function points(uint256[1285] memory poly,uint256[522] memory coords,uint256[290] memory out)
        internal view returns (uint prep,uint cost) {{
        assembly ("memory-safe") {{
            {layout()}
            function pair(dst,src,rhs,c,d) {{
                let a := mload(rhs)
                let b := mload(add(rhs,160))
                {product}
                mstore(dst,xor(mload(src),lo))
                mstore(add(dst,160),xor(mload(add(src,160)),hi))
            }}
            prep := gas()
            let base := mload(0x40)
            let scratch := add(base,mul(257,320))
            for {{let p := base}} lt(p,scratch) {{p := add(p,320)}} {{
                for {{let i := 0}} lt(i,160) {{i := add(i,32)}} {{
                    let x := mload(poly)
                    mstore(add(p,i),spread(x))
                    mstore(add(add(p,i),160),spread(shr(32,x)))
                    poly := add(poly,32)
                }}
            }}
            cost := gas()
            prep := sub(prep,cost)
            for {{let end := add(coords,mul(522,32))}} lt(coords,end) {{}} {{
                let src := base
                for {{let n := 128}} n {{n := shr(1,n)}} {{
                    let c := spread(mload(coords))
                    let d := spread(shr(32,mload(coords)))
                    coords := add(coords,32)
                    for {{let dst := scratch}} lt(dst,add(scratch,mul(n,320))) {{dst := add(dst,320)}} {{
                        let rhs := add(src,320)
                        {steps}
                        src := add(src,640)
                    }}
                    src := scratch
                }}
                let c := spread(mload(coords))
                let d := spread(shr(32,mload(coords)))
                coords := add(coords,32)
                for {{let i := 0}} lt(i,160) {{i := add(i,32)}} {{
                    let p := add(scratch,i)
                    pair(p,p,sub(p,320),c,d)
                    mstore(out,decode(0,p))
                    out := add(out,32)
                }}
            }}
            cost := sub(cost,gas())
        }}
    }}
    """


HARNESS = """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm { function readFileBinary(string calldata path) external view returns(bytes memory); }
contract PackedTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k, uint v);
    function word(bytes memory b,uint i) private pure returns (uint x) {
        for (uint j; j<8; ++j) x |= uint(uint8(b[8*i+j])) << (8*j);
    }
    function test_low() public {
        bytes memory b = vm.readFileBinary("test/fixtures/tower.bin");
        uint256[1280] memory p;
        uint256[40] memory t;
        for (uint i; i<1280; ++i) p[i] = word(b,i);
        for (uint i; i<40; ++i) t[i] = word(b,1285+i);
        uint start = gasleft();
        (uint prep,uint fold,uint back) = evaluate(p,t);
        uint total = start - gasleft();
        for (uint i; i<5; ++i) require(p[i] == word(b,1325+i),"MLE");
        emit log_named_uint("spread",prep);
        emit log_named_uint("fold",fold);
        emit log_named_uint("gather",back);
        emit log_named_uint("total",total);
    }
    function test_points() public {
        bytes memory b = vm.readFileBinary("test/fixtures/tower.bin");
        uint256[1285] memory p;
        uint256[522] memory t;
        uint256[290] memory out;
        for (uint i; i<1285; ++i) p[i] = word(b,i);
        for (uint i; i<522; ++i) t[i] = word(b,1330+i);
        (uint prep,uint cost) = points(p,t,out);
        for (uint i; i<290; ++i) require(out[i] == word(b,1852+i),"point");
        emit log_named_uint("point spread",prep);
        emit log_named_uint("58 points",cost);
    }
}
"""


def fixture(small):
    source = EVM / "test/fixtures"
    segment = (source / "binpcs/jsp2.bin").read_bytes()
    tree = (source / "jsp2-tree.bin").read_bytes()

    def ext(offset):
        return tuple(map(transport, unpack_from('<5Q', segment, offset)))

    coeffs = [ext(1872 + i*40) for i in range(257)]
    tail = [ext(12152 + 95*8 + i*40) for i in range(8)]
    rows = domain((lambda x: x) if small else transport)
    coords, results = [], []
    assert int.from_bytes(tree[48:80], 'big') == 58
    for i in range(58):
        pos = int.from_bytes(tree[80+i*544:112+i*544], 'big')
        xs = [point(rows[6+s], pos >> s) for s in range(9)]
        if small:
            assert all(0 <= x <= MASK for x in xs)
        coords.extend(xs)
        results.append(add(evaluate(coeffs[:-1], xs[:8], scale), scale(coeffs[-1], xs[8])))
    return b''.join(pack('<5Q', *x) for x in coeffs + tail + [ext(12152 + 30*8)]) + (
        pack('<522Q', *coords) + b''.join(pack('<5Q', *x) for x in results))


if __name__ == '__main__':
    for small in (False, True):
        print("GF32 subdomain" if small else "Original domain", flush=True)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "test/fixtures").mkdir(parents=True)
            (root / "src").mkdir()
            copy(EVM / "foundry.toml", root)
            (root / "test/fixtures/tower.bin").write_bytes(fixture(small))
            (root / "test/Packed.t.sol").write_text(HARNESS.rstrip()[:-1] + low() + queries(small) + "}")
            run(["forge", "test", "--offline", "--use", "0.8.30", "-vv"], cwd=root, check=True)
