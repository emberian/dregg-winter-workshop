"""Benchmark a byte-spaced GF32 tower on the BinPcs terminal fixture in a temporary Forge project."""
from functools import reduce
from itertools import combinations
from pathlib import Path
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory

EVM = Path(__file__).resolve().parents[1] / "evm"
MASK = (1 << 32) - 1
W = hex(((1 << 256) - 1) // 255)
M = hex((1 << 256) - (1 << 56) - (1 << 24) - (1 << 16) - 1)


def gf(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 32:
            a ^= (1 << 32) + 0x8D
    return r


def matrices():
    # Powers of a root of the wire polynomial, then Gaussian elimination.
    powers = [1]
    for _ in range(64):
        a, b = powers[-1] & MASK, powers[-1] >> 32
        c, d = 0xad3bdf55, 0x3bfecd82
        low = gf(a, c) ^ gf(gf(b, d), 1 << 25)
        high = gf(a ^ b, c ^ d) ^ gf(a, c)
        powers.append(low | high << 32)
    assert powers.pop() == powers[0] ^ powers[1] ^ powers[3] ^ powers[4]
    cols = [p | 1 << (64+i) for i, p in enumerate(powers)]
    for i in range(64):
        pivot = next(j for j in range(i, 64) if cols[j] >> i & 1)
        cols[i], cols[pivot] = cols[pivot], cols[i]
        for j in range(64):
            if j != i and cols[j] >> i & 1:
                cols[j] ^= cols[i]
    return powers, [x >> 64 for x in cols]


def xor(items):
    return reduce(lambda a, b: f"xor({a},{b})", items)


def convert(bits, *, wire=False):
    # Wire bytes arrive least-significant first in the top eight bytes of MLOAD.
    if wire:
        assert bits == 8
    # A table entry combines both words at bit offsets 0 and 1 in each byte.
    forward, inverse = matrices()
    loads, stores = [], []
    for i in range(0, 64, bits):
        start = 32 * (1 << bits) * (i // bits)
        stores.append(f"mstore(add(tab,{start}),0)")
        k = min(bits, 64-i)
        for j in range(k):
            a = forward[(56-i if wire else i)+j]
            packed = sum(((a >> n & 1) + 2*(a >> (n+32) & 1)) << (8*n) for n in range(32))
            stores.append(f"extend(add(tab,{start}),{32 << j},{hex(packed)})")
        shift = f"shr({i-5},x)" if i >= 5 else f"shl({5-i},x)"
        loads.append(f"mload(add(add(tab,{start}),and({shift},{32*((1<<k)-1)})))")
    # Only five outputs. Group four inverse columns per literal.
    back = [f"mstore(add(tab,{8*i}),{hex(sum(inverse[i+j] << (64*j) for j in range(4)))})"
            for i in range(0, 64, 4)]
    return f"""
    function extend(p,delta,v) {{
        for {{let end := add(p,delta)}} lt(p,end) {{p := add(p,32)}} {{
            mstore(add(p,delta),xor(mload(p),v))
        }}
    }}
    function loadBasis(tab) {{ {' '.join(stores)} }}
    function loadInverse(tab) {{ {' '.join(back)} }}
    function encode(tab,src,dst) {{
        let x := {"shr(192,mload(src))" if wire else "mload(src)"}
        let z := {xor(loads)}
        let a := and(z,{W})
        let b := and(shr(1,z),{W})
        mstore(dst,a)
        mstore(add(dst,160),b)
        mstore(add(dst,320),xor(a,b))
    }}
    function decode(tab,src) -> z {{
        for {{let j := 0}} lt(j,2) {{j := add(j,1)}} {{
            let v := mload(add(src,mul(j,160)))
            for {{let i := 0}} lt(i,32) {{i := add(i,1)}} {{
                if and(v,1) {{
                    let w := mload(add(add(tab,mul(j,256)),mul(shr(2,i),32)))
                    z := xor(z,shr(mul(and(i,3),64),w))
                }}
                v := shr(8,v)
            }}
        }}
        z := and(z,0xffffffffffffffff)
    }}
    """


def product():
    # One GF32[Y]/(Y^5+Y^2+1) product with 5 diagonal and 10 pair products.
    code = [f"let {p}{i} := mload(add({p},{32*i}))" for p in "ab" for i in range(5)]
    terms = [[] for _ in range(9)]
    for i in range(5):
        code.append(f"let d{i} := mulmod(a{i},b{i},{M})")
        for j in range(5):
            terms[i+j].append(f"d{i}")
    for i, j in combinations(range(5), 2):
        terms[i+j].append(f"mulmod(xor(a{i},a{j}),xor(b{i},b{j}),{M})")
    for i in reversed(range(5, 9)):
        code.append(f"let h{i} := {xor(terms[i])}")
        terms[i-5].append(f"h{i}")
        terms[i-3].append(f"h{i}")
    for i in range(5):
        code.append(f"mstore(add(out,{32*i}),{xor(terms[i])})")
    return "function prod(a,b,out) { " + " ".join(code) + " }"


def row_products():
    """GF32[Y]/(Y^5 + Y^2 + 1), directly reduced five-limb multiply.

    Each diagonal d[i] and mixed product m[i,j] contributes by XOR.
    Reduce the Y powers and cancel repeated diagonal terms before emitting
    code. For a repeated multiplier, cache its five limbs and ten XORs.
    """
    pairs = [(1, 4), (2, 3), (2, 4), (3, 4), (0, 1),
             (0, 2), (0, 3), (1, 2), (0, 4), (1, 3)]

    def loads(name, ptr):
        return [f'let {name}{i} := mload(add({ptr},{32*i}))' for i in range(5)]

    setup = loads('b', 'rhs') + ['mcopy(out,rhs,160)']
    for k, (i, j) in enumerate(pairs, 5):
        setup.append(f'mstore(add(out,{32*k}),xor(b{i},b{j}))')

    def emit(cached):
        def rhs(index):
            if cached:
                return f'mload(add(b,{32*index}))'
            if index < 5:
                return f'b{index}'
            i, j = pairs[index-5]
            return f'xor(b{i},b{j})'

        def mixed(i, j):
            return f'mulmod(xor(a{i},a{j}),{rhs(5+pairs.index((i,j)))},{M})'

        a, b = loads('a', 'a'), loads('b', 'b')
        body = a if cached else [line for pair in zip(a, b) for line in pair]
        for i in range(5):
            body.append(f'let d{i} := mulmod(a{i},{rhs(i)},{M})')
            if 1 <= i <= 3:
                prev = 'd0' if i == 1 else 's'+'012'[:i]
                body.append(f"let s{'0123'[:i+1]} := xor({prev},d{i})")
        body.extend([f'let t5 := xor({mixed(1,4)},{mixed(2,3)})',
                     f'let t6 := {mixed(2,4)}', f'let t7 := {mixed(3,4)}'])
        outputs = [
            ['s0123', 't5'],
            ['s0123', 'd4', 't6', mixed(0,1)],
            ['d0', 'd4', 't5', 't7', mixed(0,2)],
            ['s01', 't6', mixed(0,3), mixed(1,2)],
            ['s012', 't7', mixed(0,4), mixed(1,3)],
        ]
        for i, terms in enumerate(outputs):
            body.append(f'mstore(add(out,{32*i}),{xor(terms)})')
        return '\n'.join(body)

    return f"""
        function preparePlane(rhs,out) {{ {' '.join(setup)} }}
        function prod(a,b,out) {{ {emit(False)} }}
        function prodPrepared(a,b,out) {{ {emit(True)} }}
    """


def kernel(bits):
    return f"""
    function evaluate(uint256[1280] memory poly,uint256[40] memory tail)
        internal view returns (uint prep,uint fold,uint back) {{
        assembly ("memory-safe") {{
            {convert(bits)}
            {product()}
            function combine(dst,src,tmp) {{
                let u := mload(tmp)
                let v := and(mload(add(tmp,160)),{W})
                let a := xor(mload(src),and(xor(u,mulmod(v,{hex(1 << 200)},{M})),{W}))
                let b := xor(mload(add(src,160)),and(xor(u,mload(add(tmp,320))),{W}))
                mstore(dst,a)
                mstore(add(dst,160),b)
                mstore(add(dst,320),xor(a,b))
            }}
            prep := gas()
            let base := mload(0x40)
            let challenges := add(base,mul(256,480))
            let tmp := add(challenges,mul(8,480))
            let tab := add(tmp,480)
            loadBasis(tab)
            let src := poly
            for {{let dst := base}} lt(dst,tmp) {{dst := add(dst,480)}} {{
                if eq(dst,challenges) {{src := tail}}
                {' '.join(f'encode(tab,add(src,{i}),add(dst,{i}))' for i in range(0,160,32))}
                src := add(src,160)
            }}
            fold := gas()
            prep := sub(prep,fold)
            for {{let n := 128}} n {{n := shr(1,n)}} {{
                src := base
                for {{let dst := base}} lt(dst,add(base,mul(n,480))) {{dst := add(dst,480)}} {{
                    prod(add(src,480),challenges,tmp)
                    prod(add(src,640),add(challenges,160),add(tmp,160))
                    prod(add(src,800),add(challenges,320),add(tmp,320))
                    {' '.join(f'combine(add(dst,{i}),add(src,{i}),add(tmp,{i}))' for i in range(0,160,32))}
                    src := add(src,960)
                }}
                challenges := add(challenges,480)
            }}
            back := gas()
            fold := sub(fold,back)
            loadInverse(tab)
            for {{let i := 0}} lt(i,160) {{i := add(i,32)}} {{
                mstore(add(poly,i),decode(tab,add(base,i)))
            }}
            back := sub(back,gas())
        }}
    }}
    """


def benchmark(bits):
    # Reuse the exact fixture parsing, differential checks and preallocated inputs.
    swar = (EVM / "test/BinPcsSwar.t.sol").read_text()
    contract = swar[swar.index("contract BinPcsSwarTest"):].replace("BinPcsSwarTest", "TowerTest")
    for anchor in ("LowSwar.evaluate(poly, tail);", "used = start - gasleft();",
                   'require(used < full - skipped, "no execution saving");'):
        if contract.count(anchor) != 1:
            raise ValueError(f"SWAR harness changed near {anchor}")
    contract = contract.replace("LowSwar.evaluate(poly, tail);", """
        (uint prep,uint fold,uint back) = evaluate(poly,tail);""")
    contract = contract.replace("used = start - gasleft();", """used = start - gasleft();
        emit log_named_uint("Input conversion and table",prep);
        emit log_named_uint("Tower fold",fold);
        emit log_named_uint("Inverse conversion",back);""").replace("answers) private view returns", "answers) private returns")
    contract = contract.replace("test_Swar", "test_Tower").replace("public view", "public").replace("SWAR evaluateLow gas including tables", "Tower evaluateLow total")
    contract = contract.replace('require(used < full - skipped, "no execution saving");', '')
    src = swar[:swar.index("/// Test-only")] + contract.rstrip()[:-1] + kernel(bits) + "}"
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "test").mkdir()
        (root / "src").mkdir()
        for name in ["foundry.toml", "test/BinPcsTerminal.t.sol", "test/BinPcsSwar.t.sol",
                     "artifacts/BinPcsTerminal.bin", "test/fixtures/binpcs/jsp2.bin"]:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            copy(EVM / name, root / name)
        (root / "test/Tower.t.sol").write_text(src)
        run(["forge", "test", "--offline", "--match-contract", "TowerTest|BinPcsSwarTest", "-vv"], cwd=root, check=True)


if __name__ == "__main__":
    benchmark(6)
