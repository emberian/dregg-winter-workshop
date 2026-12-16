"""Exact low-bit interpolation plus the deferred Plonky3 64/192 bit-ring switch.

The 144-byte call expands the six low point coordinates in P3 order for
the transcript. The full call validates their tensor reading and returns
the claimed sum and the closing weight. It trusts the caller for the
high point, the value and all transcript draws. No application authority.
"""
import argparse
from pathlib import Path
import re

import p3_ring as ring
from p3_fold import conversion, fold
from row_effects import local_osaka, transaction_sender
from tower_fold import W, M, matrices, xor

DIRECT = 2880
FOLDED = DIRECT + ring.ADVICE
DOMAIN = b"P3Ring/native/v1"


def payload(path,draws,folded=False):
    path=Path(path)
    parts=[]
    for name,size in (("value",24),("point",552),("tensor",1536)):
        data=(path/f"{name}.bin").read_bytes()
        if len(data)!=size:
            raise ValueError(f"wrong {name} width")
        parts.append(data)
    parts.append(draws[:768])
    if folded:
        parts.append((path/"ring-advice.bin").read_bytes())
    result=b"".join(parts)
    if len(result)!=(FOLDED if folded else DIRECT):
        raise ValueError("wrong ring payload length")
    return result


def _tables():
    # All three 4-bit table families share the same XOR doubling.
    setup=[]
    for i in range(1,16):
        low=i&-i
        seed="abcd"[low.bit_length()-1]
        val=seed if i==low else f"xor({seed},mload(add(p,{32*(i-low)})))"
        setup.append(f"mstore(add(p,{32*i}),{val})")
    loads=xor(f"mload(add({128+8192*(i//2)+512*(i%2)},and(shr({187+i*4},x),480)))" for i in range(16))
    return """
        function expand4(p,a,b,c,d) {
            mstore(p,0)
            @SETUP@
        }
        function nibbleTable(p,src) {
            expand4(p,mload(src),mload(add(src,32)),mload(add(src,64)),mload(add(src,96)))
        }
        function lowK(tab,src) -> k {
            let x:=calldataload(src)
            k:=@LOADS@
        }
        function lowF(tab,src) -> v {
            v:=or(lowK(tab,src),or(shl(2,lowK(tab,add(src,8))),shl(4,lowK(tab,add(src,16)))))
        }
    """.replace("@SETUP@","\n".join(setup)).replace("@LOADS@",loads)


def _weights():
    # A column pair occupies the low two bits of each byte. Multiplying
    # by 65 places two pairs together at positions 6..9 every 16 bits.
    _,inv=matrices()
    def reverse(i):
        raw=inv[2*(i//4)+32*(i&1)+(i//2)%2]
        return int.from_bytes(raw.to_bytes(8,'little'),'big')
    setup=' '.join(f'mstore(add(tab,{512*(i//4)+32*(8+i%4)}),{reverse(i)})' for i in range(64))
    loads=xor(f'mload(add({128+i*512},and(shr({1+16*i},v),480)))' for i in range(16))
    return """
        function inverseTable(tab) {
            @SETUP@
            for {let start:=tab} lt(start,add(tab,8192)) {start:=add(start,512)} {
                nibbleTable(start,add(start,256))
            }
        }
        function outK(tab,x) -> k {
            let v:=mul(65,and(x,@P@))
            k:=@LOOKUP@
        }
        function outF(tab,dest,x) {
            let a:=outK(tab,x)
            let b:=outK(tab,shr(2,x))
            let c:=outK(tab,shr(4,x))
            mstore(dest,or(shl(192,a),or(shl(128,b),shl(64,c))))
        }
        function complete(tab,total,weight) {
            inverseTable(tab)
            outF(tab,0,total)
            outF(tab,24,weight)
            return(0,48)
        }
        function lowWeights(tab,weights) {
            mstore(weights,1)
            let width:=32
            // Highest point index varies fastest in the table.
            for {let pos:=144} pos {} {
                pos:=sub(pos,24)
                let x:=lowF(tab,pos)
                for {let i:=0} lt(i,width) {i:=add(i,32)} {
                    let p:=add(weights,i)
                    let v:=times(x,mload(p))
                    mstore(add(p,width),v)
                    mstore(p,xor(v,mload(p)))
                }
                width:=shl(1,width)
            }
            inverseTable(tab)
            for {let j:=0} lt(j,64) {j:=add(j,1)} {
                outF(tab,add(weights,mul(24,j)),mload(add(weights,mul(32,j))))
            }
            return(weights,1536)
        }
    """.replace("@SETUP@",setup).replace("@LOOKUP@",loads)


def _validate():
    # The tensor is 192 rows of 64 bits. Each of the three blocks gives
    # one GF64 limb of each of the 64 Poly192 values after transposition.
    swaps=" ".join(f"x:=or(shl({d},and(x,{k})),and(shr({d},x),{k}))"
                   for d in (8,16,32) for k in [((1<<192)-1)//((1<<d)+1)])
    layers=' '.join(f'butterfly(p,{1<<i},{((1<<192)-1)//(1+(1<<(1<<i)))})' for i in range(6))
    return """
        function butterfly(base,d,mask) {
            let end:=add(base,2048)
            let stride:=shl(5,d)
            for {let group:=base} lt(group,end) {group:=add(group,shl(1,stride))} {
                for {let p:=group} lt(p,add(group,stride)) {p:=add(p,32)} {
                    let q:=add(p,stride)
                    let a:=mload(p)
                    let b:=mload(q)
                    let t:=and(mask,xor(shr(d,a),b))
                    mstore(p,xor(a,shl(d,t)))
                    mstore(q,xor(b,t))
                }
            }
        }
        // Transpose the three limb matrices together. Each mask repeats
        // its low d bits every 2d, so no exchange crosses a limb boundary.
        function swapLimbs(x) -> v {
            @SWAP@
            v:=x
        }
        function transpose(p,src) {
            for {let i:=0} lt(i,512) {i:=add(i,8)} {
                let ptr:=add(src,i)
                let a:=shr(192,calldataload(ptr))
                let b:=shr(192,calldataload(add(ptr,512)))
                let c:=shr(192,calldataload(add(ptr,1024)))
                mstore(add(p,shl(2,i)),swapLimbs(or(a,or(shl(64,b),shl(128,c)))))
            }
            @LAYERS@
        }
        function validate(tab) {
            let base:=0x15000
            transpose(base,576)
            for {let p:=base} lt(p,add(base,2048)) {p:=add(p,32)} {
                let v:=swapLimbs(mload(p))
                let x:=decodeWord(tab,shl(192,v))
                let y:=decodeWord(tab,shl(128,v))
                let z:=decodeWord(tab,shl(64,v))
                mstore(p,or(x,or(shl(2,y),shl(4,z))))
            }
            let width:=2048
            for {let i:=576} gt(i,432) {} {
                i:=sub(i,24)
                let t:=readF(tab,i)
                for {let j:=0} lt(j,width) {j:=add(j,64)} {
                    let a:=mload(add(base,j))
                    let b:=mload(add(add(base,j),32))
                    mstore(add(base,shr(1,j)),xor(a,times(t,xor(a,b))))
                }
                width:=shr(1,width)
            }
            if iszero(eq(readF(tab,0),mload(base))) { revert(0,0) }
        }
    """.replace("@LAYERS@",layers).replace("@SWAP@",swaps)



def _frob_tables():
    """K is two GF32 coordinates in the low bits of each byte.
    Four consecutive coefficient bits index a 16-entry lookup table.
    The stage m=96 is just quadratic conjugation over GF32.
    """
    _, inverse = matrices()
    # Slot 0 holds the inverse-cube Frobenius 189 = 61 mod 64.
    # Slot i>0 holds Frobenius 96 >> i. All fix the cubic generator.
    columns = []
    for m in (61, 48, 24, 12, 6, 3):
        for j in range(64):
            v = inverse[j//2 + 32*(j%2)]
            for _ in range(m):
                v = ring.mul64(v,v)
            columns.append(v)
    constants = []
    for i in range(0,len(columns),4):
        packed = b"".join(v.to_bytes(8,"little") for v in columns[i:i+4])
        constants.append(f"mstore({0x18000+i*8},0x{packed.hex()})")
    loads = xor(f"mload(add({0x19000+512*i},and(shr({16*i+1},v),480)))" for i in range(16))
    return """
        function initShiftMaps() {
            @CONSTANTS@
        }
        function prepareShift(tab,slot) {
            let src:=add(0x18000,shl(9,slot))
            for {let p:=0x19000} lt(p,0x1b000) {p:=add(p,512)} {
                let x:=mload(src)
                let a:=decodeWord(tab,x)
                let b:=decodeWord(tab,shl(64,x))
                let c:=decodeWord(tab,shl(128,x))
                let d:=decodeWord(tab,shl(192,x))
                expand4(p,a,b,c,d)
                src:=add(src,32)
            }
        }
        function shiftK(x) -> y {
            let v:=mul(65,and(x,@P@))
            y:=@LOADS@
        }
        function shift(x,n) -> v {
            if eq(n,96) {
                v:=xor(x,and(shr(1,x),mul(@W@,21)))
                leave
            }
            v:=or(shiftK(x),or(shl(2,shiftK(shr(2,x))),shl(4,shiftK(shr(4,x)))))
        }
    """.replace("@CONSTANTS@","\n".join(constants)).replace("@LOADS@",loads)


def _folded():
    body=ring.folded_body()
    i=body.index("        function shift(x,n)")
    j=body.index("        function foldLine(",i)
    body=body[:i]+_frob_tables()+body[j:]
    assert body.count("            initPowers()") == body.count("                s:=foldLine") == 1
    body=body.replace("            initPowers()", """            initPowers()
            initShiftMaps()
            prepareShift(tab,0)""")
    return body.replace("                s:=foldLine", """                if i { prepareShift(tab,i) }
                s:=foldLine""")


def source(folded=False):
    # The high 17 coordinates are unchanged. The low six precede the
    # tensor, shifting every subsequent byte of the old fixed schedule.
    check=ring.fixed().split('        function eqLow',1)[1]
    body=_folded() if folded else ring.direct()
    common='        function eqLow'+check+body
    offsets=(432,1968,1992,2136,2736,2760,2776)
    common=re.sub(r"\b(?:"+"|".join(map(str,offsets))+r")\b",lambda m:str(int(m[0])+144),common)
    common=common.replace(ring.DOMAIN.decode(),DOMAIN.decode())
    # Keep the byte LUT conversion shared with P3Fold.
    init=conversion().split('function readFold64')[0].replace('initFoldBasis','initialize')
    # Only 18 conversions on the low-coordinate entry. Build two small
    # subsets per byte and leave before expanding the entire byte table.
    assert init.count("mstore(base,0)") == 1
    init=init.replace("mstore(base,0)","""
        if eq(calldatasize(),144) {
            nibbleTable(base,add(base,4096))
            nibbleTable(add(base,512),add(base,4224))
            continue
        }
        mstore(base,0)""")
    # The forward table is always at 0x80. Specializing the 8 byte
    # offsets also avoids carrying a dynamic address on the stack.
    loads = xor(f"mload(add({128+8192*i},and(shr({187+i*8},x),8160)))" for i in range(8))
    read = """
        function readK(tab,src) -> value { value:=decodeWord(tab,calldataload(src)) }
        function decodeWord(tab,x) -> value { value:=@LOADS@ }
        function readF(tab,p) -> value {
            value:=or(readK(tab,p),or(shl(2,readK(tab,add(p,8))),shl(4,readK(tab,add(p,16)))))
        }
    """.replace("@LOADS@",loads)
    fns=ring.field()+init+read+_tables()+_weights()+_validate()+common
    src="""// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3NativeRing {
    fallback() external {
        assembly ("memory-safe") {
            @FUNCTIONS@
            if iszero(or(eq(calldatasize(),144),eq(calldatasize(),@LENGTH@))) {revert(0,0)}
            let tab:=128
            mstore(64,0x1b000)
            initialize(tab)
            let eqs:=0x10800
            if eq(calldatasize(),144) {lowWeights(tab,eqs)}
            validate(tab)
            let h:=0x11100
            eqLow(tab,eqs)
            let total:=sumTensor(tab,eqs,h)
            let weight:=weightAt(tab,eqs,h)
            complete(tab,total,weight)
        }
    }
}
"""
    src=src.replace("@FUNCTIONS@",fns).replace("@LENGTH@",str(FOLDED if folded else DIRECT))
    return src.replace("@M@",M).replace("@W@",W).replace("@C@",hex(1<<200)).replace("@P@",hex(3*int(W,16)))


def compile_ring(folded=False):
    # Existing build helper expects its own contract name for artifact lookup.
    return ring.compile_ring(source(folded).replace("contract P3NativeRing", "contract P3Ring"))


def low_weights(low):
    if len(low)!=144:
        raise ValueError("six coordinates required")
    xs=[int.from_bytes(low[i:i+24],"little") for i in range(0,144,24)]
    return b"".join(x.to_bytes(24,"little") for x in ring.low_table(xs))


def read_tensor(tensor,low):
    rows=[int.from_bytes(tensor[i:i+8],"little") for i in range(0,1536,8)]
    cols=[sum(((x>>j)&1)<<i for i,x in enumerate(rows)) for j in range(64)]
    xs=[int.from_bytes(low[i:i+24],"little") for i in range(0,144,24)]
    return fold(cols,reversed(xs)).to_bytes(24,"little")


def compile_advice(dest,lib):
    """Build a small adapter around the same alloc-only prover the WASM uses."""
    from tempfile import TemporaryDirectory
    import subprocess
    here=Path(__file__).resolve().parent
    keccak=here.parents[1]/"dsig-v2/crates/dsig-solana-wire/src/keccak.rs"
    lib=Path(lib).resolve()
    with TemporaryDirectory() as tmp:
        main=Path(tmp)/"main.rs"
        main.write_text(f"""
#[allow(dead_code)]
#[path="{keccak}"]
mod keccak;
#[path="{here/'p3_native_ring.rs'}"]
mod prover;
use std::io::{{Read,Write}};
fn main() {{
    let mut data=Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    let (payload,trace)=data.split_at(2880);
    if !trace.is_empty() {{
        let rate=std::env::args().nth(1).unwrap().parse().unwrap();
        assert_eq!(prover::first_draws(trace,rate),payload[2112..]);
        assert!(prover::first_draws(&trace[1..],rate).is_empty());
    }}
    let bytes=prover::advice(payload,keccak::host_keccak256).unwrap();
    std::io::stdout().write_all(&bytes).unwrap();
}}
""")
        subprocess.run(["rustc","--edition=2024","-C","target-cpu=native","-C","codegen-units=1",
                        "-C","opt-level=2","-L",f"dependency={lib.parent}",
                        "--extern",f"p3_binary_field={lib}",main,"-o",dest],check=True)


def advice(path,draws,exe=None):
    """Create the public endpoint and six line messages. A fast Rust route
    checks the recording when available. No witness data is needed."""
    import os
    import subprocess
    exe=exe or os.getenv("P3_RING_PROVER")
    raw=payload(path,draws)
    if exe:
        trace=Path(path)/"trace.bin"
        rate={1152:5,1032:8}.get(len(draws))
        extra=trace.read_bytes() if trace.exists() and rate else b""
        proof=subprocess.check_output([exe,str(rate)],input=raw+extra)
        if len(proof)!=ring.ADVICE:
            raise ValueError("wrong advice size")
        return proof
    return fold_advice(raw, 17, ring.FOLD, DOMAIN)


def fold_advice(raw, high, fold_draws, domain):
    # Independent host check of the optional Rust implementation.
    from functools import lru_cache
    from p3_transcript import cast_hash
    invert = lru_cache(maxsize=None)(ring.inv)
    read=lambda k:int.from_bytes(raw[k:k+24],"little")
    wire=lambda v:v.to_bytes(24,'little')
    terms=ring.orbit([read(24+24*i) for i in range(high)])
    draws_start = 24 + 24 * (high + 6) + 1536
    values=[read(draws_start+24*i) for i in [*range(8),*reversed(fold_draws)]]
    current=ring.evaluate(terms,0,192,values)
    result=bytearray(wire(current))
    state=cast_hash(domain+raw+bytes(result))
    start=0
    for m in ring.SHIFT:
        start+=m
        delta=[x^ring.frob(x,m) for x in values]
        def line(t):
            return [x^ring.mul(t,d) for x,d in zip(values,delta)]
        v=ring.evaluate(terms,start,start+m,values)
        u=ring.frob(current^v,m)
        q=[]
        for k in range(2,26):
            diff=ring.evaluate(terms,start,start+m,line(k))^v^ring.mul(u^v,k)
            q.append(ring.mul(diff,invert(ring.mul64(k,k^1))))
        for i in range(1,24):
            for j in reversed(range(i,24)):
                q[j]=ring.mul(q[j]^q[j-1],invert((j+2)^(j+2-i)))
        message=b"".join(map(wire,[v,*q]))
        result.extend(message)
        state=cast_hash(state+message)
        t=int.from_bytes(state[:24],"little")
        p=q[-1]
        for i in reversed(range(23)):
            p=q[i]^ring.mul(t^(i+2),p)
        current=v^ring.mul(t,u^v^ring.mul(t^1,p))
        values=line(t)
    assert current==ring.evaluate(terms,189,192,values)
    assert len(result)==ring.ADVICE
    return bytes(result)


def test(init,paths,folded):
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        target=send(init)["contractAddress"]

        def evaluate(data):
            got=rpc("eth_call",dict(to=target,data="0x"+data.hex()),"latest")
            return bytes.fromhex(got[2:])

        for path in paths:
            read=lambda name:(path/(name+".bin")).read_bytes()
            raw=payload(path,read("draws"),folded)
            low=raw[432:576]
            expected=read("low-weights")
            assert low_weights(low)==expected and evaluate(low)==expected
            assert read_tensor(read("tensor"),low)==read("value")
            assert evaluate(raw)==read("ring")
            for low_control in (bytes(144),b'\xff'*144,(b'\1'+bytes(23))*6):
                assert evaluate(low_control)==low_weights(low_control)
            low_gas=int(send(low,target)["gasUsed"],16)
            full_gas=int(send(raw,target)["gasUsed"],16)
            refused=[raw[:-1],raw+b"\x00",low[:-1],low+b"\x00"]
            for i in [0,432,575,576,2111]+([2880,2904,6503] if folded else []):
                bad=bytearray(raw)
                bad[i]^=1
                refused.append(bad)
            for data in refused:
                send(data,target,False)
            print(path.name,"folded",folded,"weights",low_gas,"ring",full_gas,
                  "calldata",len(raw),"refused",len(refused))



def compare_browser(root, previous):
    """Recover the ring inputs directly from prior funded browser packets.

    The unmodified AIR yields the opening point and the transcript replay
    supplies every draw. Both verifiers receive exactly the same advice.
    No private trace or new browser build is used by this comparison.
    """
    import p3_native_air as air
    import p3_native_pcs as pcs
    from p3_decision import solc

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        def deploy(init):
            return send(init)["contractAddress"]

        def view(target, data):
            out = rpc("eth_call", dict(to=target,data="0x"+data.hex()), "latest")
            return bytes.fromhex(out[2:])

        regular = deploy((root/"P3NativeRegular.init.bin").read_bytes())
        ordinary = deploy((root/"P3NativeOrdinary.init.bin").read_bytes())
        engines = [deploy(previous.read_bytes()), deploy(solc(source(True),Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"))]
        for rate in (5,8):
            profile = pcs.PROFILES[rate]
            key = air.key(profile,True)
            verifier = deploy(air.compile_air(profile,True,regular,ordinary))
            for leg in ("transfer","withdraw"):
                path = root/f"export{rate}"/leg
                assert (path/"program.bin").read_bytes()==key
                proof = (path/"proof.bin").read_bytes()
                public = (path/"public.bin").read_bytes()
                claim = view(verifier,public+proof[:air.HEAD])
                assert len(claim)==608 and claim[:32]==proof[:32]
                assert claim[-24:]==proof[air.HEAD-24:air.HEAD]
                tensor = proof[air.HEAD:air.HEAD+1536]
                def digest(data):
                    return bytes.fromhex(rpc("web3_sha3","0x"+data.hex())[2:])
                wire = claim[:584]+proof[air.HEAD:air.HEAD+3256]
                transcript = pcs.replay(wire,digest=digest,profile=profile)
                extra = proof[air.HEAD+3256:air.HEAD+3256+ring.ADVICE]
                raw = claim[584:]+claim[32:584]+tensor+transcript[:768]+extra
                assert len(raw)==FOLDED and read_tensor(tensor,claim[440:584])==claim[584:]
                for name,data in (("weights",claim[440:584]),("closure",raw)):
                    old,new = [view(engine,data) for engine in engines]
                    assert old==new
                    if name=="weights":
                        assert new==low_weights(data)
                    else:
                        assert len(new)==48 and new[24:]==extra[:24]
                    charges = [int(send(data,a)["gasUsed"],16) for a in engines]
                    print(rate,leg,name,*charges,"saved",charges[0]-charges[1])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths",type=Path,nargs="*")
    cli.add_argument("--browser-export",type=Path,help="replay the funded export5 and export8 packet pairs")
    cli.add_argument("--baseline",type=Path,help="prior folded creation code for --browser-export")
    cli.add_argument("--folded",action="store_true")
    cli.add_argument("--rlib",type=Path)
    cli.add_argument("--prover",type=Path)
    cli.add_argument("--emit",type=Path)
    args=cli.parse_args()
    if args.browser_export or args.baseline:
        if not (args.browser_export and args.baseline) or args.paths or args.emit:
            cli.error("use --browser-export ROOT --baseline PREVIOUS by themselves")
        compare_browser(args.browser_export,args.baseline)
        raise SystemExit(0)
    if not args.paths:
        cli.error("supply at least one fixture directory")
    if args.rlib:
        if not args.prover:
            cli.error("--rlib requires --prover DEST")
        if args.prover.exists():
            cli.error("use --prover alone to reuse the existing executable")
        compile_advice(args.prover,args.rlib)
    if args.folded:
        for path in args.paths:
            proof=advice(path,(path/"draws.bin").read_bytes(),args.prover)
            target=path/"ring-advice.bin"
            if target.exists():
                assert target.read_bytes()==proof
            else:
                target.write_bytes(proof)
    init=compile_ring(args.folded)
    test(init,args.paths,args.folded)
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(init)
