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


def _weights():
    # A column pair occupies the low two bits of each byte. Multiplying
    # by 65 places two pairs together at positions 6..9 every 16 bits.
    _,inv=matrices()
    def reverse(i):
        raw=inv[2*(i//4)+32*(i&1)+(i//2)%2]
        return int.from_bytes(raw.to_bytes(8,'little'),'big')
    setup=' '.join(f'mstore(add(tab,{512*(i//4)+32*(8+i%4)}),{reverse(i)})' for i in range(64))
    loads=xor(f'mload(add(add(tab,{i*512}),and(shr({1+16*i},v),480)))' for i in range(16))
    return """
        function inverseTable(tab) {
            @SETUP@
            for {let start:=tab} lt(start,add(tab,8192)) {start:=add(start,512)} {
                mstore(start,0)
                let ptr:=add(start,256)
                for {let size:=32} lt(size,512) {size:=shl(1,size)} {
                    let x:=mload(ptr)
                    ptr:=add(ptr,32)
                    for {let p:=start} lt(p,add(start,size)) {p:=add(p,32)} {
                        mstore(add(p,size),xor(x,mload(p)))
                    }
                }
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
                let x:=readF(tab,pos)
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
    layers=' '.join(f'butterfly(p,{1<<i},{((1<<64)-1)//(1+(1<<(1<<i)))})' for i in range(6))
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
        function transpose(p,src) {
            for {let i:=0} lt(i,512) {i:=add(i,8)} {
                mstore(add(p,shl(2,i)),swap(shr(192,calldataload(add(src,i)))))
            }
            @LAYERS@
        }
        function column(tab,p) -> limbValue {
            limbValue:=decodeWord(tab,shl(192,swap(mload(p))))
        }
        function validate(tab) {
            let base:=0x15000
            for {let i:=0} lt(i,1536) {i:=add(i,512)} {
                transpose(add(base,shl(2,i)),add(576,i))
            }
            for {let p:=base} lt(p,add(base,2048)) {p:=add(p,32)} {
                let x:=column(tab,p)
                let y:=column(tab,add(p,2048))
                let z:=column(tab,add(p,4096))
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
    """.replace("@LAYERS@",layers)


def source(folded=False):
    # The high 17 coordinates are unchanged. The low six precede the
    # tensor, shifting every subsequent byte of the old fixed schedule.
    check=ring.fixed().split('        function eqLow',1)[1]
    body=ring.folded_body() if folded else ring.direct()
    common='        function eqLow'+check+body
    offsets=(432,1968,1992,2136,2736,2760,2776)
    common=re.sub(r"\b(?:"+"|".join(map(str,offsets))+r")\b",lambda m:str(int(m[0])+144),common)
    common=common.replace(ring.DOMAIN.decode(),DOMAIN.decode())
    # Keep the byte LUT conversion shared with P3Fold.
    init=conversion().split('function readFold64')[0].replace('initFoldBasis','initialize')
    read=ring.basis()
    read=read[read.index("function readK("):read.index("function serialize(")]
    fns=ring.field()+init+read+_weights()+_validate()+common
    src="""// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3NativeRing {
    fallback() external {
        assembly ("memory-safe") {
            @FUNCTIONS@
            if iszero(or(eq(calldatasize(),144),eq(calldatasize(),@LENGTH@))) {revert(0,0)}
            let tab:=mload(64)
            mstore(64,0x17000)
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
    # Independent host check of the optional Rust implementation.
    from p3_transcript import cast_hash
    read=lambda k:int.from_bytes(raw[k:k+24],"little")
    wire=lambda v:v.to_bytes(24,'little')
    terms=ring.orbit([read(24+24*i) for i in range(17)])
    values=[read(2112+24*i) for i in [*range(8),*reversed(ring.FOLD)]]
    current=ring.evaluate(terms,0,192,values)
    result=bytearray(wire(current))
    state=cast_hash(DOMAIN+raw+bytes(result))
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
            q.append(ring.mul(diff,ring.inv(ring.mul64(k,k^1))))
        for i in range(1,24):
            for j in reversed(range(i,24)):
                q[j]=ring.mul(q[j]^q[j-1],ring.inv((j+2)^(j+2-i)))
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


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths",type=Path,nargs="+")
    cli.add_argument("--folded",action="store_true")
    cli.add_argument("--rlib",type=Path)
    cli.add_argument("--prover",type=Path)
    cli.add_argument("--emit",type=Path)
    args=cli.parse_args()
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
