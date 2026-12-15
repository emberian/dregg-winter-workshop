"""Plonky3 keccak64 deferred bit-ring check on the Osaka EVM.

One weighted opening. Caller authenticates 32 transcript draws. This
component returns the claimed sum and the weight at the WHIR point.
"""
import argparse
from pathlib import Path
import json
from tempfile import TemporaryDirectory
import subprocess

from p3_fold import pack64, mul64, mul
from row_effects import local_osaka, transaction_sender
from row_wide import WIDE_OPS
from tower_fold import W, M, matrices, xor

FOLD = [*range(11,15), *range(17,21), *range(23,32)]
LENGTH = 24 + 408 + 1536 + 768


def payload(path, draws, folded=False):
    path = Path(path)
    data = b''.join((path/(k+".bin")).read_bytes() for k in ("value","point","tensor")) + draws[:768]
    assert len(data) == LENGTH
    return data+(path/"ring-advice.bin").read_bytes() if folded else data


def basis():
    # The three polynomial limbs use the same wire-to-quadratic basis.
    fw = [pack64(1 << (i ^ 56)) for i in range(64)]
    _, inv = matrices()
    fwd = ' '.join(f'mstore(add(tab,{8192*(i//8)+32*(128+i%8)}),{x})' for i,x in enumerate(fw))
    loads = xor(f'mload(add(tab,add({8192*i},and(shr({187+8*i},x),8160))))' for i in range(8))
    inverse = ' '.join(f'mstore(add(table,{i*32}),{sum(inv[4*i+j]<<(64*j) for j in range(4))})' for i in range(16))
    return f"""
        function initialize(tab) {{
            {fwd}
            for {{let p:=tab}} lt(p,add(tab,65536)) {{p:=add(p,8192)}} {{
                let source:=add(p,4096)
                mstore(p,0)
                for {{let d:=32}} lt(d,8192) {{d:=shl(1,d)}} {{
                    let v:=mload(source)
                    source:=add(source,32)
                    for {{let i:=0}} lt(i,d) {{i:=add(i,32)}} {{
                        mstore(add(add(p,i),d),xor(mload(add(p,i)),v))
                    }}
                }}
            }}
        }}
        function readK(tab,src) -> value {{ value:=decodeWord(tab,calldataload(src)) }}
        function decodeWord(tab,x) -> value {{
            value:={loads}
        }}
        function readF(tab,p) -> value {{
            value:=or(readK(tab,p),or(shl(2,readK(tab,add(p,8))),shl(4,readK(tab,add(p,16)))))
        }}
        function swap(x) -> v {{
            x:=or(shl(8,and(x,0xff00ff00ff00ff)),and(shr(8,x),0xff00ff00ff00ff))
            x:=or(shl(16,and(x,0xffff0000ffff)),and(shr(16,x),0xffff0000ffff))
            v:=or(shl(32,and(x,0xffffffff)),shr(32,x))
        }}
        function serialize(table,dest,x) {{
            for {{let j:=0}} lt(j,3) {{j:=add(j,1)}} {{
                let v:=0
                for {{let k:=0}} lt(k,64) {{k:=add(k,1)}} {{
                    if and(1,shr(add(shl(3,and(k,31)),shr(5,k)),x)) {{
                        v:=xor(v,shr(shl(6,and(k,3)),mload(add(table,shl(5,shr(2,k))))))
                    }}
                }}
                mstore(add(dest,mul(8,j)),shl(192,swap(and(v,0xffffffffffffffff))))
                x:=shr(2,x)
            }}
        }}
        function complete(table,total,weight) {{
            {inverse}
            serialize(table,0,total)
            serialize(table,24,weight)
            return(0,48)
        }}
    """


def field():
    return """
        function limb(x,i) -> a { a:=and(shr(i,x),@W@) }
        function f(x,y) -> a { a:=and(mulmod(x,y,@M@),@W@) }
        function pack(a,b,c,d) -> v { v:=or(or(a,shl(1,b)),or(shl(2,c),shl(3,d))) }
        function pair(a,b,c,d) -> lo,hi {
            let v:=f(a,c)
            lo:=xor(v,f(f(b,d),@C@))
            hi:=xor(v,f(xor(a,b),xor(c,d)))
        }
        function twist(x) -> z {
            let a:=and(x,@P@)
            let b:=and(shr(2,x),@P@)
            let c:=and(shr(4,x),@P@)
            z:=or(a,or(shl(2,c),shl(4,xor(b,c))))
        }
        function squareK(x) -> y {
            let h:=limb(x,1)
            let k:=f(h,h)
            let l:=limb(x,0)
            y:=or(xor(f(l,l),f(@C@,k)),shl(1,k))
        }
        function square(x) -> y {
            let a:=squareK(x)
            let b:=squareK(shr(2,x))
            let c:=squareK(shr(4,x))
            y:=or(a,or(shl(2,c),shl(4,xor(b,c))))
        }
    """ + WIDE_OPS


def fixed():
    # Sent tensor row j is packed in K. Pairing the transpose with low
    # weights X^k equals Horner on each group of 64 rows separately.
    return """
        function validate() {
            for {let limbNo:=0} lt(limbNo,3) {limbNo:=add(limbNo,1)} {
                let p:=add(432,mul(limbNo,512))
                let z:=0
                for {let i:=512} i {} {
                    i:=sub(i,8)
                    z:=xor(xor(and(shl(1,z),0xffffffffffffffff),mul(27,shr(63,z))),
                        swap(shr(192,calldataload(add(p,i)))))
                }
                if iszero(eq(z,swap(shr(192,calldataload(mul(limbNo,8)))))) {revert(0,0)}
            }
        }
        function eqLow(tab,eqs) {
            mstore(eqs,1)
            let end:=32
            for {let i:=7} gt(i,1) {i:=sub(i,1)} {
                let r:=readF(tab,add(1968,mul(24,i)))
                for {let j:=0} lt(j,end) {j:=add(j,32)} {
                    let p:=add(eqs,j)
                    let w:=times(mload(p),r)
                    mstore(add(p,end),w)
                    mstore(p,xor(w,mload(p)))
                }
                end:=shl(1,end)
            }
        }
        function sumRows(tab,eqs,j) -> acc {
            let first:=add(432,mul(j,512))
            for {let i:=0} lt(i,512) {i:=add(i,8)} {
                acc:=xor(acc,scale64(mload(add(eqs,shl(2,i))),readK(tab,add(first,i))))
            }
        }
        function sumTensor(tab,eqs,h) -> total {
            let a:=readF(tab,1968)
            let b:=readF(tab,1992)
            let ab:=times(a,b)
            mstore(h,xor(1,xor(ab,xor(a,b))))
            mstore(add(h,32),xor(ab,b))
            mstore(add(h,64),xor(ab,a))
            for {let j:=0} lt(j,3) {j:=add(j,1)} {
                total:=xor(total,times(mload(add(h,mul(j,32))),sumRows(tab,eqs,j)))
            }
        }
    """


def inv(x):
    v=x
    for _ in range(62):
        v=mul64(mul64(v,v),x)
    return mul64(v,v)



SHIFT = [96,48,24,12,6,3]
DOMAIN = b"P3Ring/weight/v1"
ADVICE = 3624


def sq(x):
    return mul(x,x)


def frob(x,n):
    for _ in range(n):
        x=sq(x)
    return x


def cube(x):
    # Multiplication by the cubic generator Z.
    high=x>>128
    return ((x<<64)&((1<<192)-1))^high^(high<<64)


def low_table(r):
    out=[1]
    for x in reversed(r):
        hi=[mul(x,y) for y in out]
        out=[a^b for a,b in zip(out,hi)]+hi
    return out


def orbit(high):
    # Cache the fixed left leg of all 192 tensor embeddings.
    z=2
    denom=inv(5)
    result=[]
    for _ in range(192):
        result.append((high,z,denom))
        high=[sq(x) for x in high]
        z=mul64(z,z)
        denom=mul64(denom,denom)
    return result


def evaluate(terms, at, end, values):
    x,y=values[:8],values[8:]
    weights=low_table(x[2:])
    w=low_table(x[:2])
    zweight=[]
    z1,z2=w[1],w[2]
    for _ in range(3):
        zweight.append(w[0]^cube(cube(z1)^z2))
        z1,z2=z1^z2,z1
    s=0
    for j in range(at,end):
        a,d,denom=terms[j]
        p=1
        for u,v in zip(a,y,strict=True):
            p=mul(p,1^u^v)
        q=0
        for c in weights:
            q=c^mul(q,d)
        m,n,o,h=weights[:4]
        q^=m^o^h^mul(d,n^o^mul(d,m^n^mul(d,m)))
        s^=mul(mul(p,zweight[j%3]),mul(q,denom))
    return s


def advice(path,draws):
    from p3_transcript import cast_hash
    out=payload(path,draws)
    read=lambda i:int.from_bytes(out[i:i+24],"little")
    encode=lambda t:t.to_bytes(24,"little")
    terms=orbit([read(24+i*24) for i in range(17)])
    values=[read(1968+i*24) for i in [*range(8),*reversed(FOLD)]]
    current=evaluate(terms,0,192,values)
    data=bytearray(encode(current))
    state=cast_hash(DOMAIN+out+bytes(data))
    at=0
    for m in SHIFT:
        at+=m
        delta=[x^frob(x,m) for x in values]
        def line(t):
            return [u^mul(t,d) for u,d in zip(values,delta)]
        v=evaluate(terms,at,at+m,values)
        u=frob(current^v,m)
        q=[]
        for k in range(2,26):
            diff=evaluate(terms,at,at+m,line(k))^v^mul(u^v,k)
            q.append(mul(diff,inv(mul64(k,k^1))))
        for depth in range(1,24):
            for j in reversed(range(depth,24)):
                q[j]=mul(q[j]^q[j-1],inv((j+2)^(j+2-depth)))
        message=b"".join(map(encode,[v,*q]))
        data.extend(message)
        state=cast_hash(state+message)
        t=int.from_bytes(state[:24],"little")
        vq=q[-1]
        for i in reversed(range(23)):
            vq=q[i]^mul(t^(i+2),vq)
        current=v^mul(t,u^v^mul(t^1,vq))
        values=line(t)
        assert current==evaluate(terms,at,at+m,values)
    assert len(data)==ADVICE
    return bytes(data)


def direct():
    # CRT evaluation of EF tensor EF at the 192 Frobenius embeddings.
    # Dual coefficients of K and cubic Z have periods 64 and 3.
    x=2
    basis=[]
    for _ in range(64):
        basis.append((x,inv(1^mul64(x,x))))
        x=mul64(x,x)
    constants=' '.join(f'mstore({0x12000+32*i},{pack64(x) | pack64(y)<<2})'
                       for i,(x,y) in enumerate(basis+basis[:5]))
    points="""
        for {let i:=0} lt(i,17) {i:=add(i,1)} {
            mstore(add(0x13000,mul(i,32)),readF(tab,add(24,mul(i,24))))
            let k:=byte(i,@DRAWS@)
            mstore(add(0x13400,mul(i,32)),xor(1,readF(tab,add(1968,mul(k,24)))))
        }
    """.replace("@DRAWS@","0x"+bytes(reversed(FOLD)).hex()+"00"*15)
    return """
        function initPowers() { @DPOW@ }
        function prep(tab) { @POINTS@ }
        function dualX(eqs,vars,dptr) -> v {
            let p:=1
            for {let i:=0} lt(i,192) {i:=add(i,32)} {
                let z:=mload(add(vars,i))
                let k:=mload(add(dptr,i))
                p:=times(p,xor(z,scale64(xor(1,z),k)))
            }
            let d:=mload(dptr)
            let a:=mload(eqs)
            let b:=mload(add(eqs,32))
            let c:=mload(add(eqs,64))
            let e:=mload(add(eqs,96))
            // Add d^3+ d^2+1, d^2+d, d+1, 1 corrections.
            let u:=xor(a,b)
            let m:=xor(b,c)
            let q:=xor(a,xor(c,e))
            q:=xor(q,scale64(xor(m,scale64(xor(u,scale64(a,d)),d)),d))
            v:=scale64(xor(p,q),shr(2,d))
        }
        function three() -> p,q,r {
            p:=1
            q:=1
            r:=1
            for {let src:=0x13000} lt(src,0x13220) {src:=add(src,32)} {
                let x:=mload(src)
                let b:=mload(add(src,1024))
                p:=times(p,xor(x,b))
                q:=times(q,xor(twist(x),b))
                r:=times(r,xor(twist(twist(x)),b))
                mstore(src,square(x))
            }
        }
        function weightAt(tab,eqs,h) -> value {
            initPowers()
            prep(tab)
            // 1, Z^2, Z are the duals of 1,Z,Z^2.
            let a:=mload(h)
            let b:=mload(add(h,32))
            let c:=mload(add(h,64))
            let z0:=xor(a,xor(byV(byV(b)),byV(c)))
            let z1:=xor(a,xor(byV(b),byV(byV(xor(b,c)))))
            let z2:=xor(a,xor(byV(xor(b,c)),byV(byV(c))))
            for {let j:=0} lt(j,6) {j:=add(j,1)} {
                mstore(add(0x13800,mul(32,j)),readF(tab,sub(2136,mul(24,j))))
            }
            for {let d:=0x12000} lt(d,0x12800) {d:=add(d,32)} {
                let u,v,w:=three()
                let p:=xor(times(u,z0),xor(times(v,z1),times(w,z2)))
                value:=xor(value,times(p,dualX(eqs,0x13800,d)))
                let old:=z0
                z0:=z1
                z1:=z2
                z2:=old
            }
        }
    """.replace("@DPOW@",constants).replace("@POINTS@",points)



def folded_body():
    # Fold the sum along six Frobenius intervals, leaving t=189..191.
    # All shift sizes are multiples of three, so the cubic basis stays fixed.
    shared=direct().split("        function three()")[0]
    smallD=shared[shared.index("function initPowers"):shared.index("function prep")]
    tail=[s for i,s in enumerate(smallD.split("mstore(")[1:]) if i>=61]
    shared=shared.replace(smallD,"function initPowers() { "+"".join("mstore("+s.split(")")[0]+") " for s in tail)+"} ")
    nodes=" ".join(f"mstore({0x13a00+32*i},{pack64(i+2)})" for i in range(23))
    return shared+"""
        function shift(x,n) -> v {
            v:=x
            if and(n,32) { v:=xor(v,and(shr(1,v),mul(@W@,21))) }
            for {let j:=and(n,31)} j {j:=sub(j,1)} {
                v:=or(squareK(v),or(shl(2,squareK(shr(2,v))),shl(4,squareK(shr(4,v)))))
            }
        }
        function foldLine(tab,s,at,n,t) -> result {
            let v:=readF(tab,at)
            let u:=shift(xor(s,v),n)
            let q:=readF(tab,add(at,576))
            for {let j:=23} j {} {
                j:=sub(j,1)
                let x:=xor(t,mload(add(0x13a00,mul(j,32))))
                q:=xor(readF(tab,add(at,mul(add(j,1),24))),times(q,x))
            }
            result:=xor(v,times(t,xor(xor(u,v),times(xor(t,1),q))))
            for {let p:=0x13400} lt(p,0x13720) {p:=add(p,32)} {
                let x:=mload(p)
                mstore(p,xor(x,times(t,xor(x,shift(x,n)))))
            }
        }
        function tail(eqs) -> result {
            let a:=mload(0x13620)
            let b:=mload(0x13640)
            let ab:=times(a,b)
            let z0:=xor(1,xor(ab,xor(a,b)))
            let z1:=xor(ab,b)
            let z2:=xor(ab,a)
            mstore(eqs,1)
            let width:=32
            for {let i:=0} lt(i,192) {i:=add(i,32)} {
                let x:=mload(sub(0x13700,i))
                mstore(add(0x13800,i),x)
                if lt(i,64) {
                    for {let j:=0} lt(j,width) {j:=add(j,32)} {
                        let p:=add(eqs,j)
                        let v:=times(x,mload(p))
                        mstore(add(p,width),v)
                        mstore(p,xor(v,mload(p)))
                    }
                    width:=shl(1,width)
                }
            }
            let prefix:=1
            for {let k:=64} lt(k,192) {k:=add(k,32)} {
                prefix:=times(prefix,xor(1,mload(add(0x13800,k))))
            }
            for {let k:=0} lt(k,128) {k:=add(k,32)} {
                let addr:=add(eqs,k)
                mstore(addr,times(prefix,mload(addr)))
            }
            for {let d:=0x127a0} lt(d,0x12800) {d:=add(d,32)} {
                let p:=xor(z0,cube(xor(cube(z1),z2)))
                let old:=z1
                z1:=xor(z1,z2)
                z2:=old
                for {let loc:=0x13000} lt(loc,0x13220) {loc:=add(loc,32)} {
                    let x:=mload(loc)
                    p:=times(p,xor(x,mload(add(loc,1024))))
                    mstore(loc,square(x))
                }
                result:=xor(result,times(p,dualX(eqs,0x13800,d)))
            }
        }
        function cube(x) -> y { y:=byV(x) }
        function weightAt(tab,eqs,h) -> value {
            initPowers()
            prep(tab)
            @NODES@
            for {let k:=0} lt(k,17) {k:=add(k,1)} {
                let p:=add(0x13000,mul(k,32))
                // Inverse cube of Frobenius = F^189 = F^61 on the base field.
                mstore(p,shift(mload(p),61))
            }
            for {let j:=0} lt(j,8) {j:=add(j,1)} {
                mstore(add(0x13620,mul(j,32)),readF(tab,add(1968,mul(j,24))))
            }
            value:=readF(tab,2736)
            let s:=value
            let ctx:=0x14000
            mstore(ctx,"P3Ring/weight/v1")
            calldatacopy(add(ctx,16),0,2760)
            let digest:=keccak256(ctx,2776)
            for {let i:=0} lt(i,6) {i:=add(i,1)} {
                let pos:=add(2760,mul(600,i))
                mstore(ctx,digest)
                calldatacopy(add(ctx,32),pos,600)
                digest:=keccak256(ctx,632)
                mstore(ctx,digest)
                let t:=or(decodeWord(tab,mload(ctx)),or(shl(2,decodeWord(tab,mload(add(ctx,8)))),shl(4,decodeWord(tab,mload(add(ctx,16))))))
                s:=foldLine(tab,s,pos,shr(i,96),t)
            }
            if iszero(eq(s,tail(eqs))) {revert(0,0)}
        }
    """.replace('@NODES@',nodes)


def source(folded=False):
    functions = field() + basis() + fixed() + (folded_body() if folded else direct())
    src = """// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3Ring {
    fallback() external {
        assembly ("memory-safe") {
            @FUNCTIONS@
            if iszero(eq(calldatasize(),2736)) {revert(0,0)}
            validate()
            let tab:=mload(64)
            mstore(64,0x15000)
            initialize(tab)
            let eqs:=0x10800
            let h:=0x11100
            eqLow(tab,eqs)
            let total:=sumTensor(tab,eqs,h)
            let weight:=weightAt(tab,eqs,h)
            complete(tab,total,weight)
        }
    }
}
"""
    return src.replace("2736))", "6360))" if folded else "2736))").replace("@FUNCTIONS@",functions).replace("@M@",M).replace("@W@",W).replace("@C@",hex(1<<200)).replace("@P@",hex(3*int(W,16)))


def compile_ring(src):
    with TemporaryDirectory() as t:
        root=Path(t)
        (root/"src").mkdir()
        (root/"src/P3Ring.sol").write_text(src)
        subprocess.run(["forge","build","--offline","-j1","--use","0.8.30","--via-ir","--optimize","--optimizer-runs","10000","--evm-version","cancun","--silent"],cwd=root,check=True)
        obj=json.loads((root/"out/P3Ring.sol/P3Ring.json").read_text())
        return bytes.fromhex(obj["bytecode"]["object"][2:])


def test(init,paths,folded=False):
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        addr=send(init)['contractAddress']
        for path in paths:
            data=payload(path,(path/"draws.bin").read_bytes(),folded)
            expected=(path/"ring.bin").read_bytes()
            out=bytes.fromhex(rpc("eth_call",dict(to=addr,data="0x"+data.hex()),"latest")[2:])
            gas=int(send(data,addr)['gasUsed'],16)
            print(path.name,gas,len(data),len(init),out.hex(),flush=True)
            assert out==expected,(out.hex(),expected.hex())
            for i in ((0,432,1967,2736,2760,6359) if folded else (0,432,1967)):
                bad=bytearray(data)
                bad[i]^=1
                send(bad,addr,False)


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("paths",type=Path,nargs="+")
    cli.add_argument("--emit",type=Path)
    cli.add_argument("--folded",action="store_true")
    args=cli.parse_args()
    if args.folded:
        for path in args.paths:
            target=path/"ring-advice.bin"
            if not target.exists():
                target.write_bytes(advice(path,(path/"draws.bin").read_bytes()))

    code=compile_ring(source(args.folded))
    print("created",len(code),flush=True)
    test(code,args.paths,args.folded)
    if args.emit:
        args.emit.write_bytes(code)
