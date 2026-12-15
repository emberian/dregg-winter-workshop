"""Code generation for the binary-linear contraction in RowDirect.sol.in.

C[4*k+h] = XOR of weights whose corresponding tower limb h has bit k.
Group four source values per LUT and do 32 parallel nibble transposes.
"""
from tower_fold import W

PREFIX = """
    for {let i := 0} lt(i,20) {i := add(i,1)} {
        mstore(add(point,shl(5,i)),read(pairHash(seed,i)))
    }
    for {let j := 0} lt(j,578) {j := add(j,1)} {
        mstore(add(bank,shl(5,j)),read(pairHash(seed,add(j,20))))
    }
    mstore(add(costs,32),gas())
    mstore(add(costs,64),gas())
"""


def terminal():
    lut = []
    for i in range(1,16):
        k = i.bit_length()-1
        prev = i ^ (1 << k)
        value = f'mload(add(weights,{32*k}))'
        if prev:
            value = f'xor({value},mload(add(tab,{32*prev})))'
        lut.append(f'mstore(add(tab,{32*i}),{value})')
    gather = []
    for i in range(32):
        dest = f'add(base,{128*i})'
        key = f'and(shr({8*i},ix),15)'
        val = f'mload(add(tab,shl(5,{key})))'
        gather.append(f'mstore({dest},xor(mload({dest}),{val}))')
    return TEMPLATE.replace('@LUT@','\n'.join(lut)).replace('@GATHER@','\n'.join(gather))


TEMPLATE = """
    function accumulate(values,weights,n,out) {
        let tab := alloc(512)
        calldatacopy(out,calldatasize(),4096)
        for {} n {n := sub(n,4)} {
            @LUT@
            let a := mload(values)
            let b := mload(add(values,32))
            let c := mload(add(values,64))
            let d := mload(add(values,96))
            for {let l := 0} lt(l,4) {l := add(l,1)} {
                let base := add(out,shl(5,l))
                let ix := pack(limb(a,l),limb(b,l),limb(c,l),limb(d,l))
                @GATHER@
            }
            values := add(values,128)
            weights := add(weights,128)
        }
    }
    function init(point,alpha,eta) -> sigma {
        let lanes := alloc(2048)
        let eqBits := alloc(2048)
        let bits := alloc(2048)
        eqs(eqBits,point,6)
        let p := 0
        for {let i := 0} lt(i,64) {i := add(i,1)} {
            let x := read(calldataload(add(64,shl(4,i))))
            let j := shl(5,i)
            mstore(add(lanes,j),x)
            p := xor(p,times(x,mload(add(eqBits,j))))
            mstore(add(bits,j),from64(shl(i,1)))
        }
        must(eq(p,read(calldataload(32))),2)
        let sum := alloc(4096)
        accumulate(lanes,bits,64,sum)
        for {let h := 4} h {} {
            h := sub(h,1)
            for {let k := 32} k {} {
                k := sub(k,1)
                let addr := add(sum,add(shl(7,k),shl(5,h)))
                sigma := xor(times(alpha,sigma),mload(addr))
            }
        }
        sigma := xor(sigma,times(eta,read(calldataload(48))))
    }
    function bankDot(y,bank,lambdas) -> s {
        // The 72 low coefficients are reserved. Each remaining slot
        // uses two adjacent GF64 words and never straddles rows.
        for {let i := 0} lt(i,578) {} {
            let end := add(i,192)
            if gt(end,578) {end := 578}
            let local := 0
            let p := add(y,2304)
            for {} lt(i,end) {i := add(i,1)} {
                let value := xor(mload(p),byV(mload(add(p,32))))
                local := xor(local,times(value,mload(bank)))
                p := add(p,64)
                bank := add(bank,32)
            }
            s := xor(s,times(local,mload(lambdas)))
            lambdas := add(lambdas,32)
        }
    }
    // Insert the current overflow into future overflow positions. For
    // k < 32 only the x^7, x^3 and x^2 terms can feed back a second time.
    function feedback(g,k,end,carry) {
        if lt(k,end) {
            let p := add(g,shl(5,sub(sub(end,1),k)))
            mstore(p,xor(mload(p),carry))
        }
    }
    function contractLimb(rows,lambdas,c,l,alpha,stride,defect) -> s {
        let transformed := alloc(1024)
        for {let i := 0} lt(i,1024) {i := add(i,32)} {
            let v := mload(add(rows,i))
            if l {v := times(v,shl(l,1))}
            mstore(add(transformed,i),v)
        }
        let sums := alloc(4096)
        accumulate(transformed,lambdas,32,sums)
        let g := alloc(1024)
        let image := 0
        for {let i := 32} i {} {
            i := sub(i,1)
            let p := add(sums,shl(7,i))
            let v := mload(add(p,96))
            v := xor(times(stride,v),mload(add(p,64)))
            v := xor(times(stride,v),mload(add(p,32)))
            v := xor(times(stride,v),mload(p))
            image := xor(times(alpha,image),v)
            mstore(add(g,shl(5,i)),v)
        }
        c := add(c,shl(5,l))
        for {let i := 0} lt(i,32) {i := add(i,1)} {
            s := xor(s,times(image,mload(add(c,shl(7,i)))))
            let carry := mload(add(g,shl(5,sub(31,i))))
            image := xor(times(alpha,image),times(defect,carry))
            if lt(i,7) {
                feedback(g,i,7,carry)
                feedback(g,i,3,carry)
                feedback(g,i,2,carry)
            }
        }
    }
    function contract(point,lambdas,alpha,y) -> s {
        let rows := alloc(1024)
        let cols := alloc(16384)
        let c := alloc(4096)
        eqs(cols,add(point,192),9)
        eqs(rows,add(point,480),5)
        accumulate(cols,y,456,c)
        let x2 := times(alpha,alpha)
        let x3 := times(alpha,x2)
        let x4 := times(x2,x2)
        let x8 := times(x4,x4)
        let x16 := times(x8,x8)
        let stride := times(x16,x16)
        let defect := xor(xor(1,stride),xor(xor(x2,x3),times(x3,x4)))
        for {let l := 0} lt(l,4) {l := add(l,1)} {
            s := xor(s,contractLimb(rows,lambdas,c,l,alpha,stride,defect))
        }
    }
    function binding(point,bank,seed,lambdas,y,costs) -> frame,sigma {
        let p := alloc(1088)
        mstore(p,seed)
        calldatacopy(add(p,32),32,1056)
        frame := keccak256(p,1088)
        let alpha := read(frame)
        let eta := read(shl(128,frame))
        sigma := init(point,alpha,eta)
        mstore(add(costs,96),gas())
        mstore(lambdas,1)
        let step := 32
        for {let i := 1088} lt(i,1248) {i := add(i,32)} {
            let roundData := calldataload(i)
            let c0 := read(roundData)
            let c2 := read(shl(128,roundData))
            frame := pairHash(frame,roundData)
            let r := read(frame)
            sigma := xor(c0,times(r,xor(xor(sigma,c2),times(r,c2))))
            expand(lambdas,r,step)
            step := shl(1,step)
        }
        mstore(add(costs,128),gas())
        let computed := xor(contract(point,lambdas,alpha,y),times(eta,bankDot(y,bank,lambdas)))
        must(eq(computed,sigma),3)
    }
"""
