"""Code generation for the binary-linear contraction in RowDirect.sol.in.

C[limbs*k+h] = XOR of weights whose corresponding tower limb h has bit k.
Group four source values per LUT and do 32 parallel nibble transposes.
"""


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


def terminal(field,middle=False):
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
        dest = f'add(base,{32*field.limbs*i})'
        key = f'and(shr({8*i},ix),15)'
        val = f'mload(add(tab,shl(5,{key})))'
        gather.append(f'mstore({dest},xor(mload({dest}),{val}))')
    chain = [f'let v := mload(add(p,{32*(field.limbs-1)}))']
    for j in reversed(range(field.limbs-1)):
        chain.append(f'v := xor(times(stride,v),mload(add(p,{32*j})))')
    value = f'mload(add(p,{32*(field.words-1)}))'
    for j in reversed(range(field.words-1)):
        value = f'xor(mload(add(p,{32*j})),byV({value}))'
    if field.words == 4:
        value = ('xor(xor(mload(p),byV(mload(add(p,32)))),'
                 'byW(xor(mload(add(p,64)),byV(mload(add(p,96))))))')
    src = TEMPLATE.replace('@CUT@','4' if middle else str(field.limbs))
    src = src.replace('@SAVE_PARTIAL@',SAVE_PARTIAL if middle else '')
    src = src.replace('@CHECK_PARTIAL@','mstore(mload(add(costs,128)),xor(computed,sigma))' if middle
                       else 'must(eq(computed,sigma),3)')
    return src.replace('@COMBINE@','\n'.join(chain)).replace('@SLOT_VALUE@',value).replace('@LUT@','\n'.join(lut)).replace('@GATHER@','\n'.join(gather))


SAVE_PARTIAL = """
        let tmp := alloc(9344)
        mstore(add(costs,128),tmp)
        mstore(add(tmp,32),alpha)
        mstore(add(tmp,64),stride)
        mstore(add(tmp,96),defect)
        mcopy(add(tmp,128),rows,1024)
        mcopy(add(tmp,1152),c,8192)
"""

TEMPLATE = """
    function accumulate(values,weights,n,out) {
        let tab := alloc(512)
        calldatacopy(out,calldatasize(),@ACC_BYTES@)
        for {} n {n := sub(n,4)} {
            @LUT@
            let a := mload(values)
            let b := mload(add(values,32))
            let c := mload(add(values,64))
            let d := mload(add(values,96))
            for {let l := 0} lt(l,@LIMBS@) {l := add(l,1)} {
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
            let x := read(calldataload(add(@LANES@,mul(@WIDTH@,i))))
            let j := shl(5,i)
            mstore(add(lanes,j),x)
            p := xor(p,times(x,mload(add(eqBits,j))))
            mstore(add(bits,j),from64(shl(i,1)))
        }
        must(eq(p,read(calldataload(32))),2)
        let sum := alloc(@ACC_BYTES@)
        accumulate(lanes,bits,64,sum)
        for {let h := @LIMBS@} h {} {
            h := sub(h,1)
            for {let k := 32} k {} {
                k := sub(k,1)
                let addr := add(sum,add(mul(@ACC_STEP@,k),shl(5,h)))
                sigma := xor(times(alpha,sigma),mload(addr))
            }
        }
        sigma := xor(sigma,times(eta,read(calldataload(@V@))))
    }
    function bankDot(y,bank,lambdas) -> s {
        // The 72 low coefficients are reserved. Each remaining slot
        // uses adjacent GF64 words and never straddles rows.
        for {let i := 0} lt(i,578) {} {
            let end := add(i,@SLOTS@)
            if gt(end,578) {end := 578}
            let local := 0
            let p := add(y,2304)
            for {} lt(i,end) {i := add(i,1)} {
                let value := @SLOT_VALUE@
                local := xor(local,times(value,mload(bank)))
                p := add(p,@SLOT_STEP@)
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
        let sums := alloc(@ACC_BYTES@)
        accumulate(transformed,lambdas,32,sums)
        let g := alloc(1024)
        let image := 0
        for {let i := 32} i {} {
            i := sub(i,1)
            let p := add(sums,mul(@ACC_STEP@,i))
            @COMBINE@
            image := xor(times(alpha,image),v)
            mstore(add(g,shl(5,i)),v)
        }
        c := add(c,shl(5,l))
        for {let i := 0} lt(i,32) {i := add(i,1)} {
            s := xor(s,times(image,mload(add(c,mul(@ACC_STEP@,i)))))
            let carry := mload(add(g,shl(5,sub(31,i))))
            image := xor(times(alpha,image),times(defect,carry))
            if lt(i,7) {
                feedback(g,i,7,carry)
                feedback(g,i,3,carry)
                feedback(g,i,2,carry)
            }
        }
    }
    function contract(point,lambdas,alpha,y,costs) -> s {
        let rows := alloc(1024)
        let cols := alloc(16384)
        let c := alloc(@ACC_BYTES@)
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
        for {let l := 0} lt(l,@CUT@) {l := add(l,1)} {
            s := xor(s,contractLimb(rows,lambdas,c,l,alpha,stride,defect))
        }
        @SAVE_PARTIAL@
    }
    function binding(point,bank,seed,lambdas,y,costs) -> frame,sigma {
        let p := alloc(@ROUNDS@)
        mstore(p,seed)
        calldatacopy(add(p,32),32,sub(@ROUNDS@,32))
        frame := keccak256(p,@ROUNDS@)
        let alpha := read(frame)
        let eta := read(@ETA@)
        sigma := init(point,alpha,eta)
        mstore(add(costs,96),gas())
        mstore(lambdas,1)
        let step := 32
        for {let i := @ROUNDS@} lt(i,@Y@) {i := add(i,mul(2,@WIDTH@))} {
            let c0 := read(calldataload(i))
            let c2 := read(calldataload(add(i,@WIDTH@)))
            mstore(p,frame)
            calldatacopy(add(p,32),i,mul(2,@WIDTH@))
            frame := keccak256(p,add(32,mul(2,@WIDTH@)))
            let r := read(frame)
            sigma := xor(c0,times(r,xor(xor(sigma,c2),times(r,c2))))
            expand(lambdas,r,step)
            step := shl(1,step)
        }
        mstore(add(costs,128),gas())
        let computed := xor(contract(point,lambdas,alpha,y,costs),times(eta,bankDot(y,bank,lambdas)))
        @CHECK_PARTIAL@
    }
"""


NARROW_OPS = '''
            function times(x,y) -> z {
                let a := limb(x,0)
                let b := limb(x,1)
                let c := limb(x,2)
                let d := limb(x,3)
                let e := limb(y,0)
                let g := limb(y,1)
                let h := limb(y,2)
                let i := limb(y,3)
                let u,v := pair(a,b,e,g)
                let j,k := pair(c,d,h,i)
                let l,m := pair(xor(a,c),xor(b,d),xor(e,h),xor(g,i))
                z := pack(xor(u,f(k,@C2@)),xor(v,f(xor(j,k),@C@)),xor(l,u),xor(m,v))
            }
            function scale64(x,y) -> z {
                let a,b := pair(limb(x,0),limb(x,1),limb(y,0),limb(y,1))
                let c,d := pair(limb(x,2),limb(x,3),limb(y,0),limb(y,1))
                z := pack(a,b,c,d)
            }
            function scale(x,k) -> z {
                z := pack(f(limb(x,0),k),f(limb(x,1),k),f(limb(x,2),k),f(limb(x,3),k))
            }
            function byV(x) -> z {
                let j := limb(x,2)
                let k := limb(x,3)
                z := pack(f(k,@C2@),f(xor(j,k),@C@),xor(limb(x,0),j),xor(limb(x,1),k))
            }
'''
