"""Price the compiled bank with a *synthetic* upstream transcript.

The public statement and sends determine challenges. The 578 weights and
the 571-send dot are computed on-chain. The actual bank evaluation V is
opened honestly. The gap R xor V is returned, never a payment acceptance.
"""
from functools import reduce
from operator import xor

from native_basis import transport
from row_binary import CONSTANTS, allocate, compile_pages, interleave
from row_direct import BANK, NARROW
from row_effects import transaction_sender, word
from row_uniform import variant

MESSAGE_BYTES = (571+7)*16
TAIL = 352+MESSAGE_BYTES+1280
OMIT = (97,521,524,527,530,533,536)


def tape(field,rng,statement,seed,digest):
    assert len(statement) == 352+1280 and digest(statement[352:])==statement[320:352]
    frame = digest(seed+digest(statement[:352]))
    size_bytes = field.size
    messages = rng.randbytes(BANK*size_bytes)
    pos, rounds = 0,[]
    for i in range(264):
        size = size_bytes*(3 if i < 50 else 2)
        frame = digest(frame+messages[pos:pos+size])
        rounds.append(field.read(frame))
        pos += size
    assert pos == len(messages)
    extra = [field.read(digest(frame+word(i))) for i in range(49)]
    bits = field.eq(extra[37:43])
    public = []
    for i in range(0,352,8):
        x = int.from_bytes(statement[i:i+8],'little')
        public.append(reduce(xor,(v for j,v in enumerate(bits) if x>>j & 1),0))
    sent = [field.read(messages[i:i+size_bytes]) for i in range(0,len(messages),size_bytes)]
    inputs = [transport(x) for x in [0]+CONSTANTS]+rounds+extra+public+sent[571:]
    return rounds[243:263],frame,inputs,sent[:571],statement[:352]+messages+statement[352:]


def evaluate(field,model,inputs,sent,p):
    values = inputs+[p]
    assert len(values)==len(model.inputs)==371
    for k,a,b in model.ops:
        values.append(field.mul(values[a],values[b]) if k else values[a]^values[b])
    residual,*bank = (values[i] for i in model.outputs)
    assert len(bank)==BANK and all(bank)
    start = residual
    residual ^= field.dot([v for i,v in enumerate(bank) if i not in OMIT],sent)
    return bank,residual,start


def deploy_pages(rpc,tmp,field=NARROW):
    bits = field.size*8
    model = variant()
    size,pages,_,positions = allocate(model,bits)
    _,code = compile_pages(tmp,size,pages,bits=bits)
    send = transaction_sender(rpc)
    setup,steps = 0,[]
    for init in code:
        receipt = send(init)
        addr = receipt['contractAddress']
        assert rpc('eth_getCode',addr,'latest') == '0x'+init[11:].hex()
        setup += int(receipt['gasUsed'],16)
        steps.append(f'page(regs,{size*32},{addr})')
    print('Lean pages, setup gas:',len(steps),setup,flush=True)
    constants = [f'mstore(add(regs,{32*i}),0x{interleave(transport(x)).hex()})'
                 for i,x in enumerate([0]+CONSTANTS)]
    positions = b''.join((32*i).to_bytes(2,'big') for i in positions)
    offsets = [f'mstore(add(offsets,{i}),0x{positions[i:i+32].hex().ljust(64,"0")})'
               for i in range(0,len(positions),32)]
    holes = 0
    for i in OMIT:
        if i != 97:
            holes |= 1 << (i-512)
    src = PREFIX.replace('@DOT@',DOT if bits < 256 else '')
    src = src.replace('@BIND@','seed := pairHash(seed,r)' if bits < 256 else '')
    for key,val in [('TAIL',352+578*field.size+1280),('FIELD',field.size),
                    ('OPENED',352+571*field.size),('ENVELOPE',352+578*field.size),('REGSIZE',size*32),('CONSTANTS','\n'.join(constants)),
                    ('STEPS','\n'.join(steps)),('OFFSETS','\n'.join(offsets)),('HOLES',holes)]:
        src = src.replace(f'@{key}@',str(val))
    return model,src


DOT = """
            if iszero(or(eq(i,97),and(shr(sub(i,512),@HOLES@),1))) {
                r := xor(r,times(w,read(calldataload(p))))
                p := add(p,@FIELD@)
            }
"""

PREFIX = """
    function page(p,n,addr) {
        if iszero(staticcall(gas(),addr,p,n,p,n)) { revert(0,0) }
        must(eq(returndatasize(),n),20)
    }
    function gather(regs,offsets,i) -> w {
        w := mload(add(regs,shr(240,mload(add(offsets,shl(1,i))))))
    }
    function publicInputs(regs,base) {
        // Six binary coordinates project each little-endian public u64.
        let e := alloc(2048)
        eqs(e,add(regs,9824),6)
        let tab := alloc(8192)
        for {let i := 0} lt(i,64) {i := add(i,1)} {
            let p := add(tab,shl(9,shr(2,i)))
            let step := shl(and(i,3),32)
            let v := mload(add(e,shl(5,i)))
            for {let j := 0} lt(j,step) {j := add(j,32)} {
                mstore(add(add(p,j),step),xor(mload(add(p,j)),v))
            }
        }
        for {let k := 0} lt(k,352) {k := add(k,8)} {
            let x := calldataload(add(base,k))
            let z := 0
            for {let i := 0} lt(i,8192) {i := add(i,1024)} {
                let ptr := add(tab,i)
                z := xor(z,mload(add(ptr,shl(5,and(shr(248,x),15)))))
                z := xor(z,mload(add(add(ptr,512),shl(5,shr(252,x)))))
                x := shl(8,x)
            }
            mstore(add(add(regs,10208),shl(2,k)),z)
        }
    }
    function prefix(regs,coords,initial,base) -> state {
        @CONSTANTS@
        let buf := alloc(1280)
        calldatacopy(buf,add(base,@ENVELOPE@),1280)
        must(eq(keccak256(buf,1280),calldataload(add(base,320))),21)
        calldatacopy(buf,base,352)
        state := pairHash(initial,keccak256(buf,352))
        let p := add(base,352)
        for {let i := 0} lt(i,264) {i := add(i,1)} {
            let len := mul(@FIELD@,add(2,lt(i,50)))
            mstore(buf,state)
            calldatacopy(add(buf,32),p,len)
            state := keccak256(buf,add(32,len))
            mstore(add(add(regs,192),shl(5,i)),read(state))
            p := add(p,len)
        }
        mcopy(coords,add(regs,7968),640)
        for {let i := 0} lt(i,49) {i := add(i,1)} {
            mstore(add(add(regs,8640),shl(5,i)),read(pairHash(state,i)))
        }
        publicInputs(regs,base)
        for {let j := 0} lt(j,7) {j := add(j,1)} {
            mstore(add(add(regs,11616),shl(5,j)),read(calldataload(add(add(base,@OPENED@),mul(@FIELD@,j)))))
        }
        mstore(add(regs,11840),read(calldataload(32)))
    }
    function residual(regs,weights,p) -> r {
        let offsets := alloc(1184)
        @OFFSETS@
        r := gather(regs,offsets,0)
        for {let i := 0} lt(i,578) {i := add(i,1)} {
            let w := gather(regs,offsets,add(i,1))
            must(iszero(iszero(w)),22)
            mstore(add(weights,shl(5,i)),w)
            @DOT@
        }
    }
    let regs := alloc(@REGSIZE@)
    let base := sub(calldatasize(),@TAIL@)
    seed := prefix(regs,point,seed,base)
    @STEPS@
    mstore(add(costs,32),gas())
    let r := residual(regs,bank,add(base,352))
    @BIND@
    mstore(add(costs,352),xor(r,read(calldataload(@V@))))
    mstore(add(costs,64),gas())
"""
