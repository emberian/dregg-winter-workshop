"""Two-stage GF192 and three-stage GF256 cost experiments. No payment acceptance.

The first relay publishes the verified arithmetic outputs. The second
checks the honest opening against them and exercises reversible effects.
A nonzero gap between residual and claim is required by the meter. See settlement-wide.md.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from row_binary import check_field, interleave
from row_direct import FULL, WIDE, example, source, deploy, metered_vault, verify, build_host
from row_direct_bank import deploy_pages, DOT, OMIT
from row_direct_terminal import NARROW_OPS
from row_effects import HERE, compile_control, local_osaka, transaction_sender, word

STATE = 352+32*4+32*20+32*578


def first_size(field):
    return 32+field.size+352+field.size*578+1280

WIDE_OPS = """
    // GF32[z]/(z^3+z+1), even planes are 0, 2 and 4.
    function triple(x,y) -> v {
        let a := limb(x,0)
        let b := limb(x,2)
        let c := limb(x,4)
        let d := limb(y,0)
        let e := limb(y,2)
        let g := limb(y,4)
        let i := mulmod(a,d,@M@)
        let j := mulmod(b,e,@M@)
        let k := mulmod(c,g,@M@)
        let u := mulmod(xor(a,b),xor(d,e),@M@)
        let m := mulmod(xor(a,c),xor(d,g),@M@)
        let r := xor(i,mulmod(xor(b,c),xor(e,g),@M@))
        v := or(and(xor(r,xor(j,k)),@W@),
              or(shl(2,and(xor(r,u),@W@)),shl(4,and(xor(i,xor(j,m)),@W@))))
    }
    function times(x,y) -> z {
        let x1 := shr(1,x)
        let y1 := shr(1,y)
        let l := triple(x,y)
        let h := triple(x1,y1)
        let m := triple(xor(x,x1),xor(y,y1))
        let c := or(f(limb(h,0),@C@),or(shl(2,f(limb(h,2),@C@)),shl(4,f(limb(h,4),@C@))))
        z := or(xor(l,c),shl(1,xor(l,m)))
    }
    function scale64(x,y) -> z {
        let u := limb(y,0)
        let v := limb(y,1)
        let a,b := pair(limb(x,0),limb(x,1),u,v)
        let c,d := pair(limb(x,2),limb(x,3),u,v)
        let e,g := pair(limb(x,4),limb(x,5),u,v)
        z := or(pack(a,b,c,d),or(shl(4,e),shl(5,g)))
    }
    function scale(x,k) -> z {
        z := or(pack(f(limb(x,0),k),f(limb(x,1),k),f(limb(x,2),k),f(limb(x,3),k)),
                or(shl(4,f(limb(x,4),k)),shl(5,f(limb(x,5),k))))
    }
    function byV(x) -> z {
        let pairMask := mul(@W@,3)
        let high := and(shr(4,x),pairMask)
        z := xor(shl(2,and(x,mul(@W@,15))),or(high,shl(2,high)))
    }
"""

# GF256 is two GF128 elements in the low and high nibble of each byte.
# w²+w = C t v. Use the existing GF128 functions directly for each half.
FULL_OPS = (NARROW_OPS.replace('function times(', 'function times128(')
            .replace('function byV(', 'function v128(')
            .replace('function scale(', 'function s128(')
            .replace('function scale64(', 'function s64low(')) + """
    function shiftW(x) -> z {
        let a := limb(x,0)
        let b := limb(x,1)
        let c := limb(x,2)
        let d := limb(x,3)
        let c3 := 0x100000000000000010001000000010000000000000000000000
        z := pack(f(xor(c,d),c3),xor(f(xor(c,d),@C2@),f(d,c3)),
                  f(xor(b,d),@C2@),f(xor(xor(a,b),xor(c,d)),@C@))
    }
    function times(x,y) -> z {
        let a := shr(4,x)
        let b := shr(4,y)
        let low := times128(x,y)
        let high := times128(a,b)
        let mix := times128(xor(x,a),xor(y,b))
        z := or(xor(low,shiftW(high)),shl(4,xor(low,mix)))
    }
    function scale64(x,y) -> z {
        z := or(s64low(x,y),shl(4,s64low(shr(4,x),y)))
    }
    function scale(x,k) -> z {
        z := or(s128(x,k),shl(4,s128(shr(4,x),k)))
    }
    function byV(x) -> z {
        z := or(v128(x),shl(4,v128(shr(4,x))))
    }
    function byW(x) -> z {
        let b := shr(4,x)
        z := or(shiftW(b),shl(4,and(xor(x,b),mul(15,@W@))))
    }
"""

# The header contains the complete public statement, table root, P, the
# transcript after the dot and the residual. Words remain interleaved.
FRONT = """
    must(eq(calldatasize(),@FIRST@),30)
    let costs := alloc(384)
    let stateOut := alloc(@STATE@)
    let point := add(stateOut,480)
    let bank := add(point,640)
    let seed := pairHash(@TAG@,calldataload(0))
"""
SAVE = """
    calldatacopy(stateOut,@V@,352)
    mstore(add(stateOut,352),calldataload(0))
    mstore(add(stateOut,384),read(calldataload(32)))
    mstore(add(stateOut,416),seed)
    mstore(add(stateOut,448),r)
    return(stateOut,@STATE@)
"""
BACK = """
    let carry := sub(calldatasize(),@STATE@)
    must(eq(calldataload(add(carry,352)),calldataload(0)),31)
    must(eq(calldataload(add(carry,384)),read(calldataload(32))),32)
    seed := calldataload(add(carry,416))
    let residual := calldataload(add(carry,448))
    mstore(add(costs,352),xor(residual,read(calldataload(@V@))))
    calldatacopy(point,add(carry,480),640)
    calldatacopy(bank,add(carry,1120),18496)
    mstore(add(costs,32),gas())
    mstore(add(costs,64),gas())
"""


# Split the GF256 dot and terminal from the bank and the opening.
HEAD = 32+(76+456)*32
SENDS = 571*32
LAST = 480+1024+9344
MIDDLE = HEAD+SENDS+STATE+32

SAVE_HASH = """
    let sendBuf := alloc(18272)
    calldatacopy(sendBuf,416,18272)
    mstore(add(stateOut,19616),keccak256(sendBuf,18272))
"""
MIDDLE_PREFIX = """
    let carry := sub(calldatasize(),19648)
    must(eq(calldataload(add(carry,352)),calldataload(0)),31)
    must(eq(calldataload(add(carry,384)),read(calldataload(32))),32)
    calldatacopy(point,add(carry,480),640)
    calldatacopy(bank,add(carry,1120),18496)
    let p := @NONCE@
    let sendBuf := alloc(18272)
    calldatacopy(sendBuf,p,18272)
    must(eq(keccak256(sendBuf,18272),calldataload(add(carry,19616))),33)
    let r := calldataload(add(carry,448))
    for {let i := 0} lt(i,578) {i := add(i,1)} {
        let w := mload(add(bank,shl(5,i)))
        @SEND_DOT@
    }
    seed := pairHash(calldataload(add(carry,416)),r)
    mstore(add(costs,352),xor(r,read(calldataload(64))))
"""
MIDDLE_SAVE = """
    let result := alloc(10848)
    calldatacopy(result,carry,352)
    let head := alloc(@NONCE@)
    calldatacopy(head,0,@NONCE@)
    mstore(add(result,352),keccak256(head,@NONCE@))
    mstore(add(result,384),frame)
    mstore(add(result,416),sigma)
    mstore(add(result,448),mload(add(costs,352)))
    mcopy(add(result,480),lambdas,1024)
    mcopy(add(result,1504),mload(add(costs,128)),9344)
    return(result,10848)
"""
LAST_LOAD = """
    let finalState := sub(calldatasize(),10848)
    let head := alloc(@NONCE@)
    calldatacopy(head,0,@NONCE@)
    must(eq(keccak256(head,@NONCE@),calldataload(add(finalState,352))),34)
    let frame := calldataload(add(finalState,384))
    let sigma := calldataload(add(finalState,416))
    mstore(add(costs,352),calldataload(add(finalState,448)))
    calldatacopy(lambdas,add(finalState,480),1024)
    for {let j := 32} lt(j,160) {j := add(j,32)} { mstore(add(costs,j),gas()) }
    let tmp := alloc(9344)
    calldatacopy(tmp,add(finalState,1504),9344)
    let pending := mload(tmp)
    for {let l := 4} lt(l,8) {l := add(l,1)} {
        pending := xor(pending,contractLimb(add(tmp,128),lambdas,add(tmp,1152),l,
            mload(add(tmp,32)),mload(add(tmp,64)),mload(add(tmp,96))))
    }
    must(iszero(pending),35)
"""


def first_state(field):
    return STATE+32 if field.size==32 else STATE


def fill(src,field):
    return (src.replace('@STATE@',str(first_state(field))).replace('@FIRST@',str(first_size(field)))
            .replace('@SECOND@',str(MIDDLE)).replace('@LAST@',str(LAST if field.size==32 else STATE)))


# DirectControl.must writes a single location word. WideControl reserves
# 40 for an already recorded stage and 41 for an absent or consumed one.
def attempt(rpc, target, data, expected):
    try:
        rpc('eth_call',dict(to=target,data='0x'+data.hex()),'latest')
    except RuntimeError as err:
        reason = err.args[0] if err.args else None
        if not isinstance(reason, dict) or 'revert' not in str(reason.get('message', '')):
            raise
        codes = (expected,) if isinstance(expected, int) else expected
        if reason.get('data') not in {'0x' + word(code).hex() for code in codes}:
            raise AssertionError(f'expected refusal at {codes}, got {reason}') from err
        return
    raise AssertionError('expected a refused continuation')


def deploy_pair(rpc,root,field):
    send = transaction_sender(rpc)
    model,prefix = deploy_pages(rpc,root,field)
    extra = field.size == 32
    save = SAVE.replace('return(stateOut,',SAVE_HASH+'return(stateOut,') if extra else SAVE
    front = deploy(rpc,send,source(fill(FRONT+prefix+save,field),field,front=True),'DirectControl')
    middle = '0x0'
    if extra:
        holes = sum(1<<(i-512) for i in OMIT if i>=512)
        dot = DOT.replace('@FIELD@','32').replace('@HOLES@',str(holes))
        code = source(MIDDLE_PREFIX.replace('@SEND_DOT@',dot),field,tail=SENDS+STATE+32,middle=True)
        middle = deploy(rpc,send,code,'DirectControl')
    tail = LAST if extra else STATE
    src = source(' ' if extra else fill(BACK,field),field,tail=tail,last=extra)
    back = deploy(rpc,send,src,'DirectControl')
    meter,statement,unchanged = metered_vault(rpc,send,back,tail)
    init = compile_control(fill((HERE/'RowWide.sol.in').read_text(),field),'WideControl')
    gate = send(init+word(int(front,16))+word(int(middle,16))+word(int(meter,16)))['contractAddress']
    return model,gate,statement,unchanged


def run(rpc,root,exe,seeds,field=WIDE):
    if not __debug__:
        raise RuntimeError("enable assertions for relay checks")
    print("Arithmetic bits:",field.size*8,flush=True)
    # Count setup including immutable arithmetic pages, both controls,
    # optional middle, vault deployment and initialization, meter and gate.
    setup = {}
    def setup_rpc(method, *params):
        result = rpc(method, *params)
        if method == 'eth_getTransactionReceipt' and result:
            setup[params[0]] = int(result['gasUsed'], 16)
        return result
    model,gate,statement,unchanged = deploy_pair(setup_rpc,root,field)
    if not setup:
        raise AssertionError("missing setup receipts")
    setup_gas = sum(setup.values())
    print("setup transactions, gas:", len(setup), setup_gas, flush=True)
    failed_gas = 0
    successes = []
    sender = transaction_sender(rpc)
    other = transaction_sender(rpc,1)
    for i,seed in enumerate(seeds):
        public = statement(seed)
        first,proof,expected,sigma,gap = example(rpc,exe,seed,model,public,field)
        assert len(expected)==first_state(field) and len(first)==first_size(field)
        attempt(rpc,gate,proof+expected,41)
        a = sender(first,gate)
        unchanged(public)
        event = bytes.fromhex(a['logs'][0]['data'][2:])
        assert event[:64] == word(32)+word(first_state(field))
        state = event[64:]
        assert state == expected
        assert len(event)==64+first_state(field)
        stages = [a]
        sizes = [len(first)]
        if field.size == 32:
            mid = proof[:HEAD]+first[416:416+SENDS]+state
            assert len(mid)==MIDDLE
            wrong = bytearray(mid)
            wrong[HEAD] ^= 1
            attempt(rpc,gate,wrong,33)
            m = other(mid,gate)
            unchanged(public)
            event = bytes.fromhex(m['logs'][0]['data'][2:])
            assert event[:64]==word(32)+word(LAST)
            state = event[64:]
            assert state[416:480]==interleave(sigma)+interleave(gap)
            stages.append(m)
            sizes.append(len(mid))
            attempt(rpc,gate,mid,41)
        data = proof+state
        if i == 0:
            attempt(rpc,gate,first,40)
            width = field.size
            nonce = 32+(76+456)*width
            hint = nonce+8+42*256
            bary = hint+414*width
            # A mutated carry fails the gate before arithmetic. The full
            # width path also pins the entire proof head by hash.
            head = (34,)*6 if width == 32 else (31,32,3,2,3,3)
            offsets = (0,32,32+width,32+2*width,32+66*width,32+76*width,
                       nonce,nonce+8,hint,bary,bary+168,
                       len(proof),len(proof)+416,len(proof)+480,len(data)-1)
            # A changed nonce may pass grinding but must then fail an
            # opening check. No untagged revert or stage refusal counts.
            reasons = (*head,(11,12,13,14),14,16,15,14,41,41,41,41)
            for offset, reason in zip(offsets,reasons,strict=True):
                wrong = bytearray(data)
                wrong[offset] ^= 1
                attempt(rpc,gate,wrong,reason)
            # Failed on-chain finalization must leave the verified first
            # stage usable by another account. This one alters a path.
            invalid = bytearray(data)
            invalid[bary+168] ^= 1
            failed_gas += int(sender(invalid, gate, False)["gasUsed"], 16)
            unchanged(public)
            print('refused duplicate stage, 15 alterations and failed finalization',flush=True)
        verify(rpc,gate,data,sigma,gap)
        b = other(data,gate)
        assert a['from'] != b['from']
        assert len(b['logs']) == 1 and bytes.fromhex(b['logs'][0]['data'][2:]) == interleave(gap)+word(3)
        unchanged(public)
        attempt(rpc,gate,data,41)
        parts = [int(row['gasUsed'],16) for row in stages+[b]]
        assert max(parts) <= 16777216
        successes.append(sum(parts))
        print('two relays, calldata:',sizes+[len(data)],'gas:',parts,'relay only:',sum(parts),
              'relay headroom at $30:',28268239-sum(parts),'gap:',hex(gap),flush=True)
        print('fresh setup + this success:', setup_gas+sum(parts),
              'failed finalization gas so far:', failed_gas,
              'mean incl shared setup and observed failures:',
              (setup_gas+failed_gas+sum(successes))/len(successes), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    if not __debug__:
        parser.error("enable assertions for relay checks")
    parser.add_argument('--seeds',nargs='+',type=int,default=[1215,1216])
    parser.add_argument('--bits',type=int,choices=[192,256],default=192)
    args = parser.parse_args()
    check_field()
    with TemporaryDirectory() as directory:
        root = Path(directory)
        exe = root/'host'
        build_host(exe)
        with local_osaka() as rpc:
            run(rpc,root,exe,args.seeds,FULL if args.bits==256 else WIDE)


if __name__ == '__main__':
    main()
