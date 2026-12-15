"""Shortened-domain GF192 opening only. No hidden relation or vault.

The commitment covers the whole 4096-leaf tree. Sampling uses exactly
the first 3072 points. Rejected or repeated draws consume a counter.
Use the GF32 quadratic basis from row_direct, not JSP2 serialization.
"""
from functools import reduce
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import struct
import subprocess

from row_direct import WIDE as F, deploy, proof_paths, quotient, source, gf, inverse, NORMS
from row_effects import HERE, local_osaka, transaction_sender, word

DOMAIN = 3072
TREE = 4096
Q = 162
C = 512
LABEL = b'Dregg/short/3072/162/v1'.ljust(32,b'\0')


def host(tmp):
    # Build only the FFT and Merkle control with a 12-level tree.
    src=(HERE/'row_direct.rs').read_text().replace('1 << 18;', '1 << 12;').replace(
        'W: usize = 456;', 'W: usize = 512;').replace('1..=18 {','1..=12 {')
    src=src.replace('../../dsig-v2/',str(HERE.parents[1]/'dsig-v2')+'/')
    path=tmp/'short.rs'
    path.write_text(src.split('// A fixed 42-column')[0]+'fn main() { commit() }\n')
    subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1',path,'-o',tmp/'short'],check=True)
    return tmp/'short'


def control(src,args):
    # Open the table's projection. No claim about payment, sumcheck or
    # knowledge of a particular private witness enters this measurement.
    b=src.index('            function columns(')
    src=src[:src.index('            @TERMINAL@')]+"""
            function positions(draw,dst) {
                let bitmap := alloc(384)
                let count := 0
                for {let j := 0} lt(count,162) {j := add(j,1)} {
                    must(lt(j,512),10)
                    let x := and(pairHash(draw,j),4095)
                    if lt(x,3072) {
                        let slot := add(bitmap,shl(5,shr(8,x)))
                        let flag := shl(and(x,255),1)
                        if iszero(and(mload(slot),flag)) {
                            mstore(slot,or(mload(slot),flag))
                            count := add(count,1)
                        }
                    }
                }
                for {let j:=0} lt(j,3072) {j:=add(j,256)} {
                    let mask := mload(add(bitmap,shr(3,j)))
                    for {let k:=j} mask {mask:=shr(1,mask)} {
                        if and(mask,1) {
                            mstore(dst,k)
                            dst:=add(dst,32)
                        }
                        k:=add(k,1)
                    }
                }
            }
"""+src[b:]
    src=src.replace('1344',str(32*Q)).replace('lt(level,19)','lt(level,13)').replace(
        'let n := 456','let n := 512').replace('add(262144,','add(4096,')
    a=src.index('            let point := alloc(640)')
    b=src.index('            let claims := alloc(',a)
    src=src[:a]+"""
            let seed := pairHash(@TAG@,calldataload(0))
            let point := alloc(160)
            for {let i:=0} lt(i,5) {i:=add(i,1)} {
                mstore(add(point,shl(5,i)),read(pairHash(seed,i)))
            }
            let lambdas := alloc(1024)
            eqs(lambdas,point,5)
            let y := alloc(16384)
            let raw := alloc(12288)
            calldatacopy(raw,32,12288)
            let frame := pairHash(seed,keccak256(raw,12288))
            for {let i:=0} lt(i,512) {i:=add(i,1)} {
                mstore(add(y,shl(5,i)),read(mload(add(raw,mul(i,24)))))
            }
            let indices := alloc(5184)
            mstore(add(costs,160),gas())
"""+src[b:]
    leaves=32+C*24
    hint=leaves+Q*256
    bary=hint+24*(C-Q)
    args.update(TAG='0x'+LABEL.hex(),LEAVES=leaves,HINT=hint,BARY=bary,
                SIBLINGS=bary+4*Q,LIMIT=bary+4*Q+32*12*Q+1)
    return src


def packet(rpc,exe,seed):
    rng=Random(seed)
    def digest(data):
        return bytes.fromhex(rpc('web3_sha3','0x'+data.hex())[2:])
    table=[[rng.getrandbits(64) for _ in range(C)] for _ in range(32)]
    tree=subprocess.check_output([exe],input=b''.join(struct.pack('>512Q',*r) for r in table))
    assert len(tree)==TREE*320
    root=tree[32:64]
    initial=digest(LABEL+root)
    lam=F.eq([F.read(digest(initial+word(i))) for i in range(5)])
    y=[F.dot(lam,col) for col in zip(*table,strict=True)]
    data=b''.join(map(F.wire,y))
    frame=digest(initial+digest(data))
    ix=set()
    for i in range(512):
        x=int.from_bytes(digest(frame+word(i)),'big') & (TREE-1)
        if x<DOMAIN:
            ix.add(x)
        if len(ix)==Q:
            break
    assert len(ix)==Q
    indices=sorted(ix)
    roots=[TREE+i for i in indices]
    leaves=bytearray()
    for i,x in zip(indices,roots,strict=True):
        start=TREE*64+256*i
        leaf=tree[start:start+256]
        assert digest(i.to_bytes(4,'big')+leaf)==tree[x*32:x*32+32]
        v=y
        for j in range(9):
            v=[a^F.scale(b,x) for a,b in zip(v[::2],v[1::2],strict=True)]
            if j<8:
                x=gf(gf(x,x)^x,NORMS[j])
        assert v[0]==F.dot(lam,struct.unpack('>32Q',leaf))
        leaves.extend(leaf)
    q=quotient(F,y,roots)
    bary=[inverse(reduce(gf,(x^t for t in roots if x!=t),1)) for x in roots]
    hint=b''.join(map(F.wire,q))+struct.pack(f'>{Q}I',*bary)
    return root+data+bytes(leaves)+hint+proof_paths(tree,indices,TREE)


if __name__=='__main__':
    with TemporaryDirectory() as tmp,local_osaka() as rpc:
        exe=host(Path(tmp))
        send=transaction_sender(rpc)
        target=deploy(rpc,send,source(field=F,control=control),'DirectControl')
        raw=packet(rpc,exe,1215)
        parts=bytes.fromhex(rpc('eth_call',dict(to=target,data='0x'+raw.hex()),'latest')[2:])
        cost=[int.from_bytes(parts[i:i+32],'big') for i in [0,160,192,224,256,288]]
        gas=int(send(raw,target)['gasUsed'],16)
        print('opening-only bytes, floor, gas',len(raw),21000+40*len(raw)-30*raw.count(0),gas)
        print('setup, draws, fold, tree, quotient',[a-b for a,b in zip(cost,cost[1:])])
        for k in (0,32,32+512*24,32+512*24+Q*256,-1):
            bad=bytearray(raw)
            bad[k]^=1
            send(bad,target,False)
        print('5 altered inputs refused')
