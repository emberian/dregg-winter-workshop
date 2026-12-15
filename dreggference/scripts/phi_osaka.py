"""Isolated local measurement of all GF320 twists required by phi_host."""
import sys
from pathlib import Path
from functools import reduce

from row_effects import local_osaka, transaction_sender, compile_control
from row_cut_cost import gf64
from phi_reduce import collect

# 24 variables plus P(0) per line. 14 twists of z to start the final
# 5 conjugates plus 14 more per shift (m=1 also permutes Y limbs).
SIZES = [(m,25) for m in (160,80,40,20,10,5)]+[(315,14),(1,56)]


def twist(x,m):
    for _ in range(m%64):
        x=gf64(x,x)
    return x


def source():
    tables=b''.join(twist(1<<j,m).to_bytes(8,'big') for m,_ in SIZES for j in range(64))
    def lookup(i):
        return f'mload(add(tab,add({i*512},and(shl(5,shr({i*4},x)),480))))'
    apply=reduce(lambda a,b:f'xor({a},{b})',map(lookup,range(16)))
    code=[]
    offset=0
    for i,(m,n) in enumerate(SIZES):
        code.append(f'stage(add(matrix,{32+i*512}),tab,{offset},{n*40},add(output,{offset}))')
        offset+=n*40
    return f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract PhiTwist {{
    fallback() external {{
        bytes memory matrix=hex"{tables.hex()}";
        assembly ("memory-safe") {{
            function stage(mat,tab,start,n,dst) {{
                for {{let i:=0}} lt(i,8192) {{i:=add(i,512)}} {{
                    let p:=add(tab,i)
                    mstore(p,0)
                    for {{let step:=32}} lt(step,512) {{step:=shl(1,step)}} {{
                        let value:=shr(192,mload(mat))
                        mat:=add(mat,8)
                        for {{let j:=0}} lt(j,step) {{j:=add(j,32)}} {{
                            mstore(add(add(p,j),step),xor(value,mload(add(p,j))))
                        }}
                    }}
                }}
                for {{let i:=0}} lt(i,n) {{i:=add(i,8)}} {{
                    let x:=shr(192,calldataload(add(start,i)))
                    mstore(add(dst,i),shl(192,{apply}))
                }}
            }}
            let tab:=mload(64)
            let output:=add(tab,8192)
            {' '.join(code)}
            return(output,{offset})
        }}
    }}
}}
"""


def main():
    code=compile_control(source(),'PhiTwist')
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        contract=send(code)['contractAddress']
        for root in map(Path,sys.argv[1:]):
            raw=collect(root)
            words=[int.from_bytes(raw[i:i+8],'little') for i in range(0,len(raw),8)]
            data=bytearray()
            ref=bytearray()
            offset=0
            for m,n in SIZES:
                for x in words[offset:offset+5*n]:
                    data.extend(x.to_bytes(8,'big'))
                    ref.extend(twist(x,m).to_bytes(8,'big'))
                offset+=5*n
            out=rpc('eth_call',dict(to=contract,data='0x'+data.hex()),'latest')
            assert bytes.fromhex(out[2:])==ref
            gas=int(send(data,contract)['gasUsed'],16)
            intrinsic=21000+16*len(data)-12*data.count(0)
            print(root.name,'twists',len(data)//40,'receipt',gas,'less intrinsic',gas-intrinsic,
                  'floor',21000+40*len(data)-30*data.count(0))


if __name__=='__main__':
    main()
