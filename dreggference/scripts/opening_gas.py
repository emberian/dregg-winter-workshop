"""Isolated Osaka benchmark for the full GF320 binary opening.

Derive the row selector, verify the Merkle proof, fold the 32 base words of
each sampled column, and check Y, Q and interpolation weights. The public
prefix and vault are outside this measurement. All inputs use existing JSP2.
"""
import argparse
import json
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from row_effects import HERE, local_osaka, transaction_sender, word, sig
from row_osaka import calldata
from native_basis import transport
from tower_fold import convert
from row_quotient import EVM, SCHEDULES, code, make_hint

LEAN = HERE.parent/'lean'


def emit_fold(tmp):
    # Compile the page and both Jaune refinement statements against warm
    # dependencies without touching the workspace build or global artifacts.
    src = (LEAN/'Dreggference/Evm/RowFold.lean').read_text()
    main = '''
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing target")
  for (program,name) in [(RowFold.prog,"old"),(RowFold.byteProg,"byte")] do
    let bytes ← match program.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.FS.writeBinFile s!"{dir}/{name}.bin" init
'''
    path = tmp/'Fold.lean'
    path.write_text(src+main)
    subprocess.run(['lake','env','lean','-j2','-s65536','--run',str(path),str(tmp)],
                   check=True,cwd=LEAN,env=dict(os.environ,LEAN_NUM_THREADS='2'))
    assert (tmp/'old.bin').read_bytes()==(EVM/'artifacts/RowFold.init.bin').read_bytes()
    return (tmp/'byte.bin').read_bytes()


def tuned_quotient():
    """Fuse generation of the eight linear byte tables.

    The eight generators per group live in slots 128..135 until the final
    doubling. At that point all eight have been read into their loops.
    For d = 32, 64 or 128 the unrolled stores extend a little past the
    new prefix. The next doubling overwrites those words before use.
    """
    def packed(x):
        return sum(((x>>i & 1)+2*(x>>(32+i) & 1)) << (8*i) for i in range(32))

    stores = []
    for group in range(8):
        for j in range(8):
            x=transport(1 << (56-8*group+j))
            stores.append(f'mstore(add(tab,{8192*group+32*(128+j)}),{hex(packed(x))})')
    expand = [f'mstore(add(add(p,delta),{32*i}),xor(mload(add(p,{32*i})),v))' for i in range(8)]
    basis = convert(8, wire=True)
    before = basis[basis.index('    function extend('):basis.index('    function loadInverse')]
    after = f"""    function extend(p,delta,v) {{
        for {{let end := add(p,delta)}} lt(p,end) {{p := add(p,256)}} {{
            {' '.join(expand)}
        }}
    }}
    function loadBasis(tab) {{
        {' '.join(stores)}
        for {{let p := tab}} lt(p,add(tab,65536)) {{p := add(p,8192)}} {{
            mstore(p,0)
            let loc := add(p,4096)
            for {{let d := 32}} lt(d,8192) {{d := shl(1,d)}} {{
                extend(p,d,mload(loc))
                loc := add(loc,32)
            }}
        }}
    }}
"""
    original=code()
    assert original.count(before)==1
    return original.replace(before,after)


def source(profile,quotient):
    template = (HERE/'RowStages.sol.in').read_text()
    opening = 'contract RowOpening is '+template.split('contract RowOpening is ')[1]
    transcript = (HERE/'RowTranscript.sol.in').read_text().replace('@ROW_DRAWS@',str(SCHEDULES[profile]))
    fold = (HERE/'RowContractions.sol.in').read_text()
    imports = 'interface NativeTree { function verifyRowTree(bytes calldata) external view returns(bool); }'
    return '\n'.join([quotient,imports,transcript.split('pragma solidity ^0.8.24;')[1],
                      fold.split('pragma solidity ^0.8.24;')[1],opening])


def compile_opening(profile,runs,quotient):
    with TemporaryDirectory() as d:
        root=Path(d)
        (root/'src').mkdir()
        (root/'src/Opening.sol').write_text(source(profile,quotient))
        subprocess.run(['forge','build','--offline','-j2','--use','0.8.30','--via-ir',
                        '--optimize','--optimizer-runs',str(runs),'--evm-version','cancun','--silent'],
                       check=True,cwd=root)
        obj=json.loads((root/'out/Opening.sol/RowOpening.json').read_text())
        return bytes.fromhex(obj['bytecode']['object'].removeprefix('0x'))


def load(root):
    tree,fs,y,claims=[(root/f'row-{name}.bin').read_bytes() for name in ('tree','fs','y','claims')]
    n = int.from_bytes(tree[48:80],'big')
    weights = (root/'row-weights.bin').read_bytes()
    leaves = b''.join(tree[o+32:o+288] for o in range(80,80+n*288,288))
    return (tree,fs,y,make_hint(tree,y,claims)),weights+leaves,claims


def check_fold(rpc,folds,cases):
    selector = sig('rowFold()')

    def call(addr,data):
        res = rpc('eth_call',dict(to=addr,data='0x'+(selector+data).hex()),'latest')
        return bytes.fromhex(res[2:])

    for _,(_,data,expected) in cases:
        for addr in folds:
            assert call(addr,data)==expected
    rng=Random(1569)
    for n in [1,2,7,31,42,55,56]:
        for data in [
            rng.randbytes(1280+256*n),
            bytes([255])*(1280+256*n),
            rng.randbytes(1280)+(1 << 63).to_bytes(8,'little')*(32*n),
        ]:
            assert call(folds[0],data)==call(folds[1],data)
    # Isolate every single lane and exercise the high bits of the fifth limb.
    w=b''.join(rng.randbytes(32)+bytes([255])*8 for _ in range(32))
    for i in range(32):
        data=w+bytes(8*i)+bytes([255])*8+bytes(8*(31-i))
        assert call(folds[0],data)==call(folds[1],data)
    # An independent monomial oracle covers the 64 x 64 basis products.
    # In each segment two disjoint ranges of 32 weights span K, with
    # powers 0, 1, ..., 63 for the second operand spread over columns.
    def product(x,y):
        p = 1 << (x+y)
        while p.bit_length()>64:
            p ^= ((1<<64)|27) << (p.bit_length()-65)
        return p
    for start in (0,32):
        weights=b''.join((1<<(start+j)).to_bytes(8,'little')*5 for j in range(32))
        for lane in range(32):
            for base in (0,32):
                cols=b''.join(bytes(8*lane)+(1<<y).to_bytes(8,'little')+bytes(8*(31-lane))
                              for y in range(base,base+32))
                expected=b''.join(product(start+lane,y).to_bytes(8,'little')*5
                                  for y in range(base,base+32))
                assert call(folds[1],weights+cols)==expected
    for length in [0,1280,1281,1535,1537,1280+57*256]:
        for addr in folds:
            try:
                call(addr,bytes(length))
            except RuntimeError as err:
                if 'revert' in str(err):
                    continue
                raise
            raise AssertionError(f'accepted malformed length {length}')
    print('rowFold parity: all fixtures, 53 synthetic controls, 4096 basis pairs, 6 bad lengths',flush=True)


def check_opening(rpc,send,target,values,negative):
    def check(v):
        data=calldata('check(bytes,bytes,bytes,bytes)',*v)
        out=rpc('eth_call',dict(to=target,data='0x'+data.hex()),'latest')
        return data,out=='0x'+word(1).hex()
    data,ok=check(values)
    assert ok
    gas=int(send(data,target)['gasUsed'],16)
    if negative:
        for i,j in ((0,112),(0,-1),(1,79),(1,475),(2,0),(2,-1),(3,0),(3,-1)):
            v=list(values)
            z=bytearray(v[i])
            z[j]^=1
            v[i]=bytes(z)
            try:
                _,ok=check(v)
            except RuntimeError as err:
                if 'revert' in str(err):
                    continue
                raise
            assert not ok,(i,j)
    return len(data),gas


def measure(fixtures,byte_init,save=None):
    cases = [(f,load(f)) for f in fixtures]
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        def deploy(name,init):
            r=send(init)
            addr=r['contractAddress']
            size=(len(rpc('eth_getCode',addr,'latest'))-2)//2
            assert 0<size<=24576
            print(name,'runtime',size,'deploy gas',int(r['gasUsed'],16),flush=True)
            return addr

        t=deploy('RowTree',(EVM/'artifacts/RowTree.init.bin').read_bytes())
        old=deploy('RowFold',(EVM/'artifacts/RowFold.init.bin').read_bytes())
        new=deploy('RowFoldByte',byte_init)
        if save:
            save.mkdir(exist_ok=True,parents=True)
            (save/'RowFoldByte.init.bin').write_bytes(byte_init)
        check_fold(rpc,[old,new],cases)

        measured=0
        for profile,draws in SCHEDULES.items():
            selected=[(f,v) for f,v in cases if (f/'row-proof.bin').read_bytes()[:8]==
                      (b'JSPER42\0' if draws==42 else b'JSPQR56\0')]
            if not selected: continue
            measured+=len(selected)
            direct=compile_opening(profile,10000,code())
            high=compile_opening(profile,1000000,code())
            tuned=compile_opening(profile,1000000,tuned_quotient())
            if save:
                (save/f'RowOpening-{profile}.init.bin').write_bytes(tuned)
            for label,fold,init in [('baseline',old,direct),('byte',new,direct),
                                    ('byte+high',new,high),('byte+tuned',new,tuned)]:
                target=deploy(label,init+word(int(t,16))+word(int(fold,16)))
                for f,(values,_,_) in selected:
                    size,gas=check_opening(rpc,send,target,values,label=='byte+tuned')
                    print(label,profile,f.name,'bytes',size,'gas',gas,flush=True)
        assert measured==len(cases)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures',type=Path,nargs='+')
    parser.add_argument('--emit',type=Path,help='Write unlinked init code for the tested profiles')
    args=parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    with TemporaryDirectory() as directory:
        byte_init=emit_fold(Path(directory))
    measure(args.fixtures,byte_init,args.emit)
