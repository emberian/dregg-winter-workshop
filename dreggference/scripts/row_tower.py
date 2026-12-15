"""Compare exact GF320 wire and internal tower on the same arithmetic pages."""
import argparse
from pathlib import Path
from random import Random
import os
import subprocess
import struct
from tempfile import TemporaryDirectory

from row_effects import local_osaka,transaction_sender,sig
from row_accumulate import encode
from row_program import encode_page
from row_word import mul
from tower_fold import EVM,matrices

LEAN=EVM.parent/'lean'


def constants():
    powers,inverse=matrices()
    forward=[sum((((x>>j)&1)+2*((x>>(j+32))&1)) << (8*j) for j in range(32)) for x in powers]
    f=[forward[i^56] for i in range(64)]
    b=[int.from_bytes(inverse[i//2+32*(i%2)].to_bytes(8,'little'),'big') for i in range(64)]
    return f,b


def emit(root):
    f,b=constants()
    dest=root/'Tower.lean'
    # Check the ordinary emitter still generates exactly the same bytes.
    src=(LEAN/'Dreggference/Evm/RowPage.lean').read_text()
    tower=(LEAN/'Dreggference/Evm/RowTower.lean').read_text()
    src+=tower.replace('import Dreggference.Evm.RowPage','')
    dest.write_text(src+f'''
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let f : List Nat := {f}
  let b : List Nat := {b}
  for (name,program) in [("tower",RowTower.prog f b),("old",RowPage.prog)] do
    let bytes ← match program.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.println s!"{{name}} {{bytes.size}} bytes"
    IO.FS.writeBinFile s!"{{dir}}/{{name}}.bin" init
''')
    subprocess.run(['lake','env','lean','-j1','-s65536','--run',dest,root],cwd=LEAN,
        env=dict(os.environ,LEAN_NUM_THREADS='2'),check=True)
    assert (root/'old.bin').read_bytes()==(EVM/'artifacts/RowPage.init.bin').read_bytes()
    return (root/'tower.bin').read_bytes()


def vectors(rng,n,m):
    full=(1<<320)-1
    xs=[0,1,full,full//3,1<<319,1<<63,1<<64,1<<128,1<<192,1<<256]
    xs=(xs+[1<<i for i in range(320)]+[rng.getrandbits(320) for _ in range(n)])[:n]
    ys=list(xs)
    page=[]
    for i in range(m):
        op=1 if i<320 or i%3==0 else 0
        a,b=(i%n,2) if i<320 else (len(ys)-1,rng.randrange(n))
        page.append((op,a,b,len(ys)))
        ys.append(mul(ys[a],ys[b]) if op else ys[a]^ys[b])
    out=list(range(len(ys)-min(m,578),len(ys)))
    return encode_page(list(range(n)),page,out,n)+encode(xs),encode([ys[i] for i in out])


def test(root,code):
    rng=Random(518)
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        original=send((root/'old.bin').read_bytes())['contractAddress']
        tower=send(code)['contractAddress']
        for n,m in [(330,330),(600,3500)]:
            inputs,expected=vectors(rng,n,m)
            data=sig('rowPage()')+inputs
            for addr in (original,tower):
                got=bytes.fromhex(rpc('eth_call',dict(to=addr,data='0x'+data.hex()),'latest')[2:])
                if got!=expected:
                    i=next(i for i,(x,y) in enumerate(zip(got,expected)) if x!=y)//40
                    raise AssertionError((i,got[i*40:i*40+40].hex(),expected[i*40:i*40+40].hex()))
                print('native' if addr==original else 'tower',n,m,int(send(data,addr)['gasUsed'],16))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',type=Path)
    args=parser.parse_args()
    with TemporaryDirectory() as directory:
        root=Path(directory)
        code=emit(root)
        test(root,code)
        if args.emit:
            with args.emit.open('xb') as f:
                f.write(code)
