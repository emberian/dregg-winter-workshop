"""Replay the native scalar and compare its linearization on public exports."""
from pathlib import Path
import argparse
import subprocess
import tempfile
from row_word import mul

def elements(data):
    assert len(data)%40==0
    return [int.from_bytes(data[i:i+40],'little') for i in range(0,len(data),40)]


def hash_one(data):
    out=subprocess.run(['cast','keccak'],input='0x'+data.hex(),text=True,capture_output=True,check=True)
    return bytes.fromhex(out.stdout.strip()[2:])


def pair(data):
    return b''.join(hash_one(bytes([i])+data[1:]) for i in (4,5))


def collect(p):
    def load(key): return (p/f'row-{key}.bin').read_bytes()
    bind,fs=load('bind'),load('fs')
    first=pair(bind)
    second=pair(bind[:2]+bytes([8])+bind[3:8]+first)
    assert fs[8:72]==second
    eta,alpha=elements(first+second[:16])
    sigma,*rest=elements(load('scalar'))
    r=rest[:5]
    frame=fs[:72]
    init=sigma^mul(eta,elements(bind[984:1024])[0])
    for j,x in enumerate(r):
        msg=fs[72+80*j:152+80*j]
        c0,c2=elements(msg)
        h=pair(frame+msg)
        assert h[:40]==x.to_bytes(40,'little')
        sigma=c0^mul(x,sigma^c2^mul(c2,x))
        frame=frame[:2]+bytes([5])+frame[3:8]+h
    bank=b''.join(bind[i:i+40] for i in range(1040,139752,240))
    y=load('y')
    return (first+second[:16]+bind[384:944]+load('scalar')[40:240]+
            sigma.to_bytes(40,'little')+bank+y[:72*40]+bytes(56*40)+y[72*40:]+
            load('scalar')[240:]+bind[-2560:]+init.to_bytes(40,'little'))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures',nargs='+',type=Path)
    parser.add_argument('--rlib',type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'terminal'
        lib=args.rlib.resolve()
        subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1','-L',f'dependency={lib.parent}',
            '--extern',f'dsig_binfield={lib}',Path(__file__).with_name('phi_host.rs'),'-o',exe],check=True)
        for p in args.fixtures:
            data=collect(p)
            print(p,flush=True)
            subprocess.run([exe],input=data,check=True)
