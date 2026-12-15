"""Test a synchronized new protocol's *algebra only*. No payment acceptance.

All matrices are synthetic. Start from one native public transcript, keep
its challenges fixed, and vary every child-specific public input.
"""
from argparse import ArgumentParser
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from row_accumulate import Map, encode
from row_program import source_values


def fixed_data(root):
    m=Map.payment()
    inputs=source_values(root,m.inputs)
    assert len(inputs)==371 and len(m.outputs)==579
    # Mark every live path that can depend on the public words, seven
    # multiplication openings or final evaluation, irrespective of values.
    changes=[i>=319 for i in range(len(inputs))]
    for k,a,b in m.ops:
        assert k in (0,1)
        changes.append(changes[a] or changes[b])
    variable=[j for j,v in enumerate(m.outputs[1:]) if changes[v]]
    assert variable==[55,194,246,298,350,402,454]
    print('admissible variable bank indices',variable,flush=True)
    before=(root/'row-bind.bin').read_bytes()
    expected=b''.join(before[i:i+40] for i in range(1040,139752,240))
    assert len(expected)==40*578
    data=b''.join(struct.pack('<3I',*op) for op in m.ops)
    data+=struct.pack('<579I',*m.outputs)+encode(inputs)+expected
    return len(inputs),len(m.ops),data


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('fixtures',type=Path,nargs='+')
    p.add_argument('--rlib',type=Path,required=True)
    p.add_argument('--counts',type=int,nargs='+',default=[2,4,8])
    args=p.parse_args()
    if not __debug__ or not all(n in (2,4,8,16,32,64) for n in args.counts):
        p.error('use assertions and powers of two from 2 to 64')
    with TemporaryDirectory() as tmp:
        lib=args.rlib.resolve()
        exe=Path(tmp)/'binary_wrap'
        subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1','-L',
                        f'dependency={lib.parent}','--extern',f'dsig_binfield={lib}',
                        Path(__file__).with_suffix('.rs'),'-o',exe],check=True)
        for root in args.fixtures:
            inputs,ops,data=fixed_data(root)
            q={b'JSPER42\0':42,b'JSPQR56\0':56}[(root/'row-proof.bin').read_bytes()[:8]]
            for n in args.counts:
                subprocess.run([exe],input=struct.pack('<4I',n,inputs,ops,q)+data,check=True)
