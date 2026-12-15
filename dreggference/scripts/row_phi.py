"""Compile the public 320 -> 5 Frobenius check into ordinary Lean RowPage calls.

Only the Frobenius tables and the repeat count depend on the native basis.
The same four-byte page ABI is used throughout. No change to the wallet proof.
"""
from functools import reduce
from pathlib import Path
import subprocess

import row_program as ir
from row_layers import init
from row_layer_check import dependency_dir
from row_accumulate import encode, inverse
from row_word import mul
from phi_reduce import collect
from phi_osaka import twist, SIZES

HERE = Path(__file__).resolve().parent


def compile_prover(root, lib):
    exe=root/'phi'
    subprocess.run(['rustc','--edition=2024','-O','-C','codegen-units=1','-L',f'dependency={dependency_dir(lib)}',
        '--extern',f'dsig_binfield={lib}',HERE/'phi_host.rs','-o',exe],check=True)
    return exe


def prove(root, exe):
    path=root/'phi-proof'
    subprocess.run([exe,path],input=collect(root),check=True,stdout=subprocess.DEVNULL)
    advice=path.read_bytes()
    assert len(advice)==6800
    return advice


def page(outputs):
    indices=list(range(len(ir.inputs)))
    ops=[(*op,i+len(indices)) for i,op in enumerate(ir.ops)]
    return ir.encode_page(indices,ops,outputs,len(indices))


def columns():
    # Physical Y omits the 56 zeros. Its variable order is low bit first.
    zero,one,alpha,sigma,*args=init(4+5+9+19+456)
    r,x,msg,y=args[:5],args[5:14],args[14:33],args[33:]
    y=y[:72]+[zero]*56+y[72:]
    for i,t in enumerate(x):
        a,c=msg[2*i:2*i+2]
        sigma=a^t*(sigma^c^t*c)
        y=[u^t*(u^v) for u,v in zip(y[::2],y[1::2],strict=True)]
    powers=[alpha]
    for _ in range(6):
        powers.append(powers[-1]*powers[-1])
    q=powers[6]
    # The folded polynomial has 5 row, 9 column, 6 X and 4 Y coordinates.
    return page([sigma^y[0]*msg[-1],msg[-1]]+r+x+powers[:6]+[q,q*q,q*q*q,q*q*(q*q)])


def line():
    # Input format includes one twisted endpoint and the original point.
    _,one,*args=init(2+19+25+24+21+1)
    nodes=args[:19]
    u,*b=args[19:44]
    a=args[44:68]
    v,*q=args[68:89]
    t=args[-1]
    poly=q[-1]
    for i in reversed(range(19)):
        poly=q[i]^(t^nodes[i])*poly
    new=v^t*(u^v^(one^t)*poly)
    return page([new]+[x^t*(x^y) for x,y in zip(a,b,strict=True)])


def terminal():
    # The dual Y basis uses 1/Y^4. Coefficients are unchanged by 315
    # squarings because Y lies in the degree-five binary subfield.
    y=[1<<(64*i) for i in range(5)]
    inv=next(k for k in (sum(v*((m>>j)&1) for j,v in enumerate(y)) for m in range(32))
             if mul(y[4],k)==1)
    dual=[mul(inv,y[4-i]^(y[1-i] if i<2 else 0)) for i in range(5)]
    numbers=[]
    for j in range(315,320):
        d=twist(2,j)
        d2=twist(d,1)
        numbers.extend([twist(d,k) for k in range(6)]+[mul(d,d2)^d2^1,d2^d,d^1,inverse(d2^1)]+dual)
        dual=[mul(v,v) for v in dual]
    zero,one,*args=init(2+len(numbers)+25+70)
    total,*a=args[len(numbers):len(numbers)+25]
    r,x=a[:5],a[5:14]
    for j in range(5):
        c=args[j*15:j*15+15]
        z=args[len(numbers)+25+14*j:len(numbers)+25+14*(j+1)]
        def pair(i):
            return (one^z[9+i]^r[i])*(one^z[12+i]^r[i+3])^z[9+i]*r[i]
        row=pair(0)*pair(1)*(one^z[11]^r[2])
        col=ir.prod(one^z[k]^x[(k+1)%9] for k in range(9))
        u=ir.prod(a[14+k]^c[k] for k in range(6))
        u=(u^c[6]^a[14]*c[7]^a[15]*c[8]^a[14]*a[15])*c[9]
        v=c[10]^ir.total(a[20+k]*c[11+k] for k in range(4))
        total ^= u*v*row*col
    return page([total]),encode(numbers)


def emit(root):
    path=root/'test/RowStages.sol'
    raw=path.read_text()
    assert raw.count('function basis(')==1
    start=raw.index('    function basis(')
    end=raw.index('    function checkOpening(',start)
    source,hook=(HERE/'RowPhi.sol.in').read_text().split('// ROUTER')
    lookups=[f'mload(add(tab,add({i*512},and(shl(5,shr({i*4},x)),480))))' for i in range(16)]
    source=source.replace('@APPLY@',reduce(lambda x,y:f'xor({x},{y})',lookups))
    final,const=terminal()
    matrix=b''.join(twist(1<<k,m).to_bytes(8,'big') for m,_ in SIZES for k in range(64))
    tape=bytearray([0])
    for key,data in [('COL',columns()),('LINE',line()),('END',final),('CONST',const),('MATRIX',matrix)]:
        source=source.replace('@'+key+'@',f'{len(tape)},{len(data)}')
        tape.extend(data)
    assert len(tape)<=24576
    source=source.replace('@TAPE@',tape.hex())
    (root/'test/RowPhi.sol').write_text(source)
    raw=raw[:start]+hook+raw[end:]
    raw=raw.replace('function start(bytes calldata state,bytes calldata proof) external {',
        """function start(bytes calldata state,bytes calldata bundle) external {
        require(bundle.length==44624 || bundle.length==45624);
        bytes calldata proof=bundle[:44624];""")
    raw=raw.replace('        advance(2,abi.encodePacked(key,keccak256(y),cut(output,152,40),pre[384:744],',
        '        bytes memory carry=abi.encodePacked(key,keccak256(y),cut(output,152,40),pre[384:744],')
    raw=raw.replace('delta,challenges,pre[744:944]));',"""delta,challenges,pre[744:944]);
        if (bundle.length==45624) {
            require(phi.checkEnd(pre[384:944],bundle[44624:]));
            carry=bytes.concat(carry,keccak256(bundle[44624:]));
        }
        advance(2,carry);""")
    assert 'advance(2,carry)' in raw
    raw=raw.replace('contract RowStages {','import {RowPhi} from "./RowPhi.sol";\ncontract RowStages {')
    raw=raw.replace('address pool) {','address pool, RowPhi p) {\n        phi=p;')
    path.write_text(raw)
