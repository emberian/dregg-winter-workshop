"""Honest reduced-field row opening and local Osaka gas controls.

The table and upstream transcript are synthetic. Neither is a payment.
"""
from functools import reduce
from operator import xor
import argparse
from pathlib import Path
from random import Random
import struct
import subprocess
from tempfile import TemporaryDirectory

from quotient_hint import inverse, limbs, scale, spaced, times
from row_binary import check_field, interleave
from row_effects import HERE, compile_control, local_osaka, transaction_sender, word
from tower_fold import M, W, gf

N = 1 << 18
Q = 42
WIDTH = 456
ROWS = 32
BANK = 578
TAG = b'Dregg/Row128/32x456/42/18/test'.ljust(32, b'\0')
METRICS = ['prefix', 'dot', 'lanes', 'sumcheck', 'terminal', 'query',
           'leaf fold', 'paths', 'quotient', 'end']


def wire(x):
    return struct.pack('>4I', *limbs(x))


def read(raw):
    return sum(x << (32*i) for i, x in enumerate(struct.unpack('>4I', raw)))


def column_basis():
    row = [1 << i for i in range(9)]
    norms = []
    for _ in range(8):
        assert row[0] == 1
        factor = inverse(gf(row[1],row[1]) ^ row[1])
        norms.append(factor)
        row = [gf(gf(x,x)^x,factor) for x in row[1:]]
    return norms


NORMS = column_basis()


def quotient(y, roots):
    # Convert from the additive basis using the full univariate
    # polynomials, then perform ordinary monic synthetic division.
    polys = [[c] for c in y] + [[0] for _ in range(512-len(y))]
    linear = {1:1}
    for step in range(9):
        merged = []
        for a,b in zip(polys[::2],polys[1::2]):
            c = a + [0]*len(b)
            for i, v in enumerate(b):
                if v:
                    for j,t in linear.items():
                        c[i+j] ^= scale(v,t)
            merged.append(c)
        polys = merged
        if step != 8:
            squared = {2*i:gf(v,v) for i,v in linear.items()}
            linear = {i:gf(NORMS[step],linear.get(i,0)^squared.get(i,0))
                      for i in linear.keys() | squared.keys()}
    assert not any(polys[0][len(y):])
    poly = polys[0][:len(y)]
    for x in roots:
        for i in range(len(poly)-1,0,-1):
            poly[i-1] ^= scale(poly[i],x)
        poly = poly[1:]
    return poly


def eq(xs):
    out = [1]
    for x in xs:
        hi = [times(v,x) for v in out]
        out = [v^h for v,h in zip(out,hi)] + hi
    return out


def dot(a,b):
    return reduce(xor,(times(x,y) for x,y in zip(a,b,strict=True)),0)


def phi_map(alpha):
    # A binary-linear map, using eight-bit windows for the host prover.
    power, maps = 1,[]
    for _ in range(16):
        lut = [0]
        for _ in range(8):
            lut += [x^power for x in lut]
            power = times(power,alpha)
        maps.append(lut)
    return lambda x: reduce(xor, (lut[(x >> (8*j)) & 255] for j,lut in enumerate(maps)))


def fold(table,r):
    return [[a^times(r,a^b) for a,b in zip(lo,hi,strict=True)]
            for lo,hi in zip(table[::2],table[1::2],strict=True)]


def claims(table, point):
    cols, rows = eq(point[6:15])[:WIDTH],eq(point[15:])
    weights = [[times(r,c) for c in cols] for r in rows]
    lanes = [0]*64
    for row, coeff in zip(table,weights):
        for x,w in zip(row,coeff):
            while x:
                b = x & -x
                lanes[b.bit_length()-1] ^= w
                x ^= b
    p = dot(eq(point[:6]),lanes)
    return p,lanes,weights


def bank_value(table,bank):
    v = 0
    for j,b in enumerate(bank):
        r, c = divmod(j,192)
        lo,hi = table[r][72+2*c:74+2*c]
        v ^= times(b,lo | (hi << 64))
    return v


def sumcheck(table, weights, bank, alpha, eta, lanes, v, frame, digest):
    phi = phi_map(alpha)
    sigma = times(eta,v) ^ dot([1<<i for i in range(64)], list(map(phi,lanes)))
    w = [[phi(x) for x in row] for row in weights]
    for j,b in enumerate(bank):
        r, k = divmod(j,192)
        w[r][72+2*k] ^= times(eta,b)
        w[r][73+2*k] ^= times(times(eta,b), 1<<64)
    f = table
    proof, coins = b'',[]
    for _ in range(5):
        c0, c2 = 0,0
        for i in range(0,len(f),2):
            c0 ^= dot(f[i],w[i])
            c2 ^= dot([a^b for a,b in zip(f[i],f[i+1])],
                      [a^b for a,b in zip(w[i],w[i+1])])
        message = wire(c0)+wire(c2)
        proof += message
        frame = digest(frame+message)
        r = read(frame[:16])
        coins.append(r)
        sigma = c0 ^ times(r, sigma ^ c2 ^ times(r,c2))
        f,w = fold(f,r),fold(w,r)
    assert sigma == dot(f[0],w[0])
    return proof,frame,eq(coins),f[0],sigma


def proof_paths(tree,indices):
    nodes, out = [N+i for i in indices],bytearray()
    while nodes != [1]:
        present = set(nodes)
        for i in nodes:
            if (i^1) not in present:
                pos = 32*(i^1)
                out.extend(tree[pos:pos+32])
        nodes = sorted({i>>1 for i in nodes})
    return bytes(out)


def opening(tree, exe, frame, lambdas, y, digest):
    data = b''.join(map(wire,y))
    seed = digest(frame + digest(data))
    nonce = subprocess.check_output([exe,'nonce'],input=seed)
    drawn = digest(seed+nonce)
    assert int.from_bytes(drawn,'big') % N == 0
    indices = sorted({int.from_bytes(digest(drawn+word(i)),'big')%N for i in range(Q)})
    assert len(indices) == Q, 'control needs distinct queries, use another table seed'
    roots = [N+i for i in indices]
    bary = [inverse(reduce(gf, (x ^ t for t in roots if x != t),1)) for x in roots]
    q = quotient(y,roots)
    leaves = bytearray()
    for i,u in zip(indices,roots):
        pos = N*64+256*i
        leaf = tree[pos:pos+256]
        assert digest(i.to_bytes(4,'big')+leaf) == tree[32*u:32*u+32]
        # Independent field evaluation of the projected polynomial at
        # every sampled point, no use of the quotient or FFT.
        row = y+[0]*(512-len(y))
        x = u
        for k in range(9):
            row = [a^scale(b,x) for a,b in zip(row[::2],row[1::2])]
            if k < 8:
                x = gf(gf(x,x)^x,NORMS[k])
        assert row[0] == dot(lambdas,struct.unpack('>32Q',leaf))
        leaves.extend(leaf)
    siblings = proof_paths(tree,indices)
    hint = b''.join(map(wire,q)) + struct.pack(f'>{Q}I',*bary)
    print('opening Y, nonce, leaf, sibling, hint B:',len(data),len(nonce),len(leaves),
          len(siblings),len(hint),flush=True)
    return data+nonce+bytes(leaves)+hint+siblings


def example(rpc,exe,seed,model=None,public=None):
    def digest(data):
        return bytes.fromhex(rpc('web3_sha3','0x'+data.hex())[2:])

    rng = Random(seed)
    table = [[rng.getrandbits(64) for _ in range(WIDTH)] for _ in range(ROWS)]
    raw = b''.join(struct.pack(f'>{WIDTH}Q',*row) for row in table)
    tree = subprocess.check_output([exe],input=raw)
    assert len(tree) == N*320
    root = tree[32:64]
    seed = digest(TAG+root)
    tail, gap = b'',0
    if model is None:
        point = [read(digest(seed+word(i))[:16]) for i in range(20)]
        bank = [read(digest(seed+word(20+i))[:16]) for i in range(BANK)]
        p,lanes,weights = claims(table,point)
        v = bank_value(table,bank)
    else:
        from row_direct_bank import tape, evaluate
        point,seed,inputs,sent,tail = tape(rng,public,seed,digest)
        p,lanes,weights = claims(table,point)
        bank,residual = evaluate(model,inputs,sent,p)
        v = bank_value(table,bank)
        gap = v ^ residual
        assert gap
        seed = digest(seed+interleave(residual))
    statement = wire(p)+wire(v)+b''.join(map(wire,lanes))
    frame = digest(seed+statement)
    alpha,eta = read(frame[:16]),read(frame[16:])
    proof,frame,lambdas,y,sigma = sumcheck(table,weights,bank,alpha,eta,lanes,v,frame,digest)
    print('committed root',root.hex(),'terminal',hex(sigma),flush=True)
    return root+statement+proof+opening(tree,exe,frame,lambdas,y,digest)+tail,sigma,gap


def build_host(path):
    subprocess.run(['rustc','--edition=2024','-C','codegen-units=1','-O',
                    str(HERE/'row_direct.rs'),'-o',str(path)],check=True)


def source(prefix=None):
    from row_direct_bank import TAIL
    from row_direct_terminal import terminal, PREFIX
    src = (HERE/'RowDirect.sol.in').read_text()
    copies = lambda gap: sum(1 << (i*gap) for i in range(6))
    groups = sum((63 if i < 5 else 3) << (48*i) for i in range(6))
    norms = '\n'.join(f'mstore(add(norms,{32*i}),{spaced(v)})' for i,v in enumerate(NORMS))
    for k,v in dict(TAIL=TAIL if prefix else 0,W=W, M=M, COPIES42=copies(42), COPIES7=copies(7), GROUPS=groups,
                    C=spaced(1<<25), C2=spaced(gf(1<<25,1<<25)), TAG='0x'+TAG.hex(),
                    NORMS=norms, TERMINAL=terminal(),PREFIX=prefix or PREFIX).items():
        src = src.replace(f'@{k}@',str(v))
    assert '@' not in src
    return src


def deploy(rpc,send,src,name):
    setup = send(compile_control(src,name))
    target = setup['contractAddress']
    runtime = rpc('eth_getCode',target,'latest')
    print(name,'runtime B, deployment gas:',(len(runtime)-2)//2,int(setup['gasUsed'],16),flush=True)
    return target


def metered_vault(rpc,send,control):
    from row_effects import VAULT,sig
    vault = send(VAULT.read_bytes())['contractAddress']
    args = word(int(vault,16))+word(int(control,16))
    code = compile_control((HERE/'RowDirectMeter.sol.in').read_text(),'DirectMeter')
    target = send(code+args)['contractAddress']
    send(sig('initialize(bytes32,address,address,bytes32,bytes32,uint64)')+
         b''.join(map(word,[123,int(target,16),789,1,2,3600])),vault)

    def view(name,param=b''):
        data = '0x'+(sig(name)+param).hex()
        return bytes.fromhex(rpc('eth_call',dict(to=vault,data=data),'latest')[2:])

    root = view('currentRoot()')
    def statement(seed):
        rng = Random(seed+183)
        delivery = rng.randbytes(1280)
        memo = bytes.fromhex(rpc('web3_sha3','0x'+delivery.hex())[2:])
        return view('poolScope()')+root+rng.randbytes(160)+bytes(96)+memo+delivery

    def unchanged(public):
        assert view('currentRoot()')==root and view('nextLeafIndex()')==word(0)
        for offset in [64,96]:
            assert view('nullifiers(bytes32)',public[offset:offset+32])==word(0)
    return target,statement,unchanged


def verify(rpc,addr,data,sigma,gap):
    result = rpc('eth_call',dict(to=addr,data='0x'+data.hex()),'latest')
    values = [int(result[i:i+64],16) for i in range(2,len(result),64)]
    assert len(values)==12 and word(values[-2])==interleave(sigma) and word(values[-1])==interleave(gap)
    costs = dict(zip(METRICS[:-1],[a-b for a,b in zip(values[:9],values[1:10])],strict=True))
    print('measured gas by phase:',costs,flush=True)


def receipt(send,target,data,gap):
    r = send(data,target)
    if gap:
        assert len(r['logs'])==1 and bytes.fromhex(r['logs'][0]['data'][2:])==interleave(gap)+word(3)
    tokens = 4*len(data)-3*data.count(0)
    used = int(r['gasUsed'],16)
    print('receipt B, gas, intrinsic, floor, remaining at $15:',len(data),used,
          21000+4*tokens,21000+10*tokens,14134119-used,flush=True)


def mutations(rpc,addr,data,joined):
    from row_direct_bank import TAIL
    samples = {'root':0,'P':32,'V':48,'lanes':64,'sumcheck':1088,'projection':1248,
               'nonce':8544,'leaf':8552,'quotient':19304,'weight':25928,'path':26096}
    if joined:
        samples.update(statement=-TAIL,message=352-TAIL,delivery=-1)
    for key,pos in [*samples.items(),('truncated',None),('extended',None)]:
        wrong = bytearray(data)
        if pos is None:
            wrong = wrong[:-1] if key=='truncated' else wrong+bytes(1)
        else:
            wrong[pos] ^= 1
        try:
            rpc('eth_call',dict(to=addr,data='0x'+wrong.hex()),'latest')
        except RuntimeError as err:
            if 'revert' in str(err):
                continue
            raise
        raise AssertionError(f'accepted changed {key}')
    print('rejected',len(samples)+2,'altered controls',flush=True)


def run(rpc,root,exe,joined,seeds):
    send = transaction_sender(rpc)
    model,prefix = None,None
    if joined:
        from row_direct_bank import deploy_pages
        model,prefix = deploy_pages(rpc,root)
    addr = deploy(rpc,send,source(prefix),'DirectControl')
    if joined:
        target,statement,unchanged = metered_vault(rpc,send,addr)
    else:
        target = addr
    for i,seed in enumerate(seeds):
        public = statement(seed) if joined else None
        data,sigma,gap = example(rpc,exe,seed,model,public)
        verify(rpc,addr,data,sigma,gap)
        receipt(send,target,data,gap)
        if joined:
            unchanged(public)
            print('nonzero bank gap, synthetic effects rolled back:',hex(gap),flush=True)
        if i == 0:
            mutations(rpc,addr,data,joined)


def field_screen():
    """Conditional arithmetic from QuarterRowBound, without grinding credit.

    Uses 64 rounds only as an illustrative envelope for the opening. No
    reduction to this transcript, hiding guarantee or profile is implied.
    """
    from fractions import Fraction
    from math import log2
    degree = WIDTH-1
    for a,m in [(10973,106),(12742,3)]:
        sufficient = lambda x: (2*x+1)**2*degree*N <= (2*x*a)**2
        assert a*a > N*degree and m >= 3 and sufficient(m) and not sufficient(m-1)
        size = N*(a-degree)//(a*a-N*degree)
        exceptions = Fraction(5*(2*m+1)**3*N**2,3*degree)
        sample = Fraction(a-1,N)**Q
        print('threshold, multiplicity, candidates:',a,m,size)
        for bits in (128,192,256,320):
            epsilon = (exceptions + size*(bits-1+2+2*5))/(1<<bits) + sample
            def envelope(t):
                T = 1<<t
                return Fraction(1016071,1000000)*(320*(T+65)*(T+64)*epsilon +
                                                 Fraction(6380*T**3,2**256))
            if a == 12742 and bits == 192:
                assert 1 < envelope(40)*(1<<68) < 2
                assert 1 < envelope(32)*(1<<84) < 2
                assert 1 < epsilon*(1<<156) < 2
            print('bits, interactive, screen at 2^32 and 2^40:',bits,
                  *(round(-log2(e),3) for e in [epsilon,envelope(32),envelope(40)]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--joined',action='store_true',help='include synthetic prefix, bank pages and rollback')
    parser.add_argument('--seeds',nargs='+',type=int,default=[1215,1216])
    parser.add_argument('--screen',action='store_true',help='only run the conditional field bound')
    args = parser.parse_args()
    if args.screen:
        field_screen()
        return
    check_field()
    with TemporaryDirectory() as directory:
        root = Path(directory)
        exe = root/'host'
        build_host(exe)
        with local_osaka() as rpc:
            run(rpc,root,exe,args.joined,args.seeds)


if __name__ == '__main__':
    main()
