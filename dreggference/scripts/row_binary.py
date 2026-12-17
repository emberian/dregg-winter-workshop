"""Compile the live bank graph directly to immutable GF128, GF192 or GF256 EVM pages.

Price and differential test only. Synthetic input tape. No proof authority.
Run with DSIG_THREADS=2 python3 -B dreggference/scripts/row_binary.py.
"""
from collections import Counter
import argparse
import heapq
import os
from pathlib import Path
from random import Random
import struct
import subprocess
from tempfile import TemporaryDirectory

from native_basis import transport, mul as mul64
from quotient_hint import times, spaced
from row_accumulate import Map
from row_effects import HERE, compile_control, local_osaka, transaction_sender, word
from row_slots import CONSTANTS


def interleave(x):
    assert 0 <= x < 1 << 256
    return word(sum(spaced((x >> (32*j)) & 0xffffffff) << j for j in range(8)))


def cubic_product(a,b):
    # Independent schoolbook oracle for K[z]/(z^3+z+1).
    mask = (1 << 64)-1
    c = [0]*5
    for i in range(3):
        for j in range(3):
            c[i+j] ^= mul64((a>>(64*i)) & mask, (b>>(64*j)) & mask)
    c[0] ^= c[3]
    c[1] ^= c[3]^c[4]
    c[2] ^= c[4]
    return c[0] | (c[1]<<64) | (c[2]<<128)


def quartic_product(a,b):
    mask = (1 << 128)-1
    x,y = a & mask,a >> 128
    u,v = b & mask,b >> 128
    p,q = times(x,u),times(y,v)
    return (p^times(q,1<<121)) | ((p^times(x^y,u^v))<<128)


def check_field():
    # Integer MULMOD on byte-spaced bits. All-ones maximizes every
    # coefficient of the nonnegative reduction, so no radix-256 carry.
    bounds = [min(i+1, 63-i) for i in range(63)]
    for i in reversed(range(32,63)):
        for j in [0,2,3,7]:
            bounds[i-32+j] += bounds[i]
    assert max(bounds) == 128
    assert sum((x << (8*i)) for i, x in enumerate(bounds[:32])) < 2**256-2**56-2**24-2**16-1
    # Check the successive characteristic-two Artin-Schreier steps.
    for x, n in ((1 << 25, 32), (1 << 57, 64), (1 << 121,128)):
        acc = 0
        for _ in range(n):
            acc ^= x
            x = times(x, x)
        assert acc == 1


def allocate(model,bits=128):
    # Topological order, grouping the 23 public maps for attribution.
    limit = 22000 if bits>128 else 22800
    seen, ordered = set(), []
    for name, outputs in [('word',model.maps[:5]), ('keccak',model.maps[5:18]),
                          ('pointer',model.maps[18:20]), ('layout',model.maps[20:]),
                          ('bank',model.outputs)]:
        for v, k, a, b in model.slice(outputs):
            if v not in seen:
                seen.add(v)
                ordered.append((name, v, k, a, b))
    assert seen == {v for v, *_ in model.slice(model.outputs)}
    last = {x:i for i, (*_, a, b) in enumerate(ordered) for x in (a,b)}
    last.update({x:len(ordered) for x in model.outputs})
    regs = len(model.inputs)
    pos = {i:i for i in range(regs)}
    free = []
    pages, names = [], []
    for i,(name,v,k,a,b) in enumerate(ordered):
        x,y = pos[a],pos[b]
        for arg in (a,b) if a != b else (a,):
            if last[arg] == i:
                heapq.heappush(free, pos.pop(arg))
        if not free:
            free.append(regs)
            regs += 1
        z = pos[v] = heapq.heappop(free)
        # At most PUSH2 offsets. 13 bytes/XOR, <= 29 bytes/product.
        if not names or names[-1]!=name or size + (29 if k else 13) > limit:
            pages.append([])
            names.append(name)
            size = 0
        pages[-1].append((k,x,y,z))
        size += 29 if k else 13
    assert regs < 2045
    return regs, pages, names, [pos[v] for v in model.outputs]


def emit(path, regs, pages):
    body = bytearray(struct.pack('>HH',regs,len(pages)))
    for page in pages:
        body += struct.pack('>H',len(page))
        for row in page:
            body += struct.pack('>BHHH',*row)
    path.write_bytes(body)


def compile_pages(root, regs, pages,bits=128):
    # Each tape is published by one directory rename. Isolate repeated
    # compilations under the same caller-owned root.
    with TemporaryDirectory(dir=root) as tmp:
        path, micro = Path(tmp)/'pages', Path(tmp)/'micro'
        emit(path, regs, pages)
        emit(micro, 3, [[(1,0,1,2)]])
        subprocess.run(['lake','env','lean','-j2','-s65536','--run',
                        'Dreggference/Evm/RowBinary.lean', *{128:[],192:['--wide'],256:['--256']}[bits], str(micro), str(path)],
                       cwd=HERE.parent/'lean', check=True,
                       env=dict(os.environ, DSIG_THREADS='2', LEAN_NUM_THREADS='2'))
        return (Path(tmp)/'micro.pages'/'0').read_bytes(), [
            (Path(tmp)/'pages.pages'/str(i)).read_bytes() for i in range(len(pages))]


def oracle(model, values, multiply=times):
    vals = values.copy()
    for k,a,b in model.ops:
        vals.append(multiply(vals[a], vals[b]) if k else vals[a]^vals[b])
    return b''.join(interleave(vals[i]) for i in model.outputs)


def measure(rpc, model, layout, micro, code, bits=128):
    multiply = {128:times,192:cubic_product,256:quartic_product}[bits]
    send = transaction_sender(rpc)
    regs, pages, names, positions = layout
    rng = Random(20261215)

    def call(addr, data):
        result = rpc('eth_call',dict(to=addr, data='0x'+data.hex()),'latest')
        return bytes.fromhex(result[2:])

    sample = send(micro)['contractAddress']
    ones = 2**bits-1
    for a,b in [(0,0),(ones,ones),(ones,1),(1<<(bits-1),1<<(bits-1))] + [
            (rng.getrandbits(bits),rng.getrandbits(bits)) for _ in range(16)]:
        data = interleave(a)+interleave(b)
        assert call(sample, data) == data+interleave(multiply(a,b))
    addresses, setup, sizes = [], 0, []
    for init in code:
        receipt = send(init)
        setup += int(receipt['gasUsed'],16)
        addr = receipt['contractAddress']
        assert rpc('eth_getCode',addr,'latest') == '0x'+init[11:].hex()
        addresses.append(addr)
        sizes.append(len(init)-11)
    print('static pages, total runtime bytes, max page, page deployment gas:',
          len(code), sum(sizes), max(sizes), setup, flush=True)
    source = (HERE/'RowBinary.sol.in').read_text()
    steps = [f'page(buf,size,{addr},add(metrics,{32*i}))' for i,addr in enumerate(addresses)]
    for label, value in [('SIZE',regs*32),('INPUT',len(model.inputs)*32),
                         ('METRICS',len(addresses)*32),('STEPS','\n'.join(steps))]:
        source = source.replace(f'@{label}@',str(value))
    deploy = send(compile_control(source, 'BinaryControl'))
    addr = deploy['contractAddress']
    print('router setup gas:',int(deploy['gasUsed'],16))
    for trial in range(2):
        values = [transport(x) for x in [0]+CONSTANTS]
        values.extend(rng.getrandbits(bits) for _ in model.inputs[len(values):])
        data = b''.join(map(interleave,values))
        result = call(addr,data)
        assert len(result)==32*(regs+len(code))
        actual = b''.join(result[32*i:32*i+32] for i in positions)
        assert actual == oracle(model,values,multiply)
        gas = [int.from_bytes(result[i:i+32],'big') for i in range(regs*32,len(result),32)]
        receipt = send(data,addr)
        if trial == 0:
            counts = Counter()
            for label in dict.fromkeys(names):
                group = [i for i, s in enumerate(names) if s==label]
                ops = Counter(k for i in group for k,*_ in pages[i])
                print(label, 'mul, xor, page calls gas:', ops[1],ops[0],sum(gas[i] for i in group))
                counts.update(ops)
            print('live operations:',dict(counts))
        print('all 579 outputs match, input bytes, page gas, receipt gas:',
              len(data), sum(gas), int(receipt['gasUsed'],16), flush=True)


def main():
    check_field()
    parser = argparse.ArgumentParser(description=__doc__)
    layout_group = parser.add_mutually_exclusive_group()
    layout_group.add_argument('--uniform',action='store_true',help='replace only the pointer polynomial')
    layout_group.add_argument('--factored',action='store_true',help='use the Solana 4×4 + 1 rate layout')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--wide',action='store_const',const=192,dest='bits')
    group.add_argument('--bits',type=int,choices=[128,192,256],default=128)
    parser.set_defaults(bits=128)
    args = parser.parse_args()
    if args.uniform or args.factored:
        from row_uniform import check_gather, check_hashes, variant
        model = variant(args.factored)
        check_gather(model,args.factored)
    else:
        model = Map.payment()
    layout = allocate(model,args.bits)
    print('registers, pages:',layout[0],len(layout[1]),flush=True)
    with TemporaryDirectory() as directory:
        micro, code = compile_pages(Path(directory), *layout[:2],bits=args.bits)
        with local_osaka() as rpc:
            if args.uniform or args.factored:
                check_hashes(rpc,args.factored)
            measure(rpc, model, layout, micro, code,args.bits)


if __name__ == '__main__':
    main()
