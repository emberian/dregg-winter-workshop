"""Single-block payment hash and address controls. No proof generation.

A 43-port table uses 128 words per port. Each of four 32-word rows holds
a 25-lane state after six rounds. The 17 rate words occupy gaps. Capacity
is zero. Padded ports replay valid ports, including all their checkpoints.
"""
from functools import reduce
from operator import xor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from random import Random
import struct
from unittest.mock import patch

import row_program as ir
from quotient_hint import times
from row_accumulate import Map
from row_effects import HERE, compile_control, local_osaka, transaction_sender
from row_proposal import dense_round

PORTS = 43


def address(port, state, lane, factored=False):
    assert 0 <= port < 64 and 0 <= state < 5 and 0 <= lane < 25
    if port >= PORTS:
        port -= 32
    if state == 0:
        if lane >= 17:
            return None
        if factored:
            return 128*port + (27 if lane == 16 else 32*(lane//4) + 28 + lane%4)
        segment, offset = divmod(lane, 7)
        return 128*port + 32*segment + 25 + offset
    return 128*port + 32*(state-1) + lane


def gather(factored=False):
    """Replacement linear map for the eight boundary claims, same point arity."""
    x = ir.ch[222:241]
    lane, row, port = x[6:11], x[11:13], x[13:]
    rows = ir.eq(row)
    beta = ir.ch[221]
    acc = ir.zero
    for is_input in (True, False):
        point = ir.ch[210:221]+ir.ch[190:196] if is_input else ir.top[:17]
        q, p = point[6:11], point[11:17]
        # Slots 43..63 are copies of 11..31. Equality on the low bits
        # is sufficient on this suffix, while the source high bit is zero.
        if factored:
            # High bit retained only on logical ports 32 through 42.
            w = (ir.one^port[5])*ir.match(p[:5],port[:5]) ^ p[5]*ir.prefix(p[:5],port[:5],11)
        else:
            mirrors = ir.match(p[:5],port[:5]) ^ ir.prefix(p[:5],port[:5],11)
            w = ir.prefix(p,port,PORTS) ^ p[5]*(ir.one^port[5])*mirrors
        w *= ir.match(x[:6], point[:6])
        active = ir.prefix(q,lane,25)
        if is_input:
            if factored:
                # Four rate words occupy the last four lanes of each
                # segment. The 17th word alone goes to row 0, lane 27.
                block = (ir.one^q[4])*ir.match(q[:2],lane[:2])*ir.match(q[2:4],row)
                high = lane[3]*lane[4]
                last = ir.prod(ir.one^a for a in q[:4])*q[4]*rows[0]*lane[0]*lane[1]
                rate = high*(block*lane[2] ^ last*(ir.one^lane[2]))
            else:
                weights,lanes = ir.eq(q),ir.eq(lane)
                rate = ir.total(rows[i]*ir.total(weights[j]*lanes[25+j%7]
                                for j in range(7*i,min(17,7*i+7))) for i in range(3))
            terms = [rate] + [s*active for s in rows[:3]]
        else:
            terms = [s*active for s in rows]
        for term in terms:
            acc = acc*beta ^ w*term
    return acc, ir.zero


def variant(factored=False):
    # Scope substitution to construction of the experimental graph. The
    # ordinary compiler and all canonical verifier fixtures stay untouched.
    with patch.object(ir, 'pointer', lambda: gather(factored)):
        return Map.payment()


def table(point):
    a = [1]
    for x in point:
        hi = [times(v, x) for v in a]
        a = [u ^ v for u, v in zip(a,hi)] + hi
    return a


def literal(x, beta, bottom, top, factored=False):
    """Enumerate 64 ports x four segments x two endpoints x 25 lanes."""
    h, bit = table(x[6:]), table(x[:6])
    acc = 0
    for direction, point in enumerate((bottom,top)):
        bw = reduce(xor,(times(u,v) for u,v in zip(bit,table(point[:6]))))
        weights = table(point[6:17])
        for s in range(4):
            val = 0
            for i in range(64):
                for j in range(25):
                    k = address(i, s+direction, j, factored)
                    if k is not None:
                        val ^= times(weights[32*i+j], h[k])
            acc = times(acc,beta) ^ times(bw,val)
    return acc


def check_gather(model,factored=False):
    used = {address(i,s,j,factored) for i in range(PORTS) for s in range(5) for j in range(25)}
    used.remove(None)
    assert len(used) == PORTS*117 and max(used) < 8192
    weight, pad = model.maps[18:20]
    assert pad == 0
    rng = Random(7432)
    cut = model.slice([weight])
    for trial in range(2):
        a = [0,1] + [rng.getrandbits(128) for _ in model.inputs[2:]]
        if trial:
            # A Boolean coordinate at the mirrored boundary, last rate word.
            for j, val in enumerate((16,43)):
                for i in range(5+j):
                    a[6+216+i if j == 0 else 6+190+i] = (val >> i) & 1
            for i in range(13):
                a[6+228+i] = (address(43,0,16,factored) >> i) & 1
        values = dict(enumerate(a))
        for v,k,l,r in cut:
            values[v] = times(values[l],values[r]) if k else values[l]^values[r]
        ch = a[6:270]
        top = a[288:307]
        assert values[weight] == literal(ch[222:241],ch[221],ch[210:221]+ch[190:196],top,factored)
    print('uniform gather: 5031 distinct words, 2 x 12800 literal lane terms matched,',
          sum(k for _,k,_,_ in cut), 'products', flush=True)


def solana_host(vectors):
    """Compile just the standalone Solana wire hash module, without Cargo."""
    module = HERE.parents[1]/'dsig-v2/crates/dsig-solana-wire/src/keccak.rs'
    main = r'''
#![allow(dead_code)]
#[path = r"@PATH@"]
mod wire;
use std::io::{self, Read};
fn main() {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let mut data = input.as_slice();
    while !data.is_empty() {
        let n = data[0] as usize;
        let (msg, rest) = data[1..].split_at(n);
        assert_eq!(wire::host_keccak256(msg), rest[..32]);
        data = &rest[32..];
    }
}
'''
    with TemporaryDirectory() as directory:
        exe = Path(directory)/'oracle'
        subprocess.run(['rustc','--edition=2021','-C','codegen-units=1','-o',str(exe),'-'],
                       input=main.replace('@PATH@', str(module)).encode(),check=True)
        subprocess.run([exe], input=b''.join(bytes([len(x)])+x+y for x,y in vectors), check=True)


def check_hashes(rpc,factored=False):
    # Only deterministic test data. No private user inputs on the host.
    code = compile_control("""// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract SingleBlock {
    fallback(bytes calldata data) external returns(bytes memory) {
        require(data.length <= 135);
        return abi.encodePacked(keccak256(data));
    }
}""", 'SingleBlock')
    target = transaction_sender(rpc)(code)['contractAddress']
    vectors = []
    def keccak(data):
        result = rpc('eth_call',dict(to=target,data='0x'+data.hex()),'latest')
        digest = bytes.fromhex(result[2:])
        assert len(digest) == 32
        vectors.append((data,digest))
        return digest
    for solana in (False, True):
        host_hashes(keccak, solana, factored)
    solana_host(vectors)
    print('EVM opcode and Solana host digests match on',len(vectors),'vectors',flush=True)


def host_hashes(keccak, solana, factored):
    rng = Random(1234)
    def payment(incoming, paths, outgoing):
        states = []
        def absorb(data):
            assert len(data) <= 135
            raw = bytearray(data.ljust(200,b'\0'))
            raw[len(data)] ^= 1
            raw[135] ^= 128
            a = list(struct.unpack('<25Q',raw))
            boundary = [a]
            for i,rc in enumerate(ir.RC,1):
                a = dense_round(a,rc)
                if i % 6 == 0:
                    boundary.append(a)
            states.append(boundary)
            result = struct.pack('<4Q',*a[:4])
            assert result == keccak(data)
            return result
        roots, nfs = [], []
        for (sk, guard, amount, salt), (index, siblings) in zip(incoming, paths, strict=True):
            owner = absorb(b'DRGOWN/v2'+absorb(b'DRGPOOL6/PK/v1'+sk)+guard)
            cm = absorb(note(amount,owner,salt))
            nfs.append(absorb(b'DRGNF6K'+sk+cm+index.to_bytes(8,'little')+scope))
            v = cm
            for level in range(16):
                children = siblings[level].copy()
                children.insert(index >> (2*level) & 3,v)
                v = absorb(b'DRGQN6K'+b''.join(children))
            roots.append(v)
        assert roots[0] == roots[1] and nfs[0] != nfs[1]
        assert sum(row[2] for row in incoming) == sum(row[0] for row in outgoing)
        for out in outgoing:
            absorb(note(*out))
        assert len(states) == PORTS
        host = [None]*8192
        for p, layers in enumerate(states):
            for s, words in enumerate(layers):
                for j, w in enumerate(words):
                    k = address(p,s,j,factored)
                    if k is None:
                        assert w == 0
                    else:
                        assert host[k] is None
                        host[k] = w
        for p in range(64):
            for s in range(4):
                def read(t):
                    return [host[k] if (k:=address(p,t,j,factored)) is not None else 0 for j in range(25)]
                a = read(s)
                for rc in ir.RC[6*s:6*s+6]:
                    a = dense_round(a,rc)
                assert a == read(s+1)
        print('43 single-block digests agree, 256 six-round transitions agree',flush=True)

    asset, scope = rng.randbytes(32 if solana else 20), rng.randbytes(32)
    def note(amount, owner, salt, tag=bytes(32)):
        if solana:
            pre = b'DRGSL6K'+asset+amount.to_bytes(8,'little')
        else:
            pre = b'DRGEV6K'+bytes(4)+asset+amount.to_bytes(16,'big')
        msg = pre+owner+tag+salt
        assert len(msg) == 135
        return msg
    keccak(note(2**(64 if solana else 128)-1, bytes(32), bytes(24), bytes([255])*32))
    inputs = [(rng.randbytes(32),rng.randbytes(32),a,rng.randbytes(24)) for a in [75,25]]
    leaves = [keccak(note(a,keccak(b'DRGOWN/v2'+keccak(b'DRGPOOL6/PK/v1'+sk)+g),salt))
              for sk,g,a,salt in inputs]
    paths = [(i,[[leaves[1-i],bytes(32),bytes(32)]]) for i in (0,1)]
    z = bytes(32)
    for _ in range(15):
        z = keccak(b'DRGQN6K'+4*z)
        for _, siblings in paths:
            siblings.append([z]*3)
    payment(inputs,paths,[(v,rng.randbytes(32),rng.randbytes(24)) for v in (70,29,1)])


if __name__ == '__main__':
    check_gather(variant())
    with local_osaka() as rpc:
        check_hashes(rpc)
