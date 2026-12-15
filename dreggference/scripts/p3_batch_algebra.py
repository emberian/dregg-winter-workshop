#!/usr/bin/env python3
"""Fixed native GF192 ordinary-wiring relation. Not a payment verifier."""
import argparse
import hashlib
import json
import struct
from pathlib import Path
from functools import reduce
from operator import xor
from p3_native_ordinary import compile_map, evaluate
from p3_fold import mul


def topology():
    n, ops, (_, constant, weight) = compile_map()
    encoded = struct.pack('<III', n, constant, weight) + b''.join(
        struct.pack('<BII', *op) for op in ops)
    return n, ops, (constant, weight), hashlib.sha256(encoded).hexdigest()


def public_inputs(data):
    if len(data) != 1456:
        raise ValueError('expected 46 Poly192 challenges and 44 public u64 words')
    n, ops, outputs, digest = topology()
    challenges = [int.from_bytes(data[i:i+24], 'little') for i in range(0,1104,24)]
    eq = [1]
    for x in challenges[:6]:
        hi = [mul(v,x) for v in eq]
        eq = [v^h for v,h in zip(eq,hi)] + hi
    projected = [reduce(xor, (v for j,v in enumerate(eq) if w>>j&1),0)
                 for w in struct.unpack_from('<44Q',data,1104)]
    values = [0,1] + challenges + projected
    assert len(values) == n
    return values


def trace(data):
    n, ops, outputs, digest = topology()
    values = public_inputs(data)
    for op,a,b in ops:
        values.append(mul(values[a],values[b]) if op else values[a]^values[b])
    assert tuple(values[i] for i in outputs) == evaluate(data)
    return values


def verify(data, values, expected):
    """Check pinned inputs, fixed wiring, and caller-pinned outputs independently."""
    n, ops, outputs, _ = topology()
    canonical_inputs = public_inputs(data)
    if len(values) != n+len(ops) or values[:n] != canonical_inputs:
        return False
    if any(not isinstance(x,int) or not 0 <= x < 1<<192 for x in values):
        return False
    for i,(op,a,b) in enumerate(ops,n):
        if values[i] != (mul(values[a],values[b]) if op else values[a]^values[b]):
            return False
    return tuple(values[i] for i in outputs) == tuple(expected)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path,nargs='*',help='ordinary-wiring 1456-byte payloads')
    a=p.parse_args()
    n,ops,outputs,digest=topology()
    report=dict(inputs=n,xor=sum(op==0 for op,_,_ in ops),mul=sum(op==1 for op,_,_ in ops),
                nodes=n+len(ops),topology_sha256=digest,complete_child_relation=False)
    for path in a.inputs:
        data=path.read_bytes(); values=trace(data); expected=evaluate(data)
        assert verify(data,values,expected)
        bad=values.copy(); bad[-1]^=1
        assert not verify(data,bad,expected)
        assert not verify(data,values,(expected[0]^1,expected[1]))
    report['checked_payloads']=len(a.inputs)
    print(json.dumps(report,sort_keys=True))


if __name__=='__main__': main()
