"""One-time hidden scale linkage for the floor-by-256 decision experiment.

The row and scale commitments are enrolled by the application. Trusted signed
trits and the public input bound are assumptions, checked here by the fixture.
This is a variable-time arithmetic/proof experiment, not a deployment.
"""
from secrets import token_bytes
from time import perf_counter
from statistics import median

import consumer_bridge as bridge
import hidden_linear as g
import log_opening as log
from weight_opening import P, U, encode, fresh, scalar_commit

DOMAIN = b"epoch27/private-scales/registered-floor-v1"


def statement(width, rows, scales, effective):
    return g._digest(DOMAIN, g.scalar(width), g.scalar(len(rows)), *rows, *scales, *effective)


def lin(s, point, blind):
    return g.add(g.mul(s, point), g.mul(blind, g.H))


def context_challenge(context, announced):
    return g.challenge(DOMAIN, b"product", context, *announced)


def pad(xs, fill):
    return xs + [fill]*((1 << (len(xs)-1).bit_length())-len(xs))


def link(width, rows, scales, openings, raw_blinds):
    """For C=<G,w>+bH prove E=sC+(b'-s*b)H using S=sU+rH."""
    n = len(rows)
    assert n and n == len(scales) == len(openings) == len(raw_blinds)
    blinds = [fresh() for _ in rows]
    witnesses = [(s, r, (v-s*b)%P)
                 for (s, r), v, b in zip(openings, blinds, raw_blinds, strict=True)]
    effective = [lin(s, row, a) for row, (s, _, a) in zip(rows,witnesses,strict=True)]
    ctx = statement(width, rows, scales, effective)
    coins = [(fresh(),fresh(),fresh()) for _ in rows]
    announced = [q for row,(s,r,a) in zip(rows,coins,strict=True)
                 for q in (scalar_commit(s,r),lin(s,row,a))]
    c = context_challenge(ctx, announced)
    response = encode((m+c*v)%P for t,w in zip(coins,witnesses,strict=True)
                      for m,v in zip(t,w,strict=True))
    # Range of each scale is 1..255. Check both slacks once at enrollment.
    checks = pad([pair for s,r in openings for pair in ((s-1,r),(255-s,(-r)%P))],(0,0))
    ranges = bridge.ranges("prove",ctx[:32],checks)
    return effective,blinds,b"".join(announced)+response+ranges


def valid_link(width, rows, scales, effective, proof):
    n = len(rows)
    if (not n or n != len(scales) or n != len(effective) or width <= 0
            or not all(map(g.valid, [*rows, *scales, *effective]))):
        return False
    ctx = statement(width, rows, scales, effective)
    checks = pad([q for s in scales for q in
                  (g.sub(s,U),g.sub(g.mul(255,U),s))],g.ZERO)
    depth = (32*len(checks)).bit_length()-1
    if len(proof)!=32*(5*n+9+2*depth):
        return False
    a=[proof[j:j+32] for j in range(0,n*64,32)]
    z=[int.from_bytes(proof[j:j+32],"little") for j in range(n*64,n*160,32)]
    if not all(map(g.valid,a)) or max(z)>=P:
        return False
    c=context_challenge(ctx,a)
    for i in range(n):
        s,r,b=z[3*i:3*i+3]
        if scalar_commit(s,r)!=g.add(a[2*i],g.mul(c,scales[i])):
            return False
        if lin(s,rows[i],b)!=g.add(a[2*i+1],g.mul(c,effective[i])):
            return False
    return bridge.ranges("verify",ctx[:32],[*checks,proof[n*160:]])==b"\x01"


def experiment(width):
    # The last columns are active and paired, preserving the three example
    # dots without turning any of the rows into a sparse basis vector.
    x=[300,200,100,0]+[v for _ in range((width-4)//2) for v in (-3,3)]
    weights=[[int(i==j) for i in range(4)]+[v for k in range((width-4)//2)
             for v in (1-2*((i+k)%2),)*2] for j in range(3) for i in [j]]
    assert width==len(x) and width*511*255 < 2**31
    vals=[1,3,7]
    raw=[sum(a*b for a,b in zip(row,x,strict=True)) for row in weights]
    scores=[s*v for s,v in zip(vals,raw,strict=True)]
    assert raw==[300,200,100] and scores==[300,600,700]
    start=perf_counter()
    beta=[fresh() for _ in weights]
    rows=[g.commit(row,r) for row,r in zip(weights,beta,strict=True)]
    openings=[(s,fresh()) for s in vals]
    scales=[scalar_commit(*o) for o in openings]
    e,blinds,proof=link(width,rows,scales,openings,beta)
    assert valid_link(width,rows,scales,e,proof)
    setup=perf_counter()-start
    assert not valid_link(width,rows,scales[::-1],e,proof)
    assert not valid_link(width,rows[::-1],scales,e,proof)
    assert not valid_link(width,rows,scales,e[::-1],proof)
    assert not valid_link(width,rows,scales,e,proof[:-1])
    assert not valid_link(width,rows,scales,e,proof[:64]+g.scalar(7)+proof[96:])
    target=[[s*v for v in row] for s,row in zip(vals,weights,strict=True)]
    assert e==[g.commit(row,b) for row,b in zip(target,blinds,strict=True)]
    matrices=[[pt] for pt in e]
    release=[(g.release_id(row,width),width) for row in matrices]
    right=[v%P for v in x]
    roots=statement(width,rows,scales,e)
    times=[]
    for i in range(3):
        job=g._digest(DOMAIN,roots,token_bytes(32))
        context=bridge.request(job,release,right)
        a=perf_counter()
        packet,private=log.prove_batch(release,context,[[w] for w in target],
                                      [[b] for b in blinds],[[1]]*3,right,external_opening=True)
        winner,check=bridge.prove(context,packet,private)
        b=perf_counter()
        assert winner==1 and bridge.verify(job,release,matrices,right,packet,winner,check)
        t=perf_counter()
        times.append((b-a,t-b))
        if i==0:
            first=packet
            assert not bridge.verify(job,release,matrices,right,packet,2,check)
        else:
            assert all(packet[j:j+32]!=first[j:j+32] for j in range(0,96,32))
    print("width",width,"link_bytes",len(proof),"registration_s",round(setup,4),
          "proof_bytes",len(packet)+len(check),"median_issue_verify_s",
          [round(median(s),5) for s in zip(*times)],"winner",winner)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("enable checks")
    bridge.helper()
    experiment(8)
    experiment(5120)
