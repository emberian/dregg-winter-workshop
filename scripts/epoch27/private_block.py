"""Ordered time folding with one hidden point per score, for a pinned scaled readout.

Variable time. Separate issuer and public-verifier functions. Public input
vectors are derived deterministically from the requested seed and prior IDs.
This small explicit relation is independent of Bonsai's floating-point head.
"""
from hashlib import shake_256
from time import perf_counter
from secrets import token_bytes

import consumer_bridge as bridge
import hidden_linear as g
import log_opening as log
from private_scales import link, valid_link, statement
from weight_opening import P, encode, fresh, scalar_commit, dot

DOMAIN = b"syndropil/public-claim/private-block/floor256-i32/v1"
N = 3


def inputs(prompt, prefix, width):
    # A reproducible public sequence for testing the proof interface.
    bits = shake_256(DOMAIN + prompt + prefix).digest(width)
    return [v-128 for v in bits]


def table(job, prompt, labels, width, root, points):
    """Derive one late time challenge per position from every endpoint."""
    t = len(labels)
    ctx = g._digest(DOMAIN, job, prompt, root, labels, *points)
    beta = [g.challenge(DOMAIN, ctx, g.scalar(i)) for i in range(t)]
    xs = [inputs(prompt, labels[:i], width) for i in range(t)]
    right = [dot(beta, col) for col in zip(*xs, strict=True)]
    aggregated = [g.msm(beta, points[j::N]) for j in range(N)]
    return ctx, beta, right, aggregated


def pins(width, effective):
    return [(g.release_id([p], width),width) for p in effective]


def prove(job, prompt, width, root, effective, weights, blinds, draws):
    labels = b""
    scores, quotients, witnesses = [], [], []
    for _ in range(draws):
        x = inputs(prompt, labels, width)
        raw = [sum(a*b for a,b in zip(w,x,strict=True)) for w in weights]
        winner = max(range(N),key=lambda j:raw[j]//bridge.D)
        q = ((raw[winner]+bridge.OFFSET)//bridge.D, fresh())
        raw_openings = [(v%P, fresh()) for v in raw]
        scores.extend(raw_openings)
        quotients.append(scalar_commit(*q))
        labels += bytes([winner])
        witnesses.extend(bridge.forms(raw_openings,q,winner,public=False))
    points = [scalar_commit(*o) for o in scores]
    ctx, beta, right, aggregate = table(job,prompt,labels,width,root,points)
    state, alpha, lam = log._start(pins(width,effective),ctx,[[1]]*N,right,aggregate)
    v = [dot(alpha,col) for col in zip(*weights,strict=True)]
    tags = [dot(beta,[s for _,s in scores[j::N]]) for j in range(N)]
    blind = (dot(alpha,blinds)+lam*dot(alpha,tags))%P
    folded = log._compress(state,lam,v,blind,right)
    body = b''.join(points+quotients)+folded
    digest = g._digest(DOMAIN,ctx,body)[:32]
    return labels, body+bridge.ranges("prove",digest,witnesses)


def verify(job, prompt, width, root, effective, labels, proof, draws, *, column_sum=None):
    """Application must pin root and effective together at registration."""
    if (len(job)!=32 or len(prompt)!=32 or draws not in (1,8,64)
            or len(labels)!=draws or max(labels)>=N or len(effective)!=N
            or not 0 < width <= 5120 or not all(map(g.valid,effective))):
        return False
    n = N*draws
    point_bytes = 32*(n+draws)
    body_length = point_bytes + 32*(2*(width-1).bit_length()+3)
    range_bytes = 32*(9+2*((32*8*draws).bit_length()-1))
    if len(proof)!=body_length+range_bytes:
        return False
    words=[proof[i:i+32] for i in range(0,point_bytes,32)]
    if not all(map(g.valid,words)):
        return False
    points,quotients=words[:n],words[n:]
    ctx,_,right,aggregate=table(job,prompt,labels,width,root,points)
    ipa=b''.join(aggregate)+proof[point_bytes:body_length]
    if not log.verify_batch(pins(width,effective),ctx,[[q] for q in effective],
                            [[1]]*N,right,ipa,external_opening=True,column_sum=column_sum):
        return False
    public=[]
    for i,winner in enumerate(labels):
        public.extend(bridge.forms(points[N*i:N*(i+1)],quotients[i],winner,public=True))
    digest=g._digest(DOMAIN,ctx,proof[:body_length])[:32]
    return bridge.ranges("verify",digest,[*public,proof[body_length:]])==b"\x01"


def run(width, draws):
    start=perf_counter()
    raw=[[int(v%3)-1 for v in shake_256(b"fixed trits"+bytes([i])).digest(width)] for i in range(N)]
    scales=[46,55,62]
    assert width*128*255 < bridge.OFFSET
    beta=[fresh() for _ in raw]
    original=[g.commit(row,r) for row,r in zip(raw,beta,strict=True)]
    pairs=[(s,fresh()) for s in scales]
    scale_points=[scalar_commit(*q) for q in pairs]
    effective,blinds,pre=link(width,original,scale_points,pairs,beta)
    assert valid_link(width,original,scale_points,effective,pre)
    release=statement(width,original,scale_points,effective)
    weights=[[s*v for v in row] for s,row in zip(scales,raw,strict=True)]
    job=token_bytes(32)
    prompt=bytes(range(32))
    t1=perf_counter()
    labels,proof=prove(job,prompt,width,release,effective,weights,blinds,draws)
    t2=perf_counter()
    def accept(labels=labels,proof=proof,job=job,root=release,points=effective):
        return verify(job,prompt,width,root,points,labels,proof,draws)
    assert accept()
    t3=perf_counter()
    assert not accept(job=token_bytes(32))
    assert not accept(root=bytes(64))
    assert not accept(points=effective[::-1])
    assert not accept(proof=proof[:-1])
    for t in sorted(set([0,draws//2,draws-1])):
        alt=labels[:t]+bytes([(labels[t]+1)%N])+labels[t+1:]
        assert not accept(labels=alt)
    assert not accept(proof=proof[N*32:2*N*32]+proof[:N*32]+proof[2*N*32:])
    assert not accept(proof=proof[:-1]+bytes([proof[-1]^1]))
    print(f"width={width} draws={draws} setup={t1-start:.4f} prove={t2-t1:.4f} verify={t3-t2:.4f} "
          f"proof_bytes={len(proof)} histogram={[labels.count(bytes([i])) for i in range(N)]}",flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("checks required")
    bridge.helper()
    run(8,8)
    run(5120,64)
