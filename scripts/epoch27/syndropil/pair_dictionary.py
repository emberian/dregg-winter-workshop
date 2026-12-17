"""Two hidden prefix alternatives using a quadratic commitment dictionary.

Proof of concept for previously bit-checked Pedersen commitments. Public
fixtures, variable-time, no claim of adaptive or composable zero knowledge.
"""
from itertools import combinations, product
from secrets import token_bytes
from time import perf_counter
from statistics import median
import json
import prefix_receipt as p

g = p.g
DOMAIN = b"syndropil/degree-two-prefix/1"


def pairs(d):
    if not 2 <= d <= 32:
        raise ValueError("public depth must be between 2 and 32")
    return tuple(combinations(range(d), 2))


def tag(points, d, cols):
    return p.digest(DOMAIN, bytes([d]), p.digest(b"release", *points), *cols)


def enroll(points, bits, blinds, d):
    ij = pairs(d)
    rr = [p.sample() for _ in ij]
    cols = [g.add(g.mul(bits[i]*bits[j], p.G), g.mul(r, g.H))
            for (i,j),r in zip(ij,rr,strict=True)]
    key = tag(points,d,cols)
    packet = bytearray(b"".join(cols))
    for (i,j),r in zip(ij,rr,strict=True):
        # Same b_i in C_i = b_i G + r_i H and C_ij = b_i C_j + t H.
        a,b,c = (p.sample() for _ in range(3))
        u = g.add(g.mul(a,p.G),g.mul(b,g.H))
        v = g.add(g.mul(a,points[j]),g.mul(c,g.H))
        h = g.challenge(DOMAIN,key,bytes([i,j]),u,v)
        packet.extend(u+v+g.scalar(a+h*bits[i])+g.scalar(b+h*blinds[i])
                      +g.scalar(c+h*(r-bits[i]*blinds[j])))
    return bytes(packet), tuple(rr)


def register(points, d, packet):
    ij = pairs(d)
    if len(packet) != 192*len(ij):
        return None
    n = 32*len(ij)
    cols = tuple(packet[i:i+32] for i in range(0,n,32))
    if not all(map(g.valid,cols)):
        return None
    key = tag(points,d,cols)
    for (i,j),col in zip(ij,cols,strict=True):
        u,v = packet[n:n+32],packet[n+32:n+64]
        x,y,z = [int.from_bytes(packet[k:k+32],"little") for k in range(n+64,n+160,32)]
        n+=160
        if not g.valid(u) or not g.valid(v) or max(x,y,z)>=g.Q:
            return None
        h = g.challenge(DOMAIN,key,bytes([i,j]),u,v)
        if g.add(g.mul(x,p.G),g.mul(y,g.H)) != g.add(u,g.mul(h,points[i])):
            return None
        if g.add(g.mul(x,points[j]),g.mul(z,g.H)) != g.add(v,g.mul(h,col)):
            return None
    return d,key,cols


def coefficients(d, a, b):
    # E_a = sum 2^i (x_i - a_i). The Boolean diagonal uses x_i^2 = x_i.
    if max(len(a),len(b))>d:
        raise ValueError("prefix exceeds the table")
    def linear(word):
        u = sum((v>0)<<i for i,v in enumerate(word))
        return -u, [(1<<i) if i<len(word) else 0 for i in range(d)]
    u,x = linear(a)
    v,y = linear(b)
    single = [u*j+v*i+i*j for i,j in zip(x,y,strict=True)]
    mixed = [x[i]*y[j]+x[j]*y[i] for i,j in pairs(d)]
    return [u*v]+single+mixed


def claim(points, state, job, public):
    if state is None:
        return None
    d,key,cols = state
    if tag(points,d,cols) != key:
        return None
    st = p.statement(points,job,public,depth=2,cap=2)
    if not st or max(map(len,st[1])) > d:
        return None
    ctx,cases,_ = st
    coeff = coefficients(d,cases[0],cases[-1])
    y = g.msm(coeff, (p.G,)+points[:d]+cols)
    return p.digest(DOMAIN,key,ctx),y,coeff


def issue(points,state,job,public,blinds,rr):
    st = claim(points,state,job,public)
    if not st:
        return None
    ctx,y,c = st
    r = sum(u*v for u,v in zip(c[1:],tuple(blinds[:state[0]])+rr,strict=True)) % g.Q
    if g.mul(r,g.H) != y:
        return None
    return p.disjoin(ctx,[y],0,r)


def verify(points,state,job,public,receipt):
    st = claim(points,state,job,public)
    return st is not None and p.check(st[0],[st[1]],receipt)


def exact_test():
    # Every ordered pair of prefixes, including unequal lengths and overlap.
    words=[w for i in range(5) for w in product((-1,1),repeat=i)]
    checks=0
    for a,b in product(words,repeat=2):
        coeff=coefficients(4,a,b)
        for bits in product((0,1),repeat=4):
            w=tuple(2*i-1 for i in bits)
            basis=(1,)+bits+tuple(bits[i]*bits[j] for i,j in pairs(4))
            got=sum(i*j for i,j in zip(coeff,basis,strict=True))%g.Q
            assert (got==0)==(w[:len(a)]==a or w[:len(b)]==b)
            checks+=1
    print("truth table",checks)


def run(seed,d):
    table=json.loads(p.obs.FIXTURE.read_text())[f"v{seed}_id_rank_features"]
    public=(p.digest(b"archive",bytes.fromhex(p.obs.PINS[seed-1])),table)
    bits=p.signs(seed)
    pin,reg,blinds=p.enroll(bits)
    points=p.register(pin,reg)
    t=perf_counter()
    packet,rr=enroll(points,bits,blinds,d)
    t1=perf_counter()
    state=register(points,d,packet)
    t2=perf_counter()
    assert state
    print(seed,d,len(packet),"extra bytes, issue/check ms",round(1000*(t1-t),3),round(1000*(t2-t1),3))
    samples=[]
    for _ in range(6):
        job=token_bytes(32)
        start=perf_counter()
        proof=issue(points,state,job,public,blinds,rr)
        mid=perf_counter()
        assert verify(points,state,job,public,proof)
        end=perf_counter()
        samples.append((1000*(mid-start),1000*(end-mid)))
    print("receipt bytes, issue/check ms",len(proof),
          *[round(median(col),3) for col in zip(*samples[1:],strict=True)])
    for j in [0,len(packet)-160,len(packet)-96,len(packet)-32]:
        assert register(points,d,packet[:j]+bytes([packet[j]^1])+packet[j+1:]) is None
    assert register(points,d,packet[:-1]) is None
    assert register(points[::-1],d,packet) is None
    assert not verify(points[::-1],state,job,public,proof)
    assert not verify(points,state,job,public,proof[:-1])
    assert not verify(points,state,token_bytes(32),public,proof)
    assert not verify(points,state,job,(public[0],table[::-1]),proof)
    assert issue(points,state,job,public,blinds,rr[::-1]) is None
    other=bytes([bits[0]^1])+bits[1:]
    pin2,reg2,b2=p.enroll(other)
    pts2=p.register(pin2,reg2)
    pk2,r2=enroll(pts2,other,b2,d)
    st2=register(pts2,d,pk2)
    assert st2 and issue(pts2,st2,job,public,b2,r2) is None
    assert not verify(pts2,st2,job,public,proof)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    exact_test()
    run(1,9)
    run(2,14)
