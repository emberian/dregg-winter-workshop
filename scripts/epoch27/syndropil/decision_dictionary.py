"""A decision-specific dictionary of commitments, not an FHE implementation.

Time a real 14-bit table with --full. Public synthetic signs, archived
64-position features. Variable-time code. No hidden-input protection.
"""
import argparse
import json
from time import perf_counter
from statistics import median
from secrets import token_bytes
import prefix_receipt as p

g = p.g
DOMAIN = b"syndropil/prefix-dictionary/1"


def tag(pin, depth, leaves):
    return g._digest(DOMAIN, pin, bytes([depth]), *leaves)[:32]


def join(points):
    value = g.ZERO
    for point in points:
        value = g.add(value, point)
    return value


def combine(values):
    # Big-endian weights. One doubling per bit suffices. Compute
    # sum_j j*leaves[j] separately by summing suffixes.
    total = g.ZERO
    for pt in values:
        total = g.add(g.add(total,total),pt)
    return total


def links(points, depth, leaves):
    # Link the unique hot leaf to the initial sign commitments.
    total = index = g.ZERO
    for pt in reversed(leaves):
        index = g.add(index,total)
        total = g.add(total,pt)
    return [g.sub(total,p.G), g.sub(index,combine(points[:depth]))]


def enroll(points, bits, blinds, depth):
    pin = p.digest(b"release",*points)
    key = int("".join(map(str,bits[:depth])),2)
    rs = [p.sample() for _ in range(1 << depth)]
    leaves = [g.add(g.mul(r,g.H),g.mul(int(i==key),p.G)) for i,r in enumerate(rs)]
    ctx = tag(pin,depth,leaves)
    proof = bytearray(b"".join(leaves))
    for i,(pt,r) in enumerate(zip(leaves,rs,strict=True)):
        proof.extend(p.disjoin(p.digest(ctx,b"leaf",g.scalar(i)),
                               [pt,g.sub(pt,p.G)],int(i==key),r))
    first = sum(rs)
    second = sum(i*r for i,r in enumerate(rs))-sum(blinds[i] << (depth-1-i) for i in range(depth))
    for i,(pt,r) in enumerate(zip(links(points,depth,leaves),[first,second],strict=True)):
        proof.extend(p.disjoin(p.digest(ctx,b"link",bytes([i])),[pt],0,r))
    return bytes(proof),rs


def register(points, depth, packet):
    if not 1 <= depth <= 14 or len(packet) != 160*(1<<depth)+128:
        return None
    n = 1 << depth
    pin = p.digest(b"release",*points)
    leaves = [packet[i:i+32] for i in range(0,32*n,32)]
    if not all(map(g.valid,leaves)):
        return None
    ctx = tag(pin,depth,leaves)
    for i,pt in enumerate(leaves):
        off = 32*n + i*128
        if not p.check(p.digest(ctx,b"leaf",g.scalar(i)),[pt,g.sub(pt,p.G)],packet[off:off+128]):
            return None
    for i,pt in enumerate(links(points,depth,leaves)):
        off=160*n+i*64
        if not p.check(p.digest(ctx,b"link",bytes([i])),[pt],packet[off:off+64]):
            return None
    # A binary tree of derived commitment sums. No extra messages.
    tree = [g.ZERO]*n + leaves
    for j in reversed(range(1,n)):
        tree[j] = g.add(tree[2*j],tree[2*j+1])
    return ctx,tree,pin,depth


def query(points,registered,depth,job,public):
    # Publish the whole query through the public answer only. Never
    # send which case is satisfied. Ignore unsupported deeper cases.
    if registered is None:
        return None
    d,tree,pin,registered_depth=registered
    if registered_depth != depth or p.digest(b"release",*points) != pin:
        return None
    st = p.statement(points,job,public,depth=2)
    if st is None:
        return None
    ctx,cases,_ = st
    nodes=[]
    for word in cases:
        if len(word) > depth:
            continue
        k=1
        for b in word:
            k=2*k+(b>0)
        nodes.append(k)
    if not nodes:
        return None
    q=p.digest(DOMAIN,ctx,d,*map(g.scalar,nodes))
    return q,nodes,g.sub(join(tree[i] for i in nodes),p.G)


def issue(points,registered,depth,job,public,tree):
    q = query(points,registered,depth,job,public)
    if q is None:
        return None
    ctx,nodes,pt=q
    r = sum(tree[j] for j in nodes)%g.Q
    if g.mul(r,g.H) != pt:
        return None
    return p.disjoin(ctx,[pt],0,r)


def verify(points,registered,depth,job,public,proof):
    q = query(points,registered,depth,job,public)
    return q is not None and p.check(q[0],[q[2]],proof)


def run(seed, depth):
    subset=json.loads(p.obs.FIXTURE.read_text())[f"v{seed}_id_rank_features"]
    public=(p.digest(b"archive",bytes.fromhex(p.obs.PINS[seed-1])),subset)
    bits=p.signs(seed)
    pin,proof,blinds=p.enroll(bits)
    points=p.register(pin,proof)
    assert points
    t=perf_counter()
    packet,rs=enroll(points,bits,blinds,depth)
    t1=perf_counter()
    state=register(points,depth,packet)
    t2=perf_counter()
    assert state
    print("seed,depth,extra enrollment B,seconds build/check",seed,depth,len(packet),
          round(t1-t,4),round(t2-t1,4),flush=True)
    assert register(points,depth,packet[:-1]) is None
    if depth == 9:
        # Exercise both link proofs independently of the bit proofs.
        for i in [32*(1<<depth),len(packet)-128,len(packet)-64]:
            bad = packet[:i]+bytes([packet[i]^1])+packet[i+1:]
            assert register(points,depth,bad) is None
        assert register(points[::-1],depth,packet) is None
    # Reordering the raw leaves keeps their sum but violates the index link.
    leaves=state[1][1<<depth:]
    first,second=links(points,depth,leaves)
    assert first==g.mul(sum(rs),g.H)
    wrong=leaves[::-1]
    assert links(points,depth,wrong)[0]==first
    mismatch=sum(i*r for i,r in enumerate(reversed(rs)))-sum(blinds[i] << (depth-1-i) for i in range(depth))
    assert links(points,depth,wrong)[1] != g.mul(mismatch,g.H)
    tree=[0]*len(rs)+rs
    for j in reversed(range(1,len(rs))):
        tree[j]=(tree[2*j]+tree[2*j+1])%g.Q
    times=[]
    for _ in range(6):
        job=token_bytes(32)
        a=perf_counter()
        receipt=issue(points,state,depth,job,public,tree)
        b=perf_counter()
        assert receipt and verify(points,state,depth,job,public,receipt)
        c=perf_counter()
        times.append(((b-a)*1000,(c-b)*1000))
    assert not verify(points,state,depth,bytes(32),public,receipt)
    assert not verify(points[::-1],state,depth,job,public,receipt)
    assert not verify(points,state,depth+1,job,public,receipt)
    assert not verify(points,None,depth,job,public,receipt)
    assert not verify(points,state,depth,job,public,bytes(64))
    assert not verify(points,state,depth,job,public,receipt[:-1])
    assert issue(points,state,depth,job,public,tree[::-1]) is None
    # Challenge binding and randomized proofs under one registration.
    other_job=token_bytes(32)
    second=issue(points,state,depth,other_job,public,tree)
    assert second and second != receipt and verify(points,state,depth,other_job,public,second)
    assert not verify(points,state,depth,job,public,second)
    print("cases,receipt B,median issue/check ms",len(query(points,state,depth,job,public)[1]),
          len(receipt),*[round(median(v),3) for v in zip(*times[1:],strict=True)],flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true")
    args=cli.parse_args()
    run(1,9)
    if args.full:
        run(2,14)
