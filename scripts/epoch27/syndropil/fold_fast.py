"""Faster public verification of the original trit and readout proof bytes.

python3 -B scripts/epoch27/syndropil/fold_fast.py [--large]
See docs/notes/syndropil/fold-fast.md. No new proof format or verifier coins.
"""
from argparse import ArgumentParser
from contextlib import contextmanager
from functools import cache
from hashlib import shake_256
import json
from pathlib import Path
from secrets import token_bytes
from statistics import median
from subprocess import PIPE, Popen, check_output
from time import perf_counter

import private_readout_fold as fold
import trit_registration as reg
import hidden_linear as g
import private_block as block
import private_scales as scale
from weight_opening import P, encode, fresh, scalar_commit


@cache
def helper():
    output = check_output([
        "cargo", "+nightly", "-Zscript", "build", "--release", "--offline",
        "-j", "2", "--manifest-path", str(Path(__file__).with_suffix(".rs")),
        "--message-format=json-render-diagnostics",
    ])
    return next(a["executable"] for a in map(json.loads, output.splitlines())
                if a.get("executable"))


class PublicSums:
    """One local verifier, serial calls. The subprocess holds only public bases."""

    def __init__(self, proc):
        self.proc = proc

    def _sum(self, op, n, payload):
        self.proc.stdin.write(op + n.to_bytes(4, "little") + payload)
        self.proc.stdin.flush()
        result = self.proc.stdout.read(32)
        if not g.valid(result):
            raise RuntimeError("missing or invalid helper response")
        return result

    def column_sum(self, xs):
        return self._sum(b"C", len(xs), encode(xs))

    def bit_sum(self, gs, js):
        if len(gs) != len(js):
            raise ValueError("generator lengths differ")
        return self._sum(b"B", len(gs), encode(gs) + encode(js))

    @staticmethod
    def inverses(ys):
        # All y_i are public nonzero challenges. Invert the entire product
        # once. The reverse pass maintains the inverse of each prefix.
        out, product = [], 1
        for y in ys:
            out.append(product)
            product = product*y % P
        inv = pow(product, -1, P)
        for i in reversed(range(len(ys))):
            out[i] = out[i]*inv % P
            inv = inv*ys[i] % P
        return out


@contextmanager
def verifier():
    # The helper is an attached child. Closing stdin ends its request loop.
    with Popen([helper()], stdin=PIPE, stdout=PIPE) as proc:
        try:
            yield PublicSums(proc)
        finally:
            proc.stdin.close()
    if proc.returncode:
        raise RuntimeError(f"public MSM helper exited with {proc.returncode}")


def controls():
    with verifier() as fast:
        for m in (1, 11, 256, 3):
            # Grow and shrink prefixes, include zeros, negative and large scalars.
            a = [i*i-4 for i in range(m)]
            b = [P*i+1-i for i in range(m)]
            G, J = fold.bases(m)
            assert fast.column_sum(a) == g.commit(a, 0)
            assert fast.bit_sum(a, b) == g.msm(a+b, G+J)
            y = [i*i+42 for i in range(m)]
            assert fast.inverses(y) == [pow(v,-1,P) for v in y]
        assert fast.column_sum([0]) == fast.bit_sum([0], [0]) == g.ZERO

        # The second row wins after flooring even though the third raw dot is larger.
        xs = [[-257, -256, -1], [0, 1, 256]]
        weights = [[int(i==j) for i in range(3)] for j in range(3)]
        blinds = [fresh() for _ in weights]
        rows = [g.commit(w,b) for w,b in zip(weights,blinds,strict=True)]
        pin, job = g.release_id(rows,3), token_bytes(32)
        ids, p = fold.prove(pin,job,weights,blinds,xs)
        assert ids == [1,2]

        def both(packet, claim=ids, request=job, expected=False):
            for engine in (None, fast):
                assert fold.verify(pin,request,rows,xs,claim,packet,backend=engine) is expected

        both(p, expected=True)
        both(p, [2,2])
        both(p, request=job+b"!")
        both(p[:-1])
        both(p[:-32]+P.to_bytes(32,"little"))
        both(bytes([255])*32+p[32:])
        for i in range(0,len(p),32):
            both(p[:i]+bytes([p[i]^1])+p[i+1:])
        _, bits = fold.witness(weights,xs)
        bits[24:26] = [2,-1]  # same radix value, illegal digits
        both(fold._issue(pin,job,weights,blinds,xs,ids,bits))

        # Fresh, internally consistent opening for the disallowed value 2.
        bad = [[1,2,-1]]
        raw = [g.commit(bad[0],blinds[0])]
        root = token_bytes(64)
        for b in ([1,0,2,0,0,1,0,0], [1,0,1,0,0,1,0,0]):
            p = fold._prove_affine(g.release_id(raw,3),bad,blinds[:1],b,reg.query(root,1,3))
            assert not reg.verify(root,raw,3,p)
            assert not reg.verify(root,raw,3,p,backend=fast)
    print("fixed sums, batch inversion, replay, tie, every packet word, non-bit and trit controls passed",
          flush=True)


def elapsed(check):
    start = perf_counter()
    if not check():
        raise AssertionError("verification failed")
    return perf_counter()-start


def run(d, draws, rounds):
    trits = [[v % 3 - 1 for v in shake_256(b"fixed trits"+bytes([i])).digest(d)]
             for i in range(block.N)]
    multipliers = [46,55,62]
    beta = [fresh() for _ in trits]
    raw = [g.commit(w,r) for w,r in zip(trits,beta,strict=True)]
    pairs = [(s,fresh()) for s in multipliers]
    scales = [scalar_commit(*pair) for pair in pairs]
    effective, blinds, link = scale.link(d,raw,scales,pairs,beta)
    root = scale.statement(d,raw,scales,effective)
    trit = reg.prove(root,raw,trits,beta)
    enrollment = (root,d,raw,scales,effective,link,trit)
    weights = [[s*v for v in row] for s,row in zip(multipliers,trits,strict=True)]
    pin = g.release_id(effective,d)
    prompt, job = bytes(range(32)), token_bytes(32)
    labels, prior = block.prove(job,prompt,d,root,effective,weights,blinds,draws)
    ctx = g._digest(fold.DOMAIN,b"chain",job,prompt,root,g.scalar(draws))
    xs = [block.inputs(prompt,labels[:i],d) for i in range(draws)]
    ids, packet = fold.prove(pin,ctx,weights,blinds,xs)
    assert bytes(ids) == labels
    print("draws",draws,"width",d,"histogram",[ids.count(i) for i in range(block.N)],
          "bytes (enroll, baseline, folded)",len(link)+len(trit),len(prior),len(packet),flush=True)

    def enroll(engine):
        return reg.enrolled(*enrollment,backend=engine)

    def verify_readout(engine, claim=labels):
        # Identical public input derivation on every verification, even after warmup.
        if len(claim) != draws:
            return False
        context = g._digest(fold.DOMAIN,b"chain",job,prompt,root,g.scalar(draws))
        public = [block.inputs(prompt,claim[:i],d) for i in range(draws)]
        return fold.verify(pin,context,effective,public,claim,packet,backend=engine)

    def baseline(column_sum=None):
        return block.verify(job,prompt,d,root,effective,labels,prior,draws,column_sum=column_sum)

    def report(name, values):
        print(name,"ms",*[round(1000*t,2) for t in values],
              "median",round(1000*median(values),2),flush=True)

    report("enrollment.reference",[elapsed(lambda: enroll(None))])
    with verifier() as fast:
        report("enrollment.empty_cache",[elapsed(lambda: enroll(fast))])
        report("enrollment.warm",[elapsed(lambda: enroll(fast)) for _ in range(rounds)])
        if d == 8:
            assert not reg.enrolled(*enrollment[:-1],trit[:-1],backend=fast)
            assert not reg.enrolled(*enrollment[:-2],link[:-1],trit,backend=fast)
            assert not reg.enrolled(token_bytes(64),*enrollment[1:],backend=fast)
    with verifier() as fast:
        report("baseline.empty_cache",[elapsed(lambda: baseline(fast.column_sum))])
    with verifier() as fast:
        report("readout.empty_cache",[elapsed(lambda: verify_readout(fast))])
        checks = [
            ("baseline.reference", baseline),
            ("baseline.warm", lambda: baseline(fast.column_sum)),
            ("readout.reference", lambda: verify_readout(None)),
            ("readout.warm", lambda: verify_readout(fast)),
        ]
        timings = {name: [] for name, _ in checks}
        for i in range(rounds):
            for j in range(len(checks)):
                name, check = checks[(i+j) % len(checks)]
                timings[name].append(elapsed(check))
        for name, values in timings.items():
            report(name,values)
        assert not verify_readout(fast, labels[:-1]+bytes([(labels[-1]+1)%block.N]))
        assert not block.verify(job,prompt,d,root,effective,labels,prior[:-1]+bytes([prior[-1]^1]),
                                draws,column_sum=fast.column_sum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    parser = ArgumentParser()
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--rounds",type=int,default=4)
    args = parser.parse_args()
    if args.rounds <= 0:
        parser.error("rounds must be positive")
    helper()
    block.bridge.helper()
    controls()
    run(8,8,1)
    if args.large:
        run(5120,64,args.rounds)
