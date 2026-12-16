"""Public exact argmax control. Ristretto, non-hiding, Python and libsodium.

See docs/notes/argmax-proof.md. Public setup and authenticated inputs are
assumed. No head score, coarse energy or list of excluded IDs is sent.
The verifier independently has one authenticated row per claimed winner.
"""

import math
import struct
from dataclasses import dataclass
from functools import cache

import hidden_linear as group
from catgrad_cut import P, bases, cubic, dot, eq, fold, vec

DOMAIN = b"epoch27/argmax-slack/v1"
BITS = 32


def pad(n):
    return 1 << (n - 1).bit_length()


def log(n):
    return (n - 1).bit_length()


def f32(x):
    return struct.unpack("<f", struct.pack("<f", x))[0]


def scale(a):
    if not math.isfinite(a) or a < 0 or a != f32(a):
        raise ValueError("noncanonical or negative scale")
    return struct.pack("<f", a)


def score(x, s, w):
    # Match the two binary64 products and final binary32 cast of score().
    return f32(float(x) * s * w)


def threshold(bound, s, w, winner, j, c):
    """Maximum signed dot not beating the nominated winner. Include ties by ID."""
    a, b = -bound - 1, bound + 1
    if not math.isfinite(score(bound, s, w)):
        raise ValueError("score overflow")
    while b - a > 1:
        m = (a + b) // 2
        z = score(m, s, w)
        if z < winner or (z == winner and j >= c):
            a = m
        else:
            b = m
    return a


def bind_row(row):
    if any(type(v) is not int or abs(v) > 127 for v in row):
        raise ValueError("weight bound")
    return group._digest(DOMAIN, b"row", bytes(v % 256 for v in row))


@cache
def basis(kind, n):
    return tuple(group.generator(DOMAIN + kind + group.scalar(i)) for i in range(n))


@dataclass(frozen=True)
class Model:
    rows: tuple  # Local pins for independently fetched candidate rows
    scales: tuple
    columns: tuple

    def pin(self):
        return group._digest(
            DOMAIN,
            b"model",
            b"".join(self.rows),
            b"".join(scale(a) for a in self.scales),
            b"".join(self.columns),
        )


def prepare(w, scales):
    n, k = len(w), len(w[0])
    if n < 2 or not 1 <= k <= 5120 or len(scales) != n:
        raise ValueError("bad model")
    pins = tuple(map(bind_row, w))
    gs = basis(b"slack", pad(n))[:n]
    columns = tuple(group.msm(col, gs) for col in zip(*w, strict=True))
    if len(columns) != k:
        raise ValueError("ragged model")
    return Model(pins, tuple(scales), columns)


@dataclass(frozen=True)
class Job:
    x: tuple
    scale: float
    candidate: int
    row: tuple


def integer(x, row):
    return sum(i * j for i, j in zip(x, row, strict=True))


def ceilings(model, job):
    k, n, c = len(model.columns), len(model.rows), job.candidate
    if type(c) is not int or not 0 <= c < n or bind_row(job.row) != model.rows[c]:
        raise ValueError("winner identity")
    if len(job.x) != k or any(type(i) is not int or abs(i) > 511 for i in job.x):
        raise ValueError("activation")
    scale(job.scale)
    z = score(integer(job.x, job.row), job.scale, model.scales[c])
    return [
        threshold(k * 127 * 511, job.scale, s, z, j, c)
        for j, s in enumerate(model.scales)
    ]


class Transcript:
    def __init__(self, model, jobs, commitment):
        parts = [vec([j.candidate, *j.x]) + scale(j.scale) for j in jobs]
        self.state = group._digest(DOMAIN, b"jobs", model.pin(), *parts, commitment)

    def draw(self, label, *parts):
        self.state = group._digest(DOMAIN, self.state, label, *parts)
        return int.from_bytes(self.state, "little") % (P - 1) + 1

    def unit(self, kind):
        return group.generator(DOMAIN + kind + b"unit" + self.state)


def ipa_prove(kind, tr, v, coef):
    """Vector-commitment inner-product opening, as in catgrad_cut.py."""
    gs = basis(kind, len(v))
    unit = tr.unit(kind)
    wire = []
    while len(v) > 1:
        n = len(v) // 2
        a = group.add(group.msm(v[:n], gs[n:]), group.mul(dot(v[:n], coef[n:]), unit))
        b = group.add(group.msm(v[n:], gs[:n]), group.mul(dot(v[n:], coef[:n]), unit))
        wire.extend((a, b))
        r = tr.draw(kind, a, b)
        inv = pow(r, -1, P)
        v = [(l + r * h) % P for l, h in zip(v[:n], v[n:], strict=True)]
        coef = [(l + inv * h) % P for l, h in zip(coef[:n], coef[n:], strict=True)]
        gs = bases(gs, inv)
    wire.append(group.scalar(v[0]))
    tr.draw(kind + b"/end", wire[-1])
    return wire


def read_scalar(raw):
    v = int.from_bytes(raw, "little")
    if len(raw) != 32 or v >= P:
        raise ValueError("scalar")
    return v


def read_point(raw):
    if not group.valid(raw):
        raise ValueError("point")
    return raw


def ipa_verify(kind, tr, commit, coef, target, proof):
    gs = basis(kind, len(coef))
    unit = tr.unit(kind)
    z = group.add(commit, group.mul(target, unit))
    while len(gs) > 1:
        a, b = read_point(next(proof)), read_point(next(proof))
        r = tr.draw(kind, a, b)
        inv = pow(r, -1, P)
        z = group.add(z, group.add(group.mul(inv, a), group.mul(r, b)))
        gs = bases(gs, inv)
        n = len(coef) // 2
        coef = [(l + inv * h) % P for l, h in zip(coef[:n], coef[n:], strict=True)]
    last = next(proof)
    tr.draw(kind + b"/end", last)
    return z == group.mul(read_scalar(last), group.add(gs[0], group.mul(coef[0], unit)))


def combine_jobs(v, weights, n):
    return [
        sum(a * row[i] for row, a in zip(v, weights[: len(v)], strict=True)) % P
        for i in range(n)
    ]


def derived(model, jobs, ts, alpha):
    """D(alpha)=commit(T(alpha)-W x(alpha)) without reading model scores."""
    n = len(model.rows)
    u = combine_jobs(ts, alpha, n)
    x = combine_jobs([j.x for j in jobs], alpha, len(model.columns))
    return group.sub(
        group.msm(u, basis(b"slack", pad(n))[:n]), group.msm(x, model.columns)
    )


def bit_coeff(point, gamma):
    beta = eq(point[: -log(BITS)])
    full = eq(point)
    return [
        (v + gamma * beta[i // BITS] * (1 << (i % BITS))) % P
        for i, v in enumerate(full)
    ]


def prove(model, w, jobs, *, nonbinary=False):
    """Negative d values are deliberately allowed to exercise the rejection path."""
    n, b = pad(len(w)), pad(len(jobs))
    d = [
        [t - integer(j.x, row) for t, row in zip(ceilings(model, j), w, strict=True)]
        for j in jobs
    ]
    d = [r + [0] * (n - len(r)) for r in d]
    flat = [v for r in d for v in r] + [0] * (n * (b - len(d)))
    if nonbinary:
        # Satisfies every reconstruction, even for a negative difference.
        public = [q % P if i == 0 else 0 for q in flat for i in range(BITS)]
    else:
        public = [(q >> i) & 1 for q in flat for i in range(BITS)]
    commit = group.msm(public, basis(b"bits", len(public)))
    wire = [commit]
    tr = Transcript(model, jobs, commit)
    rho = [tr.draw(b"rho") for _ in range(log(len(public)))]
    e, z = eq(rho), public
    point = []
    for _ in rho:
        msg = []
        for t in (0, 2, 3):
            a = fold(e, t)
            s = fold(z, t)
            msg.append(sum(u * v * (v - 1) for u, v in zip(a, s, strict=True)) % P)
        wire.extend(map(group.scalar, msg))
        r = tr.draw(b"sum", vec(msg))
        point.append(r)
        e, z = fold(e, r), fold(z, r)
    alpha = eq(point[: log(b)])
    folded = combine_jobs(d, alpha, n)
    beta = eq(point[log(b) : -log(BITS)])
    target = dot(beta, folded)
    wire.extend(map(group.scalar, (z[0], target)))
    gamma = tr.draw(b"combine", vec([z[0], target]))
    wire.extend(ipa_prove(b"bits", tr, public, bit_coeff(point, gamma)))
    wire.extend(ipa_prove(b"slack", tr, folded, beta))
    return b"".join(wire)


def size(n, b):
    rounds = log(n) + log(b) + log(BITS)
    return 32 * (1 + 3 * rounds + 2 + 2 * rounds + 1 + 2 * log(n) + 1)


def verify(model, jobs, wire):
    try:
        if (
            not jobs
            or not isinstance(wire, bytes)
            or len(wire) != size(len(model.rows), len(jobs))
        ):
            return False
        ts = [ceilings(model, j) for j in jobs]
        proof = iter(wire[i : i + 32] for i in range(0, len(wire), 32))
        commit = read_point(next(proof))
        tr = Transcript(model, jobs, commit)
        rho = [
            tr.draw(b"rho")
            for _ in range(log(len(model.rows)) + log(len(jobs)) + log(BITS))
        ]
        point = []
        claim = 0
        for _ in rho:
            a, c, h = [read_scalar(next(proof)) for _ in range(3)]
            r = tr.draw(b"sum", vec([a, c, h]))
            point.append(r)
            claim = cubic(a, (claim - a) % P, c, h, r)
        tip, target = read_scalar(next(proof)), read_scalar(next(proof))
        # eq(rho,point), evaluated without expanding the hypercube.
        e = (
            math.prod(
                (1 - a) * (1 - b) + a * b for a, b in zip(rho, point, strict=True)
            )
            % P
        )
        if claim != e * tip * (tip - 1) % P:
            return False
        gamma = tr.draw(b"combine", vec([tip, target]))
        if not ipa_verify(
            b"bits",
            tr,
            commit,
            bit_coeff(point, gamma),
            (tip + gamma * target) % P,
            proof,
        ):
            return False
        j = log(len(jobs))
        return ipa_verify(
            b"slack",
            tr,
            derived(model, jobs, ts, eq(point[:j])),
            eq(point[j : -log(BITS)]),
            target,
            proof,
        )
    except (ValueError, OverflowError, TypeError, StopIteration):
        return False


def emit_control():
    """Generate a Rust control using the workshop's pinned head loader."""
    from pathlib import Path

    s = Path(__file__).with_name("head_certificate.rs").read_text()
    print(
        s.split("    let mut sum = Vec::new();", 1)[0].replace(
            "mod energy_sumcheck;", ""
        )
    )
    print(r"""
    const LIMIT:i64=511*127*K as i64;
    fn ceiling(row:&Row,scales:&[f32],j:usize,c:usize)->i64 {
        let mut a=-LIMIT-1;
        let mut b=LIMIT+1;
        while b-a>1 {
            let m=a+(b-a)/2;
            if dominates(score(row,scales,j,m),j,row.y[c],c) { b=m; } else { a=m; }
        }
        a
    }
    let t=Instant::now();
    let mut hits=0usize;
    let mut max=0i64;
    let mut min=i64::MAX;
    let mut changed=0usize;
    for row in &rows {
        assert!(row.x.iter().all(|x| (-511..=511).contains(x)));
        assert!(row.scale.is_finite() && row.scale>=0.);
        let c=row.c;
        let d=(0..N).filter(|&j| j!=c).max_by(|&i,&j|row.y[i].partial_cmp(&row.y[j]).unwrap().then(j.cmp(&i))).unwrap();
        assert_eq!(exact(row,scales,&w.trits,c).to_bits(),row.y[c].to_bits());
        assert_eq!(exact(row,scales,&w.trits,d).to_bits(),row.y[d].to_bits());
        let mut bad=0;
        for (j,col) in w.trits.chunks_exact(K).enumerate(){
            let dot=col.iter().zip(&row.x).map(|(&a,&b)|i32::from(a)*i32::from(b)).sum::<i32>() as i64;
            assert_eq!(score(row,scales,j,dot).to_bits(),row.y[j].to_bits());
            let good=ceiling(row,scales,j,c)-dot;
            assert!((0..1<<32).contains(&good));
            max=max.max(good); min=min.min(good);
            let wrong=ceiling(row,scales,j,d)-dot;
            assert_eq!(wrong<0,dominates(row.y[j],j,row.y[d],d));
            bad+=usize::from(wrong<0);
            hits+=1;
        }
        assert_eq!(bad,1); changed+=1;
    }
    eprintln!("logits={hits} changed={changed} min={min} max={max} seconds={:.6}",t.elapsed().as_secs_f64());
    Ok(())
}
""")


def test():
    from dataclasses import replace
    from time import perf_counter

    # At 2^24, a raw one-unit advantage can round away. Test the direction
    # of both tie comparisons against the immediately adjacent f32 bin.
    top = score(1 << 24, 1.0, 1.0)
    assert score((1 << 24) + 1, 1.0, 1.0) == top
    assert threshold(1 << 25, 1.0, 1.0, top, 1, 0) == (1 << 24) + 1
    assert threshold(1 << 25, 1.0, 1.0, top, 0, 1) == (1 << 24) - 1
    # Full group proof with a higher integer score that loses on the
    # binary32 tie rule. Integer-only comparisons choose the wrong token.
    tied = [(127,) * 260 + (i,) for i in (0, 1)]
    tx = (511,) * 260 + (1,)
    small, large = [integer(tx, r) for r in tied]
    assert small < large and f32(small) == f32(large)
    release = prepare(tied, (1.0, 1.0))
    for i in (0, 1):
        claim = [Job(tx, 1.0, i, tied[i])]
        assert verify(release, claim, prove(release, tied, claim)) == (i == 0)
    w = [(2, 3, 1, 0), (1, 2, 1, 0), (0, 0, 1, 0), (1, 4, -1, 1), (8, 4, 0, 0)]
    scales = [1.0, 0.5, 0.0, 2.0, 1.0]
    model = prepare(w, scales)
    jobs = []
    runners = []
    for x, s in [((4, -1, 2, 0), 1.0), ((-1, 1, 9, 0), 0.5), ((2, 2, 1, 2), 0.0)]:
        c, r, *_ = sorted(
            range(len(w)), key=lambda i: (-score(integer(x, w[i]), s, scales[i]), i)
        )
        jobs.append(Job(x, s, c, w[c]))
        runners.append(Job(x, s, r, w[r]))
    start = perf_counter()
    wire = prove(model, w, jobs)
    mid = perf_counter()
    assert verify(model, jobs, wire)
    end = perf_counter()
    print("toy", {"bytes": len(wire), "prove_s": mid - start, "verify_s": end - mid})
    assert len(wire) == size(len(w), len(jobs))
    # Recompute proofs for dishonest candidates, rather than changing IDs only.
    for i, run in enumerate(runners):
        wrong = jobs.copy()
        wrong[i] = run
        assert not verify(model, wrong, prove(model, w, wrong))
        assert not verify(model, wrong, prove(model, w, wrong, nonbinary=True))
    wrong = jobs.copy()
    wrong[0] = replace(jobs[0], row=w[0])
    assert not verify(model, wrong, wire)
    assert not verify(model, jobs, wire[:-32] + P.to_bytes(32, "little"))
    assert not verify(model, jobs, wire[:-1])
    for index in (0, 32, len(wire) // 2, len(wire) - 1):
        edit = bytearray(wire)
        edit[index] ^= 1
        assert not verify(model, jobs, bytes(edit))
    # Re-enroll an inconsistent release. The same nominal row pins with
    # different columns show why the setup must bind both to the same head.
    wrong = jobs.copy()
    wrong[0] = runners[0]
    other = list(w)
    other[jobs[0].candidate] = (0, 0, 0, 0)
    mixed = replace(model, columns=prepare(other, scales).columns)
    # Only the first job is used. The runner-up is unchanged in this edit.
    counterfeit = prove(mixed, other, wrong[:1])
    assert verify(mixed, wrong[:1], counterfeit)
    assert not verify(model, wrong[:1], counterfeit)
    print(
        "PASS wrapped negatives, nonbits, wrong pin, edits rejected. Inconsistent setup accepted substitution."
    )
    for count in (1, 72):
        print(
            "sizing",
            {
                "draws": count,
                "bytes": size(248320, count),
                "bit_generators": pad(count) * pad(248320) * BITS,
            },
        )


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise SystemExit("requires assertions")
    if sys.argv[1:] == ["--emit-control"]:
        emit_control()
    elif len(sys.argv) == 1:
        test()
    else:
        raise SystemExit("usage: argmax_proof.py [--emit-control]")
