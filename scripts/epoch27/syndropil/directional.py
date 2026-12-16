"""Test an exact backward bound for individual winner/rival comparisons.

Same fixture as sort_energy.py. All certificate decisions use integers.
The high precision reference is solely a differential oracle.
"""
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sort_energy import norm, walsh, winner  # noqa: E402


def ceilroot(n):
    a = isqrt(n)
    return a + (a*a != n)


def plane(weight, center, radius):
    # Bound weight * max(d,0) by slope*d + cost. d is twice
    # low minus high, centered at -center in candidate order.
    if weight <= 0 or center >= radius:
        return 0, 0
    slope = (weight*(radius-center) + radius)//(2*radius)
    return slope, max(slope*(radius+center), (weight-slope)*(radius-center))


def forward(x, layers):
    path = [(x, 0, None)]
    initial = norm(x)
    spills = 0
    for t, (indices, signs) in enumerate(layers, 1):
        y, order = [], []
        for i in range(0,len(x),4):
            pre = walsh([x[indices[j]] * signs[j] for j in range(i,i+4)])
            for k in (0,2):
                a,b = pre[k:k+2]
                order.append((a<b, abs(a-b)))
                hi,lo = (max(a,b)+1)//2, min(a,b)//2
                y.extend((hi,lo))
                spills += a % 2
        # Twice an upper bound on squared distance. For this comparator
        # arithmetic pre-round sorting is checked by executing it.
        excess = 2*(norm(y)-initial)
        path.append((y, min(excess, t*spills), order))
        x = y
    return path, excess, t*spills


def reference(x, layers):
    for indices, signs in layers:
        y = []
        for i in range(0,len(x),4):
            pre = walsh([x[indices[j]] * signs[j] for j in range(i,i+4)])
            for k in (0,2):
                y.extend(sorted(pre[k:k+2], reverse=True))
        x = y
    return x


def contrast(layers, path, best, rival):
    # Upper bound (g.x + h)/scale on the true rival minus winner score.
    scale, h = 1<<12, 0
    g = [0]*len(path[0][0])
    g[best],g[rival] = -scale,scale
    uncertain = 0
    for t in reversed(range(len(layers))):
        indices, signs = layers[t]
        y, err2, _ = path[t]
        radius = ceilroot(4*err2)
        order = path[t+1][2]
        new = [0]*len(g)
        h *= 2
        for i,(swapped,s) in enumerate(order):
            a,b = g[2*i:2*i+2]
            k,cost = plane(a-b, s, radius)
            h += cost
            uncertain += cost > 0
            l,r = a-k,b+k
            g[2*i],g[2*i+1] = (r,l) if swapped else (l,r)
        for i in range(0,len(g),4):
            for k,q in enumerate(walsh(g[i:i+4]),i):
                new[indices[k]] = q * signs[k]
        g = new
        scale *= 2
        center = h + sum(a*b for a,b in zip(g,y))
        # Certify a strict negative upper bound, without floating point.
        allowance = norm(g)*err2
        if center < 0 and 2*center*center > allowance:
            break
    return center, allowance, scale, len(layers)-t, uncertain


def check_plane():
    for weight,s,radius in product(range(-8,9), range(17), range(11)):
        k,c = plane(weight,s,radius)
        for d in range(-s-radius, -s+radius+1):
            assert weight*max(0,d) <= k*d+c


def run():
    check_plane()
    rng = Random(5016)
    width,depth = 128,64
    layers = [(rng.sample(range(width), width), rng.choices((-1,1), k=width)) for _ in range(depth)]
    fixtures = [[rng.randint(-511,511) for _ in range(width)] for _ in range(128)]
    truth = [reference(x,layers) for x in fixtures]
    results = []
    for bits in (0,1,2,3,4,5,6,8):
        base = candidate = exact = rounded = combined = probes = steps = near = 0
        for x, oracle in zip(fixtures,truth):
            path, energy, spill = forward([a << bits for a in x],layers)
            y,err2,_ = path[-1]
            c = winner(y)
            candidate += c == winner(oracle)
            margin = y[c]-max(y[:c]+y[c+1:])
            base += margin**2>energy
            rounded += margin**2>spill
            combined += margin**2>err2
            valid = True
            for j in sorted(range(width), key=y.__getitem__,reverse=True):
                if c==j:
                    continue
                if (y[c]-y[j])**2 > err2:
                    break
                z, budget, den, n, n_near = contrast(layers,path,c,j)
                # Independent comparison to exact dyadic contrast, including
                # abstentions. Compare sqrt(budget/2) to positive distance.
                delta = ((oracle[j]-oracle[c])<<bits)*den - (z<<depth)
                assert delta<=0 or 2*delta*delta <= budget<<(2*depth)
                probes += 1
                steps += n
                near += n_near
                if z>=0 or 2*z*z<=budget:
                    valid = False
                    break
            if valid:
                assert c==winner(oracle)
            exact += valid
        results.append(dict(bits=bits,agree=candidate,energy=base,rounding=rounded,
                            either=combined,directional=exact,backward_contrasts=probes,
                            backward_layers=steps,positive_intercepts=near))
        print(bits,results[-1],file=sys.stderr)
    print(json.dumps(dict(seed=5016,width=width,depth=depth,examples=128,results=results),indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("checks need assertions")
    run()
