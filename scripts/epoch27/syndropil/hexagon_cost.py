"""Count the hypothetical Part I transition dictionary, without building it.

Gupte, Ragavan, Vaikuntanathan, hexagon:2612.02770v2, Defs. 8.1/8.2
(example template only) and Lemma 6.3. This is not a security estimator.
"""
from math import isqrt, log10, prod
from itertools import count


def lg(x):
    return (x-1).bit_length()


def ceil_sqrt(x):
    return isqrt(x-1)+1


def count_terms(d, r, g):
    term = total = 1
    for j in range(1, g+1):
        term = term*(d+1-j)*(r-1)//j
        total += term
    return total


def probe(lam):
    v = lg(lam+2)
    t = v**4
    K = 2**14*t*t
    y = 1 << lg(4096*t*t)
    T = 4*t*(2*y-2)
    R = []
    for r in count(3,2):
        if all(r%p for p in R):
            R.append(r)
            if prod(R)>T:
                break
    assert R[-1]<2*(1 << lg(128*(64+lg(T+2))**2))
    ns = 1 << lg(2*ceil_sqrt(v**9))
    gamma = 9 * lg(64*(t+1))**3 + 1
    H = 1201*t*(16*t*t+1)**3*gamma
    ell = lg((1 << 14)*H*K*len(R))
    J, left, matrix, entries = 1,0,0,[]
    for i,r in enumerate(R):
        n = ns+i
        d = 4*n+1
        # tau is 1/s for these rows. Largest binary s with
        # (s*r)^5 <= (r-1)^5 * n^3. No logarithm approximation.
        s = 1
        assert r**5 <= (r-1)**5 * n**3
        while (2*s*r)**5 <= (r-1)**5*n**3:
            s *= 2
        w = (2*d*(r-1)+s*r-1)//(s*r)
        W = (r-1)//2 + r*ceil_sqrt((7*w*ell+19)//20)
        g = min(4*W,w,d)
        total = count_terms(d,r,g)
        J *= total
        left += g*lg((3*d*(r-1)+g-1)//g)
        matrix += 4*t*d*lg(r)
        entries.append((r,n,d,s,w,W,g,total.bit_length()))
    assert left > v  # test 7 fails. Definition 8.8 sends the input bit in the clear.
    print(f'lambda={lam} v={v} t={t} n*={ns} R={R} test7={left} > {v}')
    print('first field r,n,d,1/tau,w,W,g,bits in count:',entries[0])
    print(f'hypothetical log10(J)={log10(J):.3f}  log2(J) floor={J.bit_length()-1}')
    print(f'one copy of all A, dense fixed-bit packing: {matrix/8/2**30:.3f} GiB')
    return entries,left,J


if __name__ == "__main__":
    assert count_terms(5,3,2) == 1+10+40
    a=probe(128)
    assert a[0][0][:5] == (3,32768,131073,256,683)
    probe(256)
