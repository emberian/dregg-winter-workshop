# Joint search: key-side MLWE (secret/error width sigma_h) AND ciphertext-side MLWE (sender coins sigma_r)
# must both meet the target; q minimal NTT prime satisfying correctness (C) with v uncompressed.
import sys,io,contextlib; sys.path.insert(0,'.')
with contextlib.redirect_stdout(io.StringIO()):
    from est import primal
from inst2 import isprime
from math import sqrt, log, log2
n,f,gamma,sd=100,33,1.5,1.0
tau=sqrt(2*log(2*256*2**128))
def nextq(x):
    q=(int(x)//512+1)*512+1
    while not isprime(q): q+=512
    return q
for label,mal in (("aligned",f*gamma),("signs",3*sqrt(f)*gamma)):
  for w in (1,32):
    best=None
    for k in (3,4,5,6):
      for sr in (1.0,1.5,2.0,3.0,4.0):
        B=sqrt(w)*(sqrt(n)+mal)*sd*sqrt(256*k)
        q=nextq(4*tau*sr*sqrt(2*B*B+1))
        bk=primal(256*k,256*k,q,sqrt(n-f)*sd,sqrt(n-f)*sd)
        bc=primal(256*k,256*(k+1),q,sr,sr)
        b=min(bk,bc)
        if 0.265*b>=128:
            size=(256*k*log2(q)+256*log2(q))/8/1024
            cand=(size,k,sr,q,bk,bc)
            if best is None or cand<best: best=cand
        print(f"[{label} w={w}] k={k} sigma_r={sr}: q={q} (2^{log2(q):.1f}) beta_key={bk} beta_ct={bc} -> min quantum {0.265*min(bk,bc):.0f}")
    print("  SMALLEST CIPHERTEXT MEETING 128 QUANTUM:",best)
