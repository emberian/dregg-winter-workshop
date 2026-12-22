# Variant: per-dealer width sigma_d = 1 (at or above the smoothing regime, so sums of dealer
# Gaussians are Gaussian). Honest part width sigma_h = sqrt(n-f)*sigma_d. Key norm worst case:
# (sqrt(n) + f*gamma)*sigma_d*sqrt(256k)  [aligned malicious];  "signs" variant: (sqrt(n)+sqrt(f)*gamma*c)
import io,contextlib,sys; sys.path.insert(0,".")
with contextlib.redirect_stdout(io.StringIO()):
    from est import primal
from math import sqrt, log, log2
def isprime(x):
    if x<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if x%p==0: return x==p
    d=x-1;r=0
    while d%2==0: d//=2;r+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        y=pow(a,d,x)
        if y in (1,x-1): continue
        for _ in range(r-1):
            y=y*y%x
            if y==x-1: break
        else: return False
    return True
n,f,gamma=100,33,1.5
tau=sqrt(2*log(2*256*2**128))
primes=[q for q in range(513,1<<30,512) if (q-1)%512==0 and isprime(q)]
if __name__=="__main__":
 for label,mal in (("aligned malicious f*gamma",f*gamma),("random-sign combination ~ 3*sqrt(f)*gamma",3*sqrt(f)*gamma)):
   for w in (1,32):
     for k in (2,3,4):
         sd=1.0; sh=sqrt(n-f)*sd
         snorm=sqrt(w)*(sqrt(n)+mal)*sd*sqrt(256*k)
         noise=tau*sqrt(2*snorm**2+1)
         q=next(p for p in primes if noise<p/4)
         b=primal(256*k,256*k,q,sh,sh)
         print(f"[{label}] w={w:2d} k={k}: q={q} (2^{log2(q):.1f}); honest sigma_h={sh:.1f}; primal beta={b} -> {0.292*b:.0f} classical / {0.265*b:.0f} quantum; |ct|~{(256*k*log2(q)+256*4)/8/1024:.2f} KiB (v at 4 bits/coef); |pk_slot|=|release share|={256*k*log2(q)/8/1024:.2f} KiB")
