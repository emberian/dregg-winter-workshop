# Instantiation grid for the rebuilt slot-key scheme over R_q = Z_q[X]/(X^256+1).
# Model (spec.md §5): per-dealer secret/error coefficients ~ D(sigma_d); honest part of the slot key
# has width sigma_h = sigma_d*sqrt(n-f); f malicious dealers may add vectors of l2-norm <= gamma*E||s_i||
# each, aligned (worst case). Sender coins r,e1,e2 ~ width sigma_r (CBD_2 -> 1.0).
# Decryption noise coefficient: <e,r> - <s,e1> + e2 (+ compression). Union bound over 256 coefficients,
# target failure 2^-128 per ciphertext -> tail factor tau.
from math import sqrt, log, log2
import sys
sys.path.insert(0,'.')
from est import primal, dual
def isprime(x):
    if x<2: return False
    i=2
    while i*i<=x:
        if x%i==0: return False
        i+=1
    return True
n,f=100,33
tau=sqrt(2*log(2*256*2**128))
print("tail factor tau=%.2f"%tau)
qs=[q for q in range(3329,1<<20) if (q-1)%512==0 and isprime(q)]
pick=[q for q in qs if q in (7681,12289,18433,40961,65537,114689,163841,286721,557057)]
rows=[]
for w in (1,8,32):
  for k in (3,4,5):
    N=256*k
    sigma_h=1.0             # honest aggregate width (Kyber-like)
    sigma_d=sigma_h/sqrt(n-f)
    gamma=1.5               # per-dealer proven l2 slack
    for q in [12289,18433,40961,65537,114689,163841,286721,557057]:
        if not isprime(q): continue
        sh=sqrt(w)*sigma_h*sqrt(N)          # ||s phi|| honest
        sm=sqrt(w)*f*gamma*sigma_d*sqrt(N)  # aligned malicious
        snorm=sh+sm
        sr=1.0
        noise=tau*sqrt((sr*snorm)**2*2 + sr**2)
        ok = noise < q/4
        if not ok: continue
        b=primal(N,N,q,sigma_h,sigma_h)
        rows.append((w,k,q,noise,b))
        break
for (w,k,q,noise,b) in rows:
    print(f"w={w:2d} k={k}: smallest listed NTT prime q={q} (2^{log2(q):.1f}) with tau*noise={noise:.0f} < q/4={q//4}; primal uSVP beta={b} -> classical {0.292*b:.0f}, quantum {0.265*b:.0f} bits")
# ML-KEM-768 exact parameters with an ideal DKG that outputs CBD_2-distributed (s,e) (no malicious skew):
print("ML-KEM-768 (ideal DKG, CBD2 totals): beta=", primal(768,768,3329,1.0,1.0))
# ML-KEM-768 with aligned malicious dealers: noise with snorm=(1+f*gamma/sqrt(n-f))*sqrt(768)
sn=(1+f*1.5/sqrt(n-f))*sqrt(768); print("ML-KEM-768 with aligned malicious dealers: tau*noise=%.0f vs q/4=832"%(tau*sqrt(2*sn*sn+1)))
