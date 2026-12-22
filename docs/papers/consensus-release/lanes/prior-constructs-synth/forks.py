# Nonce-matrix pool used for k identities (a k-way fork, or deliberate reuse). Per-coefficient scalar model:
# release_i = y0 + <u_i, P> + c_i * S ; y0 ~ N(0,a) wide mask shared by the pool, P narrow columns with
# <u_i,P> ~ N(0,b) independent across i when the u_i are near-orthogonal. Fisher information about S, in
# units of one ordinary release (c^2/(a+b)). K=1 pools (no nonce matrix, b=0): any two releases give S exactly.
import numpy as np
a = 2.0**(2*37.3); b = 2.0**(2*36.6)     # Ringtail 128-bit row as transposed in negatives-revisited 8.1
rng = np.random.default_rng(1)
print("k forks | worst case (c_i chosen to cancel y0) | random c_i (mean of 2000) | b>=a variant worst")
for k in (1, 2, 3, 4, 8, 16):
    Sig = a*np.ones((k,k)) + b*np.eye(k); Si = np.linalg.inv(Sig)
    w = np.linalg.eigvalsh(Si).max() * k           # worst unit-norm-per-entry c: top eigenvector scaled to ||c||^2=k
    r = np.mean([ (c@Si@c) for c in rng.choice([-1.0,1.0], size=(2000,k)) ])
    Sig2 = a*np.ones((k,k)) + 4*a*np.eye(k); w2 = np.linalg.eigvalsh(np.linalg.inv(Sig2)).max()*k*(a+4*a)
    print(f"  {k:2d}    | {w*(a+b):6.1f} | {r*(a+b):6.1f} | {w2:6.1f}")
