# DRGWIBE1 partial decryption leakage to a claimant who built the ciphertext (knows r_c, e_eff):
# y = d_i - <abort_key_i, r_c> = <s_i, e_eff> - <e_i, r_c> + p_dec,  p_dec ~ U[-B,B]  (sec_gated_release.rs:4486-4491)
# Per query: 70 integer equations in 2*k*70 unknowns. Coefficients: e_eff ~ U[-4069,4069] (rounding residue + eta), r_c ~ U[-4,4].
from math import sqrt, log2, log
P=(1<<61)-(1<<54)+1
def pt(j): m=j//2+1; return m if j%2==0 else -m
cfg={ (2,3):2**35.9, (3,5):2**38.9, (5,8):2**40.3 }
k=43
for (t,N),B in cfg.items():
    # aggregated share coefficient variance: sum over N dealers of (U[-4,4] + sum_r x^r U[-5,5])
    xmax=max(abs(pt(j)) for j in range(N))
    var_s=N*(20/3+sum((xmax**r)**2*10 for r in range(1,t)))
    sig_s=sqrt(var_s); sig_eeff=4069/sqrt(3)
    typical=sqrt(2*k*70)*sig_s*sig_eeff      # magnitude of the secret-dependent term per coefficient
    sd_per_query=70*typical/(2*B)              # crude statistical distance bound per query (uniform shift)
    # least-squares (ILWE) recovery: per-unknown error ~ sigma_noise/(sigma_coef*sqrt(M)) <= 1/4
    sig_noise=B/sqrt(3)
    M=(sig_noise/(sig_eeff*0.25))**2*2*log(2*2*k*70)
    print(f"({t},{N}): beta_pdec=2^{log2(B):.1f}, typical secret term=2^{log2(typical):.1f}, ratio=2^{log2(B/typical):.1f}; statistical-distance bound per query ~2^{log2(sd_per_query):.1f} (exhausted after ~2^{-log2(sd_per_query):.0f} queries); least-squares share recovery ~2^{log2(M):.1f} equations = 2^{log2(M/70):.1f} queries per seat (all t seats answer each query)")
