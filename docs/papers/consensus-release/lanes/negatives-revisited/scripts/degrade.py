#!/usr/bin/env python3
"""Graceful-degradation curves (static corruption fraction phi). Run: python3 -I degrade.py"""
import math, importlib.util, sys, os
def lt(c,p,k):
    if k<=0: return 0.0
    lp,lq=math.log(p),math.log1p(-p)
    ts=[math.lgamma(c+1)-math.lgamma(i+1)-math.lgamma(c-i+1)+i*lp+(c-i)*lq for i in range(k,c+1)]
    m=max(ts); return (m+math.log(sum(math.exp(t-m) for t in ts)))/math.log(2)
phis=(0.20,0.25,1/3,0.40,0.45,0.50,0.60,2/3)
print("log2 P[privacy break], static corruption fraction phi")
print("design".ljust(54)+" ".join(f"{p:6.2f}" for p in phis))
rows=[("A' k=28 makers, need 26 (k'=26)",28,26),("A' k=42, k'=40",42,40),("A' k=71, k'=69",71,69),
      ("any-trust gen committee g=26 (all corrupt)",26,26),("any-trust g=69",69,69),
      ("holder committee c=800, privacy bound p=363 (>363)",800,364),("holder c=2000, p=818",2000,819)]
for name,c,k in rows:
    print(name.ljust(54)+" ".join(f"{lt(c,p,k):6.0f}" for p in phis))
print()
print("log2 P[liveness loss]: A' ciphertext loses liveness if more than k-k' of its makers dealt a bad key and were not caught")
print("(cut-and-choose: a cheating maker survives with prob 1/2 per slot; all corrupt makers cheat = worst case)")
for (k,kp) in ((28,26),(42,40),(30,26)):
    for phi in (0.1,1/3):
        print(f"k={k} k'={kp} phi={phi:.2f}: all corrupt makers cheat, each uncaught w.p. 1/2 -> bad fraction {phi/2:.3f}: log2 P[> {k-kp} bad] = {lt(k,phi/2,k-kp+1):.1f}")
