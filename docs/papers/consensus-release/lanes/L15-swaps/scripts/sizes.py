#!/usr/bin/env python3
from math import comb, log2, ceil
print("attested variant: bytes on chain B")
for n in (16, 100, 400):
    t = 2*((n-1)//3)+1
    depth = ceil(log2(n))
    esc_list = 2*n*32                 # both outcome commitment lists stored in the escrow
    esc_root = 2*32                   # or two Merkle roots
    claim_list = t*32 + ceil(n/8)     # t preimages + bitmap
    claim_root = t*(32 + depth*32)    # t preimages with Merkle paths
    print(f"  n={n:4d} t={t:4d}  escrow(list)={esc_list:6d}B claim(list)={claim_list:6d}B | escrow(roots)={esc_root}B claim(paths)={claim_root:6d}B")
print("sealed variant: off-chain ciphertext, ML-KEM-768 ct=1088B + 32B wrapped share per validator + 48B AEAD")
for n in (16, 100, 400):
    print(f"  n={n:4d}  one sealing = {n*(1088+32)+48:7d} B")
print("cut-and-choose over N sealings, open N/2, claim with any unopened preimage: cheat prob = 1/C(N,N/2)")
for N in (16, 32, 44, 64, 128, 132):
    print(f"  N={N:4d}  log2(cheat) = -{log2(comb(N, N//2)):.1f}   data at n=100: {N*(100*1120+48)/1e6:.1f} MB")
