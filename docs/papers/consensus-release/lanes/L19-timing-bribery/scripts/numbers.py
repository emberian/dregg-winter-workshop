#!/usr/bin/env python3
"""Small numeric checks used in the L19 report.

1. Decode the Aptos mainnet on-chain threshold configs fetched into ../web/ (FixedPoint64 = u128 little-endian / 2^64).
2. The statistical term of eprint 2026/1826's core lemmas, C(n, t-1) / |share space|, for our share spaces:
   construction A shares a 256-bit K limb-wise over GF(2^16) (16 independent limbs), threshold ML-KEM shares
   768 coefficients over GF(3329).  The paper needs C(n, t-1) * 2^lambda <= |space| for its proof to give lambda
   bits; this is a sufficient condition of THEIR proof technique, not an attack.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
WEB = os.path.join(HERE, '..', 'web')


def fp64(hexbytes):
    b = bytes.fromhex(hexbytes)
    return int.from_bytes(b, 'little') / 2 ** 64


def aptos():
    for name in ('mainnet-0x1__chunky_dkg_config__ChunkyDKGConfig.json',
                 'mainnet-0x1__randomness_config__RandomnessConfig.json'):
        p = os.path.join(WEB, name)
        if not os.path.exists(p):
            print(f"  {name}: not fetched"); continue
        d = json.load(open(p))
        data = d['data']['variant']['data'][2:]
        kind = d['data']['variant']['type_name']
        sec, rec = fp64(data[:32]), fp64(data[32:64])
        print(f"  {d['type']} ({kind}): secrecy {sec:.4f}, reconstruction {rec:.4f}")


def log2binom(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def imc():
    lam = 128
    spaces = {'A: K over 16 limbs of GF(2^16)': 256.0,
              'threshold ML-KEM: 768 coeffs of GF(3329)': 768 * math.log2(3329)}
    print(f"  need log2 C(n,t-1) + {lam} <= log2|space|")
    for n in (100, 139, 200, 1000, 2000):
        t = 2 * ((n - 1) // 3) + 1          # full quorum 2f+1
        lb = log2binom(n, t - 1)
        row = [f"n={n:5d} t={t:5d} log2C={lb:7.1f}"]
        for k, bits in spaces.items():
            row.append(f"{k.split(':')[0]}: {'ok' if lb + lam <= bits else 'proof bound vacuous'}")
        print("  " + "; ".join(row))


if __name__ == '__main__':
    print("Aptos mainnet threshold configs (fetched 2026-12-21):")
    aptos()
    print("2026/1826 statistical term against our share spaces:")
    imc()
