# Binary multiplication on a 256-bit EVM

Two scalar kernels and a full benchmark for [the terminal fold](../../dreggference/evm/test/BinPcsSwar.t.sol).
For a binary polynomial of degree below 32, store coefficient i at bit 8i.
Write B = 256, K = B³², W = (K−1)/255 and P(z) = z AND W.
Each GF64 value takes two stack words. XOR adds in either basis.

## One MULMOD for a GF32 product

Use the field with x³² = x⁷+x³+x²+1. Set M = K−B⁷−B³−B²−1.
The product of expanded a and b is P(mulmod(a,b,M)).
Integer reduction makes the same substitutions as polynomial reduction
before taking each coefficient modulo two. The following dense bound
dominates every input pair because all substitutions have positive signs.

```python
d = [min(i+1,63-i) for i in range(63)]
for i in range(62,31,-1):
    for j in (7,3,2,0):
        d[i-32+j] += d[i]
assert max(d[:32]) == 128
```

Thus there is no carry and the resulting integer is below M. For the field
checks, x^(2^32) = x and gcd(x^(2^16)+x, x³²+x⁷+x³+x²+1) = 1.
The trace of x²⁵ is 1, so t² = t+x²⁵ defines a quadratic extension.
To multiply a+bt by c+dt use four MULMODs, with R the raw MULMOD modulo M.

```
u = R(a,c)
v = P(R(b,d))
low  = P(u XOR R(v,B^25))
high = P(u XOR R(a XOR b,c XOR d))
```

The [wire field](../../dsig-v2/crates/dsig-binfield/src/gf64.rs) generator
maps to 0xad3bdf55 + 0x3bfecd82 t, with each hex constant written **before**
expansion. This element r satisfies r⁶⁴ = r⁴+r³+r+1, checked by successive
tower products. Convert by XORing powers rⁱ for set bits i. Grouping by
nibble costs 16 × 16 × 64 bytes of expanded lookup tables. The inverse
is the inverse binary matrix of the 64 columns rⁱ.

## Keep the wire polynomial

Split a wire limb at bit 32 and expand both halves. For two such words
the exact integer product splits into L = MUL(a,b) and
H = MULMOD(a,b,K−1) − L. No borrow correction is necessary because each
byte of L+H counts at most 32 pairs in a cyclic convolution. This also
holds for a sparse multiplier Q = B⁴+B³+B+1.

```
(e,g) = split(a,c)
(k,j) = split(b,d)
(s,t) = split(a XOR b,c XOR d)
v = P(k XOR t XOR g XOR j)
(u,w) = split(P(j),Q)
high = P(g XOR s XOR e XOR k XOR u XOR (((v >> 224) * Q) >> 32))
low  = P(e XOR ((v XOR P(w)) * Q))
```

Here v and P(j) are the third and fourth 32-coefficient blocks of the
unreduced Karatsuba product. The overflow w from folding the fourth block
needs one more fold. Its degree is below four, so it cannot affect high.
Five-bit spacing can multiply two 26-bit blocks directly (51 coefficients,
maximum 26), but three blocks per input require more partial products.

## Local measurement

Solc 0.8.30 via IR, 10,000 optimizer runs, Cancun, Forge. In memory-safe
Yul, unroll N calls replacing (a,b) with the result while keeping (c,d)
fixed. Start gasleft before loading each expanded constant OR a distinct
out-of-range CALLDATALOAD, end after the last result, then compare to a
bit-serial reference. Seeds before expansion were ce3d9460, d804530b,
cb477398, 4a27a1e3. All-ones inputs also passed.

| Basis | N = 1 | N = 31 | Difference / 30 |
|---|---:|---:|---:|
| Wire | 397 | 10,627 | 341 gas |
| Tower | 205 | 4,675 | 149 gas |

These slopes include repeated internal calls. They exclude expansion,
basis conversion, memory traffic for coefficient arrays and the outer
degree-five product.

## Full 255-butterfly fold

Run `python3 dreggference/scripts/tower_fold.py` from the repository root
with Forge and solc 0.8.30 installed. The [generator](../../dreggference/scripts/tower_fold.py)
copies the SWAR fixture harness into a temporary project and runs both
implementations. All six tests passed, including the Rust fixture and the
dense and sparse coefficient checks against the Lean runtime.

| Fixture stage | Gas |
|---|---:|
| Build tables and convert 1,280 input limbs and 40 challenge limbs | 821,514 |
| Tower fold | 1,222,467 |
| Convert five outputs back | 41,489 |
| **Tower total including 13 gas of instrumentation** | **2,085,483** |
| SWAR total including tables | 1,472,631 |
| Lean differential | 2,537,825 |

Each tower butterfly multiplies three pairs of degree-four polynomials
modulo Y⁵+Y²+1. The five diagonal products and ten pairwise sums recover
each polynomial product in 15 MULMODs. Folding t² after the Y reduction
costs five more, for 50 MULMODs per butterfly. The input lookup tables
group six bits and pack both GF32 components into the two lowest bits of
each byte. Eight-bit tables gave 2,088,716 gas overall.

Keep SWAR for this boundary. The tower saves 250,164 gas inside the fold,
then spends 863,016 on conversion and instrumentation. Reusing expanded
data across four comparable folds would cover that overhead if intermediate
results stayed in the tower. This fixture consumes each input once.
