# Six Frobenius reductions for the native terminal scalar

15 December 2026. A relay with the existing public JSP2 packet can reduce the **main term** of the [row functional](row-h.md) to a nine-round column sumcheck and six short lines, ending with five direct evaluations. The helper sends 5,800 extra bytes. This leaves the proof, commitment, GF320 field, bank, original opening and original coins intact. It changes the verifier by adding probabilistic checks. The exercise has no vault authority.

## What changes

Keep the existing 584-run bank computation. Subtract its scaled contribution from the final scalar in characteristic two by XOR. This leaves

    sum_j Y[j] H[j],   H[j] = sum_i lambda[i] phi(R[i] C[j]).

Insert zeros in Y at 72 through 127. Run a quadratic sumcheck on the 512-column dot product. At the end, independently evaluate Y at the nine challenges x and receive a claim for H(x). All the input to this sumcheck is public. The H claim still has to be checked.

Write E for GF(2^320) with the existing basis X^k Y^l where the indeterminate Y here is the tower generator. The [native linearized polynomial](../../dsig-v2/crates/dsig-binfield/src/pcs.rs) gives

    phi(w) = sum_t c_t w^(2^t),   0 <= t < 320.

On the three browser fixtures all 320 coefficients are nonzero. The checked expression for H(x) is a sum over t of c_t times the following product, with Z = z^(2^t) on the 14 original non-bit coordinates and r the five original row coins.

    product_(i=0..8) (1 + Z_i + x_((i+1) mod 9))
    times (1 + Z_11 + r_2)
    times product_(i=0,1) ((1+Z_(9+i)+r_i)(1+Z_(12+i)+r_(3+i)) + Z_(9+i) r_i).

The last two factors account for the actual XOR permutation of the physical row. They follow by summing the two coupled Boolean coordinates.

## Making 320 terms foldable

Give the public function 24 variables a. These are r, x, six independent coordinates initially alpha^(2^k) for k=0..5, and four initially alpha^(64j) for j=1..4. For each t, take the Frobenius conjugates at t of the dual basis of X and of Y. Contract the 64 dual X terms against the monomial expansion of the six coordinates. Contract the five dual Y terms against 1 and the four coordinates. Their product is c_t at the original point. On a line its degree is at most seven. Including the previous product, each term G_t has degree at most 21.

The identity that matters is

    G_t(a)^(2^m) = G_(t+m)(a^(2^m)).

All term-dependent coefficients are conjugates in the same order. Fixed Boolean coefficients remain fixed. If the current claim is S on 2m consecutive terms, let P(T) be the sum on the upper half at a + T (a + a^(2^m)). The prover supplies v = P(0). Then P(1) must equal u = (S + v)^(2^m). Send the 20 coefficients of

    Q(T) = (P(T) + v + T (u+v)) / (T (T+1)).

Draw b after the message, retain the upper half and replace a by the point at b and S by v + b(u+v) + b(b+1)Q(b). Run m = 160,80,40,20,10,5. A wrong incoming claim forces at least one wrong endpoint because Frobenius is injective. The discrepancy has at most 21 roots for fixed messages. Nine quadratic rounds and six lines cost a conditional interactive error at most (18+126)/2^256 for independent uniform 256-bit challenges. Fiat-Shamir and quantum composition are open. The host uses Keccak for transcript diagnostics. No security tier is inferred.

Five terms at t = 315..319 remain. For the X dual contraction, write d=X^(2^t) and a0..a5 for the six current coordinates. The numerator is

    product_k (a_k + d^(2^k)) + d^3 + d^2 + 1
    + a0 (d^2 + d) + a1 (d+1) + a0 a1.

Divide by d²+1. This follows from the dual power basis for X^64+X^4+X^3+X+1 and is checked against the literal calculation.

## Cost and limitations

The [host control](../../dreggference/scripts/phi_host.rs) matched all 512 original weights, the bank and final scalar, the linearized coefficients, each line and the sparse terminal on transfer, withdrawal and Standard128. A changed starting scalar with the same fold messages failed. The six quotient interpolations took about 6.2–6.6 ms on these runs with the warm test library. The additional 145 scalars comprise 18 column messages, one H claim and 126 line elements.

The [Osaka probe](../../dreggference/scripts/phi_osaka.py) priced the binary maps in isolation. All six m and 315 are multiples of five. They preserve Y and only require a fixed 64-bit map per limb. It measured 911,178 gas above intrinsic for 220 sets of five limb maps, including the 56 final forward squares' limb transforms. Forward squaring also needs a small Y permutation and XOR, omitted from the meter. It uses real fixture words as representative inputs and validates each limb independently.

A screen charges at most 511 full products for dense Y evaluation, 19 for sumcheck and its last product, 276 for the lines, 5 × 29 for final terms plus the initial alpha powers. At 6,009 gas per multiplication plus the measured map work this is roughly 6.7M gas before decoding, staging, transcript and call overhead. It targets the 20.46M basis and projection pair. Keeping the 13.94M start and 8.91M opening would still leave roughly 29.6M per proof after the public maps. This is not a $30 solution. Only the limb-map component was measured on Osaka.

A second 64-term phi candidate is included for contrast. It agrees with its own dense expansion but changes the original scalar. It would require a new prover, hiding argument and transcript. The six-line construction above uses the original 320-term function.

## Reproduce

From the repository root with the existing browser exports and a matching warm library:

```sh
export DSIG_THREADS=2
python3 -B dreggference/scripts/phi_reduce.py --rlib target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib /tmp/dww-row-{transfer,withdraw,standard}
python3 -B dreggference/scripts/phi_osaka.py /tmp/dww-row-{transfer,withdraw,standard}
```
