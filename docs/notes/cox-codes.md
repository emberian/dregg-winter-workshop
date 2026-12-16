# A coded FFN gate with exact rounding

The [original Walsh experiment](../../scripts/epoch27/product_code.py) lost all its parity guarantees when it rounded the products lane by lane. Change the **basis in which the network rounds**. An XOR convolution followed by a rounded shift retains the parity checks and admits one exact degree-four sumcheck for all the rounding decisions together. With small learned activations the rounding relation needs **zero auxiliary witness columns**.

This is a proposed architecture. It changes the function of a gated FFN and would require training and evaluation. [The executable](../../scripts/epoch27/encoded_gate.py) uses synthetic integers at Bonsai 27B dimensions. It supplies an algebraic check with a direct oracle. No checkpoint inference, trained quality, proof of the surrounding layers, or confidentiality is established here.

## Arithmetic

Use 136 tiles per position. Two learned maps each supply 5,120 coefficients per position, in 48 groups of 37 and 88 of 38. Embed each group on the Walsh labels from `product_code.support`, zero elsewhere. Write H for the unnormalized 128-way Walsh matrix and write ⊙ for componentwise multiplication. A tile computes

    A = Ha, B = Hb
    z = H(A ⊙ B) / 128
    q = floor((z + S/2)/S)

The division by 128 is always exact. Characters multiply by XOR of their labels, so z is the integer XOR convolution of a and b. Its allowed labels are the 114 pairwise XORs of the input supports. Rounding zero gives zero, so q still has that support. Feed q to the down projection. The optional coded output Hq has 14 parity constraints, rate 114/128 and distance at least four because the allowed characters have degree at most five on seven bits. Fixing the other bits leaves the highest-degree monomial nonzero on each restriction. A four-coordinate error can evade a membership test. A model substitution can too.

The three transforms use 2,688 signed additions or subtractions per tile, with no communication across tiles. For inputs bounded by 511, each transformed input fits signed 16 bits. Every intermediate sum in the third transform is bounded by the sum of the absolute products, at most 128 × 38 × 511² by Cauchy–Schwarz and Parseval. Signed 32 bits suffice. The dense projection count becomes 141,557,760 MACs per position versus 267,386,880 for three ordinary projections of width 17,408. The architecture has fewer learned parameters and different interactions. This comparison says nothing about equal quality or measured latency.

## Why one nonnegative sum suffices

Take S = 2 and restrict each learned input coefficient to [−5,5]. Then |q| ≤ 475. At every coefficient the correct q is the unique integer with r = 2q − z in {0,1}, including ties at negative values. Define T = 2Hq − A ⊙ B and U = H1, which is 128 at frequency zero and zero elsewhere. Parseval gives

    sum Tᵢ(Tᵢ − Uᵢ) = 128 sum rⱼ(rⱼ − 1).

Each term on the right is a nonnegative integer and vanishes exactly on a bit. Thus one zero sum enforces the correct quotient everywhere. The terms on the left can be negative individually. That is why a random spot test of the left side is insufficient. The result needs bounded integer inputs and an authenticated way to evaluate the polynomial. A provider announcing the sum is zero gives no assurance.

For wider inputs, use S = 32,768, so |q| ≤ 303. Write z − S q as one implicit bit plus seven radix-four digits with weights 2, 8, 32, 128, 512, 2,048 and 8,192. The top digit lies in [−2,1] and the rest lie in [0,3]. This is exactly the interval [−16,384,16,383]. Let L = S q + Σ weight × digit. Now T = A ⊙ B − HL. Test the same sum plus 128 times the sum over **coefficient** digits of

    d(d − 1)(d − 2)(d − 3)

where the top digit is first increased by two. The penalty is nonnegative on the integers and zero precisely on the allowed set. Combining the high digits before the transform takes one Walsh transform for L. No transform of individual digits is needed. Both formulas have individual degree at most four in the multilinear extensions of the tables. The low-bit test already costs degree four, so radix four halves the digit count relative to binary with no extra sumcheck degree.

## What must be authenticated

Bind the integer coefficient tables a, b, q and any digits before challenges. Assume signed 16-bit a, b and q, signed 8-bit digits, authenticated zero padding and a trustworthy evaluation oracle for their multilinear extensions. Independent checks must enforce the learned maps, support, numerical bounds of the network, and the use of q as the next input. **A commitment to field elements alone does not establish those integer types.** For arbitrary values in these coarse machine types the sum over all 10,027,008 live positions fits 105 bits even without sparsity. Use the prime 2¹²⁷−1. Arbitrary field quotients defeat this bound. The script exhibits that failure on zero inputs.

The [sumcheck theorem](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.pdf#page=37) applies after padding to 24 Boolean variables. At the final random point r, one need not trust a separate commitment to Ha. For each of the seven within-tile coordinates substitute

    yᵢ = (1 − 2rᵢ)/(2 − 2rᵢ).

The extension of Ha at r equals the extension of a at y times the product of the seven denominators. This follows by pulling each 2-by-2 butterfly through the interpolation weights (1−rᵢ,rᵢ). The tile coordinates remain unchanged. Open a, b and the linear combination L at y, plus digits at r. The one-bit version opens only a, b, q at y.

With coins uniform on the field excluding 0 and 1, the algebraic error is at most 96/(2¹²⁷−3). More generally it is at most min(1,96μ) if each next coin has maximum conditional point mass μ after the round message. A predictable first coin lets a prover alter a polynomial to hit a false starting sum while preserving the evaluation at that coin. The code demonstrates this. Commitments, integer enforcement, challenges and opening proofs have separate costs and security assumptions.

Dense five-evaluation round messages total **1,920 bytes** for 24 rounds, excluding all those extras. Packed radix-four digits alone would occupy 17,547,264 bytes across the fixture if stored. They can be regenerated from the bound inputs. The sumcheck prover still folds whole tables after challenges. Powers of two for padding enlarge the formal domain to 16,777,216 lanes. The short transcript provides no automatic streaming or speed guarantee. The polynomial gate method is related to [Lagrange coded computing](https://proceedings.mlr.press/v89/yu19b.html). Here the inputs are Fourier coefficients of a different gate, and exact rounding is checked inside the arithmetic relation.

## Reproduce

Run `python3 -B scripts/epoch27/encoded_gate.py` with NumPy. For each shift the fixture exercises 78,336 independent tiles at 64 layers × nine positions × 136 groups. The shift-15 pointwise control broke parity on every tile. Coefficient rounding preserved all constraints on every tile for both shifts. The fixture's largest absolute q was 70 at shift 15 and 127 at shift one. The proof transcript tests use four tiles and a linear-time trusted oracle. They reject wrong quotients, a four-lane edit invisible to all 14 parity checks, a compensating illegal digit and a modified round message. A predictable challenge, an unbounded field quotient and a coherent unbound replacement input each admit a false or unauthorized claim. The 24-round costs are extrapolated from the degree and domain size.
