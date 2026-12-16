# A hidden evaluation through a graded network

[Run the deterministic NumPy experiment](../../scripts/epoch27/quotient_network.py) with
`python3 -B scripts/epoch27/quotient_network.py`. This is an exact synthetic network over
the field of order p = 2³¹ − 1. The construction combines the hidden polynomial evaluation
of [Catalano and Fiore](https://eprint.iacr.org/2015/194) with batch interpolation as in
[Lagrange coded computing](https://proceedings.mlr.press/v89/yu19b.html). We restrict the
architecture so that different branches can use different numbers of evaluation rows.

## Make the error subspace survive the gates

Use three residual registers of widths 64, 24 and 16. Their grades are 1, 2 and 4.
Start with (x, 0, 0). Each of 64 layers applies the following updates simultaneously.

    a' = a + a A
    b' = b + b B + ((a U) ⊙ (a V)) C
    c' = c + c D + ((b S) ⊙ (b T)) E

All matrices are ternary. The two product widths are 128 and 48. Read out c.
Linear mixing preserves grade. Products add grades. Consequently the three registers
remain polynomial functions of input of degree at most 1, 2 and 4 at every depth.
The layers have independent weights. This example has no biases.

Encode a public batch of m input vectors by a polynomial vector X(z) of degree
k = m + s − 1. At nodes 0,…,m−1 encode the actual requests. At s distinct secret
points αᵢ sampled uniformly outside those nodes, encode independent uniform random
vectors rᵢ. A trusted verifier first computes F(rᵢ) on the intended model. Each
(αᵢ, rᵢ) is private and single use. Give the evaluator X at nodes 0,…,k.
For each choice of secret points the map from r to these s extra rows is bijective.
Thus the public encoding discloses no information about α, even given every request.

Evaluation modulo the polynomial ∏ᵢ(z−αᵢ) is the private quotient. Multiplication
and addition commute with this evaluation. The kernel is an ideal, so an invisible
perturbation remains invisible through every gate. What blocks targeted perturbations
is hiding the quotient and bounding the degree. The evaluator never divides by or
sees the secret polynomial. It represents a register of grade g by gk+1 consecutive
samples. Before a product, extend each operand to the target grade's nodes using
a forward-difference triangle followed by modular sums. No interpolations occur
along same-grade linear paths.

## Check only the answer

The evaluator delivers m complete output vectors. After receiving and fixing them,
the verifier sends s independent uniform projection vectors βⱼ of output width.
For each βⱼ the evaluator returns the projections of its remaining D+1−m rows,
where D = 4k. The verifier combines the claimed answers' projections with these
extra values, interpolates the unique degree ≤ D polynomial in each column and
checks it at **every** αᵢ against βⱼ · F(rᵢ). The response has s(D+1−m) field
words regardless of depth or output width. Extra input rows, challenges and complete
answers also cost bandwidth. A token alone cannot supply the projected logits.

For any fixed wrong answer row, all s projections miss its error with probability
p⁻ˢ. Otherwise some projected difference is a nonzero polynomial of degree ≤ D
even if the evaluator adapts its extra rows to the challenges. The secret points
remain uniformly hidden. All s must be distinct roots for acceptance. For D < p−m
the one-attempt probability of accepting an incorrect output is at most

    p⁻ˢ + ∏_{i=0}^{s−1} (D−i)/(p−m−i).

A verifier can also receive the complete extra vectors and skip β, dropping the
first term. Neither check authenticates physical execution, protects the public
model or prompt, nor gives a transferable proof. The proof assumes uniform randomness,
a fixed authenticated model in private setup, canonical field elements, the exact
specified circuit, no feedback during evaluation, and retirement after the attempt.
The test uses deterministic seeds for reproducibility.

## What the controls show

| Count over the 64 layers | m=8, s=1 | m=32, s=6 |
|---|---:|---:|
| Clear ternary multiply-adds | 14,057,472 | 56,229,888 |
| Online coded ternary multiply-adds | 20,434,944 | 88,141,824 |
| Private setup ternary multiply-adds | 1,757,184 | 10,543,104 |
| Ratio including setup, ternary operations only | 1.579× | 1.755× |
| Extra evaluation extension additions | 4,046,848 | 84,641,792 |
| Clear gate products | 90,112 | 360,448 |
| Online coded gate products | 240,640 | 1,072,128 |
| Projection challenge, four bytes per element | 64 B | 384 B |
| Extra reply | 100 B | 2,808 B |
| Ideal one-attempt bound, bits | 25.96 | 142.89 |

For m=8, evaluating the whole network at all 33 nodes would use 4.125× the clear
ternary multiply-adds. Independent full runs checked 226,304 register values at
all public and secret nodes across all 64 layers. A three-coordinate edit passed
two fixed moments and failed the hidden check. A replacement final layer failed.
A degree-32 error polynomial hit exactly its 32 guessed points. Disclosing β before
the public answers lets the evaluator change two coordinates in its kernel.
Reusing the same secret point and trap on two batches differing in one lane reveals
α as the last root of the input difference polynomial and allows a forged answer.
Squaring the last register and truncating back to 33 values kept every public
answer and lost the hidden evaluation.

These counts omit encoding, verification, projected replies, ordinary residual
additions and memory movement. Full-field activations can cost substantially
more than narrow int8 activations. The extension scheme costs quadratically in
batch size and its dependence chain can serialize hardware. Width has the opposite
effect. Scaling all register and gate widths by 80 would grow dense counts by
6,400 and extension work by 80. For m=32 this changes the number of extension
additions per clear ternary multiply-add from 1.505 to 0.0188. It also enlarges
the challenge and output vectors by 80. This is a scaling identity, with no
assumption that the two operations cost the same. A useful test is to
replace this extension by a fast transform over a field with suitable roots of unity.

The main mathematical cost is expressivity. High grades cannot feed back freely
into low grades. This entire circuit computes a quartic polynomial and could be
replaced by an equivalent quartic implementation. No language quality or equivalence
to Bonsai follows. Architecture training, full-width costs, authenticated token
selection and any degree refresh would need separate experiments.
