# Reusing the query that consumes a value

## One concrete recursive simplification

A child already chooses which combination of three wiring values it needs. Carry that combination as one public matrix evaluation. The same trick applies to its three constant values. This reduces **six source claims to two per active region** when these are their only consumers. It leaves the number of matrix IDs unchanged. A group receiving a single source skips the multi-source sumcheck. Count groups with repeated sources separately.

The [ragged verifier](../../dsig-v2/crates/dsig-slab/src/word_ops.rs) draws $g$ after the outer finals. For each region and either matrix $M$ it uses
$$
 M_g = M_0 + g M_1 + g^2 M_2 .
$$
The current [public matrix oracles](../../dsig-v2/crates/dsig-slab/src/carried_public.rs) extend the four side rows $(M_0,M_1,M_2,0)$ multilinearly. Coordinates are low bit first. In characteristic two put $d=1+g$. For $g\ne1$,
$$
 M_g = d^3 \widetilde M(g/d,g^2/d^2).
$$
The four interpolation weights multiplied by $d^3$ are $(1,g,g^2,g^3)$. The fourth value vanishes. At $g=1$ this normalization fails.

**Prefer a division-free registered basis.** For fixed non-side coordinates let $(A,B,C)=(M_0,M_1,M_2)$. Change the four Boolean rows to $(A,A+B,A+C,A+B+C)$. The multilinear extension becomes
$$
 M'(s,t)=A+sB+tC.
$$
The side point $(g,g^2)$ now gives the required linear functional for every $g$, including zero and one. This is an identity over the extension field. It spends no additional probability of agreement and assumes no independence between $g$ and later inner points.

For example, in $\mathbb F_4=\mathbb F_2[u]/(u^2+u+1)$ take $A=1,B=u,C=u+1$ and $g=u$. The new rows are $(1,1+u,u,0)$. The query returns $1+u^2+(u+1)^2=0$. At $g=1$ the query returns the fourth row $0$, as required. This tiny exhaustive check also exercises nonzero fourth rows.

```python
from itertools import product

def mul(x, y):
    times_u = (x << 1) ^ (7 if x & 2 else 0)
    return (x if y & 1 else 0) ^ (times_u if y & 2 else 0)

def lerp(x, y, r):
    return x ^ mul(x ^ y, r)

for a, b, c, s, t in product(range(4), repeat=5):
    low = lerp(a, a ^ b, s)
    high = lerp(a ^ c, a ^ b ^ c, s)
    assert lerp(low, high, t) == a ^ mul(s, b) ^ mul(t, c)
```

### What must actually be connected

1. Bind the basis to the registered matrix identity and verifier book. Update both oracle evaluation paths and both Boolean tables in the fold provers. Wiring phase one must also weight its three sides by $(1,s,t)$. Changing just the evaluation function breaks the fold on non-Boolean points. Existing basis consumers must use the new contract or retain distinct IDs.
2. Use the exact $g$ drawn after the finals and before the inner rounds, from the child's authenticated transcript. Derive the row $r$ and inner point $q$ in the book. Require the wiring point $(q,r,g,g^2)$ and constant point $(r,g,g^2)$. Keep the lane bits in the slab segment query only. Pin region order, padding, source counts, IDs and both claim values through the parent reduction. The [host extractor](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) is useful as an independent reference.
3. In the **plain** inner verifier, start from $F_0+g F_1+g^2 F_2+C_g$ and end at $v W_g$, where $v$ is the value of the claimed segment at the lifted query. The hidden verifier must enforce the corresponding masked identities, including the bank and product obligations. Do not substitute plaintext equations on masked messages. Compare with the original verifier for $g=0,1$ and random extension values, irregular widths, a zero segment value, singleton and merged groups, then change each source independently.
4. Carry the same reduced values into the parent and discharge them against the registered oracles. A digest over advice alone does not prove it was consumed. This optimization does not close child PCS authentication, Twist checks or history semantics. Measure the final receipt, witness words, padding and verifier work together.

## What FUSE suggests for inference

Lee, Kim and Oh's [FUSE, ePrint 2026/3324](https://eprint.iacr.org/2026/3324) describes recomputing Freivalds folds from the frontend's operands and using the backend's existing sampled encoding checks to link those operands. Its abstract reports a composed soundness bound matching one product, a reusable weight certificate and a mixed-height construction whose savings are counted. It reports Fiat–Shamir with proof of work in the random-oracle and algebraic group models. The paper's speedups on a reduced GPT-2 block and its security claims cannot be transferred to BinPcs or the QROM by analogy. This is an abstract-level reading. The PDF was unavailable for checking theorem hypotheses and page numbers. The side-basis identity above is an independent workshop derivation.

A first experiment on the [Bonsai equations](public-inference-equations.md) can reuse the projection sumcheck's terminal input query. Require the frontend proving normalization, gating and quantization to answer the same query on its quantized output. For a feed-forward block, pin the common normalized input to both gate and up branches, and bind the transformed product to the down operand. Compare against replay on a trace where one supplied projection input is negated but its matrix product is recomputed correctly.

For two fixed unequal zero-padded arrays with $m$ multilinear variables, evaluation at a uniform independent field point agrees with probability at most $m/|E|$ by the polynomial identity bound. This argument requires both arrays to be fixed before the query, including scales, ordering, padding and signed representation. Check whether the transcript actually samples each coordinate freshly conditional on the prior history. Sumcheck challenges can arrive adaptively. A purported nearby polynomial selected after the query, incompatible frontend arithmetic, or an unconstrained frontend output invalidates this argument. Pricing the link must include the extra frontend reduction and any new witness commitments. Claiming a saving requires showing which old check disappeared.
