# Certifying a 10-bit absmax row

The [projection equation](public-inference-equations.md) consumes integer codes and a scale. The following relation characterizes the codes for **exact arithmetic**. It also specifies where a proof of the node's floating-point computation needs more work.

For a nonempty integer row $z$ in common units, prove $-m\le z_i\le m$ for every coordinate and exhibit an index $j$ with $z_j=\pm m$. This binds the claimed maximum, including when several entries tie. If $m=0$, require every $X_i=0$ and scale $a=0$. Otherwise set $a=m/511$ in the same units and check

$$
r_i=1022 z_i - 2mX_i,\qquad
\begin{cases}
-m\le r_i < m & z_i\ge 0,\\
-m< r_i \le m & z_i<0.
\end{cases}
$$

For $z_i\ge0$, rearranging gives $2mX_i\le1022z_i+m<2m(X_i+1)$. Hence $X_i=\lfloor(1022z_i+m)/(2m)\rfloor$. Negating the input and output gives the negative case. This rounds half away from zero, and $|z_i|\le m$ implies $|X_i|\le511$. At a tie the residual has **opposite sign** to the input. For $z_i=1,m=2$, the target is $255.5$. Code $256$ gives $r_i=-2$, while $255$ gives $+2$.

A field implementation needs signed comparisons and a no-wrap bound. For example, constrain $0\le m\le B$, $|z_i|\le m$, $|X_i|\le511$ and the stated residual range independently. The absolute integer error in the residual equation is at most $2045B$, so a field of characteristic greater than $2045B$ suffices for that equality. The comparison gadgets need their own range checks.

## How much of RMSNorm cancels?

Write $u=R(g\odot h)$ for the rotated, gain-weighted row and $c=(\operatorname{mean}(h^2)+\epsilon)^{-1/2}>0$. With exact linear rotation, $z=cu$ and $m=c\max_i|u_i|$. Every residual and both bounds scale by $c$, preserving the codes. The scale $a$ still contains $c$, so the [dequantization](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L5991-L6018) and subsequent nonlinear operations still depend on it.

The [node's quantizer](../../hfhss/crates/bonsai-model/src/fast_lm_head.rs#L413-L466) computes the reciprocal and product separately in binary32. Already on the row $(41,82)$, the rounded product $41\cdot\mathrm{f32}(511/82)$ is $255.49998474121094$ in binary32. Rounding yields $255$ where the exact relation gives $256$.

The same discrepancy can arise when removing the RMS factor. Take 5,120 entries $h=(6,2,0,\ldots)$, unit gains, positive signs, block size 1,024 and $\epsilon=10^{-6}$. [RMSNorm](../../hfhss/crates/bonsai-model/src/trunk.rs#L266-L276) computes $c$ in binary64 and casts the weighted entries to binary32. The [Hadamard transform](../../hfhss/crates/bonsai-model/src/hadamard.rs#L76-L108) produces the sum and difference of those entries divided by 32, repeated across the first block. In both cases the difference coordinate is exactly half the maximum.

| Factor before rotation | Maximum | Product before integer rounding | Code |
|---|---:|---:|---:|
| $c$ | 2.8282461166381836 | 255.49998474121094 | 255 |
| $1$ | 0.25 | 255.5 | 256 |

For replay, a shortcut needs an enclosure of the actual rounded product contained in a single rounding cell, or a fallback that checks the casts directly. The emitted binary32 scale must also be bound independently.

[QuantizerRelation.lean](QuantizerRelation.lean) proves the cell and row equivalences over integers and cancellation of any common positive integer factor. Its floating-point examples are executable checks of these particular operations. Run from the workspace root with the pinned Lean toolchain.

```sh
(cd dreggference/lean && lean ../../docs/notes/QuantizerRelation.lean)
```
