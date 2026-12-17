# What an incorrect positive would imply

[Difference.lean](Difference.lean) checks the algebraic implication in
[bank binding](../../../docs/notes/solana-bank-binding.md). Run on hbox
from this directory using the workshop Lean toolchain and Rust crate.

```sh
SWARM_MEM_MAX=3G swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 Difference.lean
SWARM_MEM_MAX=3G swarm-build cargo test --locked -j2 --manifest-path ../../Cargo.toml --lib delta::tests::audit
```

Write W for the proposed delta, D for the actual one. Let P and N denote
the lists of present postimages and preimages in each. Treat each image
as the byte stream fed to BLAKE3 by [Image::vector](../../src/delta.rs), including
its key. The fixed LE64 prefix and fixed executable, owner and key suffix
leave exactly the account data between them. Zero lamports means absence.
Rent epoch is outside this encoding. Unique keys and rejection of unchanged
rows imply no duplicates on either side and no overlap between sides.
These consequences are the Lean hypotheses. Each side has at most as many
images as rows.

For a common parent and equal child vectors, `false_positive` takes any
x in W.P absent from D.P and produces a relation on at most 2m + 2n
distinct encodings, where m and n bound the submitted and actual tables
respectively. The proof uses

    c = (1[W.P] - 1[W.N]) - (1[D.P] - 1[D.N]).

Every coefficient lies in [-2,2], c(x) is positive, and the weighted sum
is zero modulo 65536 in all 1024 coordinates. The theorem gives a reduction
for a particular false observation. Security would require computational
hardness of finding the resulting relations under the actual input model.
A blanket assertion that no such relations exist would be false for an
unbounded encoding domain and finite output space.

The last example checks a limitation. Reversing a change can give all-even
coefficients. Dividing by two only preserves a zero sum modulo 32768.
The example uses a toy lattice map to show the algebraic possibility. It
makes no statement about finding such images for BLAKE3.

`roll_eq` checks that wrapping each signed addition is equivalent to one
final modular reduction. The Rust differential check compares the actual
per-term fold against the unwrapped integer sum for every retained Agave
edge and rebuilds the frozen hash. Hbox passed all six entries. Counts
below are rows / present old / present new.

| Entry | Counts |
|---|---|
| Fill and clock-boundary capture | 11 / 9 / 11 each |
| Credit | 9 / 9 / 9 |
| Rollback | 8 / 8 / 8 |
| Both expiry projections of one bank | 10 / 8 / 10 each |

This check reuses the existing decoder conventions. The Lean theorem
starts at encoded live lists and equality of vector endpoints. Binding
those endpoints to a certificate, account serialization, executable
refinement, hash security and deployment authority remain external.
An unchanged live account can be absent from both lists.
