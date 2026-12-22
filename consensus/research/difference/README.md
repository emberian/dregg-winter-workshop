# What an incorrect positive would imply

[Difference.lean](../../../panzk/lean/Solana/Difference.lean) checks the algebraic implication in
[bank binding](../../../docs/notes/solana-bank-binding.md). It is the
module `Solana.Difference` of `panzk/lean`, which the bank gate's Projection.lean and the bank research's
Fragment.lean import. Run on hbox, the first from `panzk/lean`, the second from this directory.

```sh
SWARM_MEM_MAX=3G swarm-build lake build Solana.Difference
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

## From a bound bank to a settlement read

[Bank.lean](../../../panzk/lean/Solana/Bank.lean)
uses the stronger `extraction` theorem. The relation uses exactly the two
input lists, in either orientation, with sides reversed for preimages.
Membership in both directions plus key ordering recovers both *entire*
lists. This includes missing rows and the old side of a later credit.

`Bank.receive_sound` composes the executable Votor and bank receivers.
For complete actual net changes opening the accepted ordinary bank,
it returns a real observation or a pair-specific bank hash failure or
bounded lattice relation. The observation exposes the precise 197 bytes,
loader and code checks, account lookup and branch conditions.
`exclusive` proves equality of returned records and kinds for the same
actual changes, tier and terms, even across different party requests.
`creation_ne_credit` separates the two modes at a common timestamp.

The formal input is a decoded list of live image bytes per side. The
cryptographic functions are parameters. Production use would require
authenticated Votor enrollment, correct signature and footer checks,
valid execution, complete actual net changes, binding hashes, an
independently approved deployment and funded terms, and refinement
of Rust decoding to these lists. The theorem gives neither probability
estimates nor payout authority. The genesis-only loader check is for
the local credit profile. Real code history outside that profile needs
independent evidence.
