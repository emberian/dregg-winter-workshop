# Choosing a checked HOL proof for one export

The zero-based export 201 of the seven articles below is the Fibonacci
theorem `∀ x, zeckendorf x = (encode (decode x) = x)`. All four
derivations pass the HOL checker relative to the same 135 imports.
The example additionally checks the winner's actual HolTheory root and
full sequent digest against the ordinary slice.

| Strategy | Steps | Arena nodes | Memos |
|---|---:|---:|---:|
| Ordinary | 14,778 | 29,808 | 54,731 |
| First | 13,656 | 29,808 | 54,716 |
| Short | 13,569 | 29,645 | 54,349 |
| Fused | 13,563 | 29,608 | 54,228 |

```sh
export DSIG_THREADS=2
base="$HOME/dev/opentheory/data/theories"
set --
for n in add mult factorial divides divides-gcd prime fibonacci; do
    set -- "$@" "$base/natural-$n-thm/natural-$n-thm.art"
done
cargo run --offline --locked -j2 -p panzk-zkvm --example hol_library -- --certificate-search 201 "$@"
cargo run --offline --locked -j2 -p panzk-zkvm --example hol_library -- --certificate-search-all "$@"
cargo test --offline --locked -j2 -p panzk-zkvm --example hol_library certificates::tests
```

The Rust producer checks all 221 exports separately in one replay. Its
own aggregate output is
`ordinary=[1082326,1968568,3581519]`,
`selected=[956008,1957734,3556406]`,
`winners=[2,73,60,86]` and `step_tier_drops=43`. Across those exports,
the chosen proofs use 956,008 steps, 1,957,734 nodes and 3,556,406 memos.
The ordinary totals were 1,082,326 / 1,968,568 / 3,581,519 and First
used 962,984 / 1,968,565 / 3,578,385. Each strategy uses the same
[compact finish](hol-kernel-sharing.md). The producer accepts a
replacement only when a count improves and none grows. Ordinary won twice,
First 73 times, Short 60 and Fused 86. It declined 12 tradeoffs.
43 winners dropped a power-of-two step capacity. No arena or memo
capacity dropped. These measurements cover checker inputs only. Receipt
sizes, prover time, SemVM costs and recursive verifier work remain unpriced.

First merges equal sequents only with identical sets of source import
slots. Short also seeks earlier proofs of a cheaper intermediate equality
for TRANS or EQMP and can replace closed, import-free self-equalities
with REFL. Expanded proof-tree size guides that local search. Fused
composes adjacent substitutions of the same kind using images already
present in the checked outer substitution. Inner bindings precede outer
bindings so that first-match lookup preserves shadowing. Each fusion
checks its own conclusion and ordered hypotheses.

A candidate must replay in the source arena before slicing. Rebuilding
tracks used import slots back to the ordinary slice and restores their
order, including equal declarations at distinct indices. The compact
result runs through the kernel again. Tests cover changed conclusions,
changed hypotheses, dropped dependencies, reordered imports and
substitution under duplicate bindings. This producer assumes the
example's local well-formed articles and an unmerged input slice.
Diagnostics expose proof structure and are for public fixtures only.
