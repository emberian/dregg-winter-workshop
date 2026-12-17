# Linking sealed HOL certificates by their public conclusions

The [example linker](../../panzk/crates/panzk-zkvm/examples/hol_linker.rs)
uses two separately produced certificates from [the repository](proof-repository.md).
It never loads their private proof DAGs. One proves the existence of a
prime at least 2026. The other proves the [ordered bundle](math-sharing.md)
for bounds 2026 through 2033. Index 7 projects the last consequence.
The output proves the ordered pair for 2026 and 2033.

The claims overlap intentionally. One could derive both from the bundle
alone. This tests composition from two producers, including replacement
of one realization. It does not establish the optimal plan for this goal.

## What gets checked

1. The consumer reconstructs the two public statements from the
   [pinned symbol table and root](../../panzk/crates/panzk-zkvm/examples/math_support/prime.rs).
   The article replay checks the names, type-variable strings and root.
   Each accepted parent must prove its exact closed statement in that
   theory, using a permitted Everyday80 envelope and no open imports.
2. The linker builds a small HOL theory with exactly two local assumptions.
   It compares both full sequent digests, including empty hypothesis lists,
   against the previously verified conclusions in order. The namespace
   is identical. Substituting a proof with the same goal but another
   approved theory would require a separate transport argument.
3. The public recipe applies [ordinary HOL rules](../../panzk/crates/panzk-zkvm/src/zkhol/bundle.rs)
   to the selector and does beta reduction. It pairs the resulting theorem
   with the first input. It checks the DAG and compares the result to a
   separately built expected goal. Alternatively a prover can put the
   derivation inside the existing HOL book. The verifier reconstructs the
   two-import theory and requested result without executing the recipe.
4. The new receipt is **conditional on the two local assumptions**.
   `verify_closed` disallows open bus imports but still depends on its
   supplied theory. The linker discharges the assumptions using the two
   checked parents. The new receipt by itself does not establish the result
   in the original library. The application must verify this composite
   check or have already validated the exact input interfaces.

## Cost on the public example

| Operation | Local observation |
|---|---:|
| Parent bytes consumed | 994,408 B |
| Both parent checks, fresh verification process | 39.35 ms |
| Rebuild the public two-import interface | 0.27 ms |
| Construct and check public derivation | 0.52–0.59 ms |
| Additional ZK proof generation including serialization | 1.895 s |
| New .zolean certificate | 498,216 B |
| Decode and verify the new certificate | 16.21 ms |
| All three certificates | 1,492,624 B |

Single local runs on arm64 macOS with two workers. The public route needs
the agreed recipe and slot, with no additional proof bytes. For this case
it is cheaper than a ZK link. Proving a link becomes interesting when
the link itself is private or expensive. Verifying either form still
requires the parent checks once per trusted cache. There is no proof
of those cryptographic verifications inside the child.

The projection used 166 primitive steps, 449 nodes and 172 memo rows.
All eight indices checked via the public recipe. The current expansion
uses quadratically many congruence steps in tuple width. A future
balanced product tree could make projections cheaper. The book still
performs full authentication of the listed interfaces.

A different producer's receipt for the same eight claims worked without
rebuilding the linked receipt. A request for index 6 failed and a second
copy of the single proof failed in the bundle position. In the repository
test one realization became unavailable and independent resolution picked
the other. The wrapper checks the inputs during resolution and again across
the process boundary. The table above measures the direct linker alone.

## Usage

From the workshop root, after the [repository build](proof-repository.md),
with P pointing to the saved receipts, choose a fresh output file.

```sh
export DSIG_THREADS=2
tool=target/debug/examples/hol_linker
a="$P/prime-2026.zolean"
b="$P/shared-eight.zolean"
"$tool" "$a" "$b" 7
"$tool" "$a" "$b" 7 --prove "$OUT"
"$tool" "$a" "$P/bundle-search.zolean" 7 --verify "$OUT"
# Resolve both public imports from a repository checkout, then link them.
repo=target/debug/examples/proof_repository
set -- $("$tool" --imports | awk '!seen[$1]++ {print $1}')
"$repo" "$WORK/restored" "$WORK/policy" resolve "$HEAD" "$1" "$WORK/in1"
"$repo" "$WORK/restored" "$WORK/policy" resolve "$HEAD" "$2" "$WORK/in2"
"$tool" "$WORK/in1" "$WORK/in2" 7 --verify "$OUT"
```

The two input interfaces and projection family are public fixtures.
`--imports` prints the logical input IDs and allowed admission keys.
A production linker would need caller-approved recipes, theory and
profile matching, a topological dependency check and a verifier cache
keyed by those interfaces. Mixing HOL and Lean needs a checked bridge
for the two meanings. The existing zkLean modus ponens route uses
prearranged export and import commitments. A hiding receipt cannot be
mined for internal lemmas the producer never exposed. Joint hiding across
linked proofs, adaptive choice and updates remains a separate obligation.
