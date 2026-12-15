# Absolute bank ordinals from the registered SemVM plan

[SemVmProgram::zk_query_ordinals](../../panzk/crates/panzk-zkvm/src/sem_vm/ordinals.rs)
takes the statement and public trace shape for a registered book.
It validates the shape, builds the standard hiding layout, and visits
the verifier's coprocessors in transcript order without proof messages.
Each run gets half-open ranges of slots, lifted claims, and sparse queries.
The end of the last query range is the proposed exponent for ClaimBatch.

The [bank power experiment](guest-bank-power.md) showed that a family
and a block length can describe several different runs. The registered
plan supplies the missing dimensions. For example, with h hosts and t
target parts, a standard pointer link lifts t + 2h claims and checks
each of them, the index, both share sums and h rows. A channel with n
active ports and maximum active depth d has 2n port checks, a product
balance when n is positive, d layer checks and a padded-leaf check when
d is positive. The empty channel's public balance contributes zero.
Every run then adds two queries per product for the seal.

The Rust checker `check_bank_scales` consumes those ranges and one
coefficient per logical bank slot. For a run with p products and query
range ending at e, product j has isolated α and cross coefficients
λ^(e−2p+2j) and λ^(e−2p+2j+1). The final ClaimBatch c₀ coefficient is
λ^q. The checker starts at one and advances by multiplication, including
when λ is zero. It skips product wires that can have other contributions.

## Differential against the combined counter

Each input was an independently reopened DRGFP002 receipt under the
14,785,885-byte combined registration. The test checks the chain
statement and receipt, then replays the actual hidden verifier. Every
run agreed on its claims and surviving query range. The folded bank
agreed at every α, cross and final c₀ slot.

| Output step | Width | Runs | Slots before batch | Claims | q |
|---|---:|---:|---:|---:|---:|
| 1 | 28 | 57 | 16,096 | 253 | 1,361 |
| 2 | 31 | 75 | 28,098 | 415 | 2,497 |
| 3 | 32 | 76 | 29,230 | 430 | 2,581 |
| 4 | 32 | 76 | 29,271 | 430 | 2,581 |
| 5 | 32 | 76 | 29,271 | 430 | 2,581 |

Multiplying the final channel α and cross and every batch slot by λ
preserved both relative equations and failed the absolute check.
A separate proof-free q20 test covers the 49-query leaf, malformed
trace shape, incorrect bank size, and λ = 0.

To repeat with the [combined runner](fp-pcs.md), set D to the emitted
book directory, RUN to its receipt directory and TEST_BINARY to the
panzk-zkvm library test executable.

```sh
export DSIG_THREADS=2
"$TEST_BINARY" leaf_ordinals_without_proof --test-threads=1
for n in 1 2 3 4 5; do
  DWW_FP_PCS_INLINE="$D" DWW_FP_PCS_RECEIPT="$RUN/receipt$n" \
  DWW_FP_PCS_STEPS="$n" "$TEST_BINARY" --ignored predecessor_query_ordinals \
    --nocapture --test-threads=1 || exit 1
done
```

## Trust boundary

The structural recipe assumes the remaining checks stay hidden. A
challenge-dependent cancellation can leave a public zero that the
recorder omits. A registration using this recipe must check its predicted
schedule against the hidden equations or reject mismatches. The tests
establish agreement on the listed receipts. They give no universal
non-cancellation guarantee.

This Rust helper does not alter the [guest](../../panzk/lean/PanZk/Zkvm/FpBankPower.lean).
For guest use, derive the runs from the bound trace shape and registered
book or check those inputs against a verifier-owned schedule. Bind the
run descriptors, cumulative ranges, packed bank and λ to that same
transcript. Accepting an advice exponent alone would lose the absolute
check. Shared coefficients, residual values and the rest of the hidden
relation still need independent verification.

## Recompilation changes the schedule

On the [positional registration](guest-routes.md) the identical checker
derived and confirmed the following ranges against four fresh, cold-checked
outputs. Each input matched every run and rejected the coordinated change.
The first two widths matched the previous registration but all four
exponents changed. Caching a schedule by width alone is unsound.

| Output step | Width | Runs | Slots before batch | Claims | q |
|---|---:|---:|---:|---:|---:|
| 1 | 28 | 52 | 15,845 | 258 | 1,315 |
| 2 | 31 | 68 | 27,558 | 429 | 2,403 |
| 3 | 32 | 69 | 28,788 | 447 | 2,496 |
| 4 | 32 | 69 | 28,807 | 447 | 2,496 |

The [fixed registration experiment](registered-ordinals.md) now checks
the absolute terminal scale in standalone Lean-emitted guest execution
for four specific schedules. General shape derivation in the recursive
book remains open.
