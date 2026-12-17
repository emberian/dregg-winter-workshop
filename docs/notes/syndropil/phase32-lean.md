# Signed recovery from a 32-bit private phase

[Phase32.lean](../../../hfhss/lean/Hfhss/Phase32.lean) proves the arithmetic of
[the window decoder](../../../hfhss/crates/dark-pouw/src/stream_reinspire/phase32.rs).
The packed word stays on the buyer. The reply and verification equations still
use the full modulus. See [window storage](window-next.md) for the memory budget.

## Contract

For one column, `recoverColumn` proves that the signed 64-bit output equals
the integer dot product `m = ∑ xᵢwᵢ`. It requires

* a canonical private phase `a` and checked reply `y`, both in `[0,q)`,
  where `q = 288230373735792641`
* the honest equation `y + a ≡ 2²⁶m + e (mod q)`
* input and column bounds `|xᵢ| ≤ B`, `∑ |wᵢ| ≤ L`, and
  `B L ≤ 697866057`, for example `511 × 1365687`
* realized integer noise `|e| < 20971516`.

`recoverWord` takes the bound on `|m|` directly. `packWord_eq` and
`decodeWord_eq` connect the machine operations to integer arithmetic,
including widening the packed word before multiplication and shifting a
signed value after adding the half tick. `recover` also proves agreement
with the full-width finalizer. The Rust implementation and the Lean word
functions are separate implementations.

## Why the wrap count can stay hidden

Write `q = 3C + 2` and `S = 3 × 2²³`. The encoder stores
`h = floor(((a mod C) + S/2) / S)`. Its largest value is 3,817,748,676.
Canonical representatives force `y + a = 2²⁶m + e + tq` with `t ∈ {0,1,2}`.
Reducing the reconstructed sum `y + hS` modulo C leaves error

```text
e + 2t + (hS − (a mod C)).
```

The last term lies in `(−S/2, S/2]`. Even if all errors reinforce, the
total stays strictly below half a decoding tick in magnitude. The message
bound leaves enough room to center the result modulo C. No rounding
independence is needed.

The kernel checks all three wraps and two sharp boundary failures.

| Case | Phase a | Reply y | Full result | Packed result |
|---|---:|---:|---:|---:|
| Two wraps, noise 20,971,515 | 288230373734394538 | 288230373691053395 | −1 | −1 |
| Same phase, noise 20,971,516 | 288230373734394538 | 288230373691053396 | −1 | 0 |
| First integer above the decoder capacity, noise 0 | 0 | 48038395645001728 | 715827877 | −715827876 |

`recover_up_to_capacity` proves recovery through `|m| ≤ 715827876`.
The narrower 697,866,057 admission limit comes from the deployed column budget.

## Scope and reproduction

`eligible_norm` checks the integer inequality in the CBD(512) tail test
for column squared norm at most `17408 × 128²`. The probability model,
lifetime accounting, authenticated bounds, and correctness of the reply
remain separate obligations. In particular, a noise certificate does not
deterministically bound each sample.

```sh
cd hfhss/lean
LEAN_NUM_THREADS=2 lake build Hfhss.Phase32
```
