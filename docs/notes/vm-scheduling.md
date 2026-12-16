# Scheduling the recursive verifier

The [word-only registration probe](../../panzk/crates/panzk-zkvm/examples/endpoint_census.rs)
now admits all 24 zkLean and 12 zkHOL regions in the checked-in Zolean
books. The [original census](proof-log.md) admitted 15 and 8, respectively.
Both regions of the ChaCha20 block book also fit. This result combines
[irregular wiring](../../dsig-v2/crates/dsig-sheetpan/src/circuit_vm.rs)
with [EvalVm scheduling](../../dsig-v2/crates/dsig-sheetpan/src/vm.rs).

Each probe registers a single region's word system with one lane of
application IO. It measures the cost of compiling the parent verifier.
Authenticating Arena reads, calls and other effects requires additional
constraints. Recheck the key after composing them.

## Where the space went

The following counts come from successful final schedules on 15 December
2026. Mul2 and Fma2 count scalar operations, two per lane. The other
columns count lanes. All examples used 206 of 224 constants and 83 of
279 assertion slots.

| Word-only registration | Mul2 | Dot2 | Dot2Pair | EqStep | Xor7 | Fma2 |
|---|---:|---:|---:|---:|---:|---:|
| Capacity | 17,354 | 4,864 | 1,536 | 384 | 640 | 5,068 |
| merkle_open | 14,538 | 4,273 | 1,333 | 289 | 640 | 2,263 |
| hol_memo | 16,883 | 4,863 | 1,393 | 287 | 640 | 4,689 |
| hol_step | 16,434 | 4,863 | 1,383 | 287 | 640 | 4,224 |
| check_bind_iota | 17,014 | 4,862 | 1,374 | 287 | 640 | 4,764 |
| chacha_block | 15,658 | 4,863 | 1,408 | 287 | 640 | 4,094 |

Even the small merkle_open already filled Xor7 before this change.
It used 14,822 Mul2 and 2,905 Fma2 operations. The new schedule frees
284 and 642 operations there. A full Xor7 or Dot2 bank need not prevent
registration. A long dot that spills to scalar instructions can consume
the remaining Fma2 capacity quickly.

## Why the rewrites preserve the equations

* A split produces `p*r` and `p*(1+r)` over a binary field. Both selectors
  become available together, even when the odd child is requested first.
  Their sum is `p`. Repeating this reduction collapses complete subtrees
  and duplicate terms cancel. The selector values can be arbitrary field
  elements.
* One Xor7 operation replaces seven live terms with one. A short tail
  joins the next reduction so only the last lane needs padding.
* Dot2 accumulates across every lane of a bank. With incoming prefix
  `s`, an odd dot puts `s*1` in the unused final product. The running
  result becomes `s + dot + s = dot`. The prefix is the slot **before
  the dot starts**. An even dot in a nonempty bank still needs an XOR.
* A standalone Dot2Pair can express `a*b + c*1`. EqStep can express
  `a*b` or `a*(1+b)` by setting its accumulator to one and choosing
  equality factors `1+a+1` and either `1+b+1` or `1+b+0`. The scheduler
  remembers the scalar expression across bank exhaustion.

Slot ranges, mirror links and row equations stay fixed. The instruction
and query addresses can change, so regenerate the verifier key for the
new schedule. An unsatisfied allocation still rejects the entire attempt.

## Rechecking

Use the [census procedure](proof-log.md) and inspect the `word_key`
column for `zolean/zklean_semvm.sembook`, `zolean/zkhol_semvm.sembook`
and `sem_vm/chacha20_block.sembook`. In dsig-sheetpan,
`selector_siblings_share_one_split_in_either_order` exercises selector
reuse and `odd_dot_and_spills_match_direct_field_arithmetic` runs a
small program with no Mul2, Fma2 or Xor7 capacity. The two wiring tests
in `circuit_vm` compare terminal queries with direct evaluation.
