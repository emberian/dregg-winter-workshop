# Bounded SemVM calls in a Sheetpan transition

[CallRelation](../../panzk/crates/panzk-zkvm/src/word_ivc/calls.rs)
lowers one invocation of a RetWord book to a flat WordSystem. Each
potential activation has its own copy of the emitted region equations.
Sheetpan can verify this relation inside its recursive step. The verifier
chooses the program, call tree and Arena size before constructing the key.

## What a verifier checks

The four inputs are `[entry, arg0, arg1, fuel_in]`. The four outputs are
`[entry, ret0, status, fuel_out]`. A successor under the same key takes
the previous return and status as arguments and spends the remaining fuel.
The default relation also describes traps and fuel exhaustion.
Checking the last status alone can miss an earlier failure. Register
`require_success()` to constrain the root invocation to status zero on
**every** recursive step. This leaves internal exception handling to the
program. `CallRelation::fixed(program, tree, cells)` adds this condition
and pins every initial cell. It rejects changes even to an unread suffix.

Each `CallTree` node lists exactly one child slot per call in program
order. A missing child forces that call off. A supplied child can be
enabled or skipped by the program. This lets one key check either
branch and variable trip counts up to a fixed bound. An enabled call that
runs past the bound has no satisfying row.

* The root is enabled. Each call mask equals its one-bit rotation, so it
  is zero or all ones. It enables precisely its child, and a disabled
  parent cannot issue a call.
* An enabled port must name the statically selected child's actual region.
  It supplies both arguments, incoming fuel and all carried inputs.
  Ret0, status and remaining fuel flow back through that same port.
  A disabled call returns zero, zero status and unchanged fuel.
* Distinct slots consume distinct child rows. Adjacency requires a
  same-region child and at most one enabled adjacent call per parent.
  A row-zero target must have a single possible chain head. Readers of
  other activations by physical position are unsupported.
* Every frame reads the same bounded, immutable Arena. The default claim
  quantifies over its contents. `bind_prefix` fixes an initial sequence
  of pairs in the key. A later invocation has fresh advice for any
  unbound cells.

`witness_read_only` runs the staged JIT in call order and returns an
unpadded assignment. Resize it to `transition.lane_words()` before
`check_block` or `append_receipt`. The witness traversal is bounded by
the tree even when the requested trip count is enormous. The key contains
the call equations independently of that traversal. Unsupported effects
including writes, hashes, field and integer products and table or static
lookups fail compilation, as do attached channels and a root requiring
carry inputs. There is no hiding guarantee.

## Executed books

| Lean artifact | Activation slots | Word count | WordAnd rows |
|---|---:|---:|---:|
| oblivious_branch_loop, countdown depth three | 6 | 122 | 183 |
| branch_outlined, four shared cells | 7 | 283 | 494 |
| eqsat_cert, four fixed terms and one proof cell | 3 | 332 | 523 |

These are logical sizes before padding. The tests compare each public
reply to `SemVmProgram::execute`, register the recursive key, check a
block and reject a changed return. The dispatch test injects 999 as a
branch reply and runs the whole countdown on that reply. Every individual
region still satisfies its equations. The combined relation refuses the
result. Swapped countdown activations, changed remaining fuel, changed
status and a mismatched carried accumulator also fail.

The [equality saturation checker](../../panzk/lean/PanZk/Zkvm/EqSatAndCfgBooks.lean)
checks four curried term cells and dispatches to region 19 for the
one-step rewrite `x & x = x`. Substituting XOR traps. Changing only the
variable name preserves success and the public numeric term indices.
The key with a fixed term prefix rejects even a newly computed assignment
for that renamed variable. Only the proof cell remains advice.

The focused tests live under `word_ivc::calls::tests`. The ignored
`recursive_call_receipt` test produces two receipts for the dispatch
book, drops the predecessor bytes, rebuilds the key, checks the second
receipt alone and rejects changes to each expected output word.

The success-constrained run spent fuel 50 → 45 → 42. The two separate
SSP1 receipts measured 524,704 and 525,624 bytes. The dispatch book has
no heap. The fixed-heap control uses the outlined branch book with four
cells. These tests exercise distinct properties. Neither establishes
persistent writable memory across calls.
