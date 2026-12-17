# Bounded SemVM calls in a Sheetpan transition

[CallRelation](../../panzk/crates/panzk-zkvm/src/word_ivc/calls.rs)
lowers one invocation of a SemVM region to a flat WordSystem. Each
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
* In read-only mode (RetWord), every frame reads the same bounded, immutable Arena. The default claim
  quantifies over its contents. `bind_prefix` fixes an initial sequence
  of pairs in the key. A later invocation has fresh advice for any
  unbound cells.

`witness_read_only` runs the staged JIT in call order and returns every
word of `CallRelation::program()`, the cycle step whose state is the root
input `[entry, arg0, arg1, fuel]` and whose next state is the reply
`[entry, ret0, status, fuel_out]`; `Program::check` decides it natively. The witness traversal is bounded by
the tree even when the requested trip count is enormous. The key contains
the call equations independently of that traversal. Unsupported effects
including overwrites, hashes, field and integer products and table or static
lookups fail compilation, as do attached channels and a root requiring
carry inputs. There is no hiding guarantee.

## Public routes through freshly allocated records

`CallRelation::projected(program, tree, image, route)` registers a
successful activation. Each Arena effect is `Off`, `Read(i)` or `Alloc`
in execution order, visiting an expanded child before its caller resumes.
The verifier supplies the initial image and may accept an untrusted route.
The key pins masks and addresses. Each read gets its two words directly
from that image or from a prior allocation’s payload wires. Fresh records
align to their width with zero padding. No future allocation is readable.
`witness_on` only buffers the allocated suffix. Image cells outside the
projection can change without changing the claim.

[hol_call](../../panzk/crates/panzk-zkvm/examples/hol_call.rs) builds a
HOL substitution, checks the complete book natively and proves its
`hol_env_sort` activation separately. Every recursive child reads
`(previous key, bundle)` from a record just allocated by its parent.
Recomputing the terminal child with a different previous key leaves
both its local equations and the public reply unchanged. The projected
relation rejects that row. A duplicate sentinel fails even with a fresh
registration for the modified image.

With `--prove` the example registers a cycle at the call's input, proves
its leaf and one Step, and has a separately compiled registration decide
it at count one. (As an SSP1 one-step receipt it measured 524,200 bytes
over a 209-cell image.) The reply is the four-word activation record even for
an ArenaHashPtr book. It does not attest a settled root, authenticate
the originating library or prove the whole theorem. The access pattern
is public and there is no joint hiding claim.

## Executed books

| Lean artifact | Activation slots | Word count | WordAnd rows |
|---|---:|---:|---:|
| oblivious_branch_loop, countdown depth three | 6 | 122 | 183 |
| zkhol_semvm, projected HOL sort including two sentinels | 4 | 260 | 403 |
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

The focused tests live under `word_ivc::calls::tests`.
`recursive_call_receipt` registers a cycle at `[0, 101, 2, 50]`, proves
a leaf and one Step per call for two calls, and a fresh registration
accepts only the latest receipt at count two with the second reply as its
state; another count or another start is refused.

The success-constrained run spent fuel 50 → 45 → 42. As SSP1 receipts
(before the move to the cycle) the two calls measured 524,704 and 525,624
bytes. The dispatch book has
no heap. The fixed-heap control uses the outlined branch book with four
cells. These tests exercise distinct properties. Neither establishes
persistent writable memory across calls.
