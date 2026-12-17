# Wrapping an ordered payment tree

16 December 2026 · [Tree construction](recursive-trees.md) · [Runner](../../scripts/check-payment-tree)

A holder of an SFT2 parent can replace its SFF1 arithmetic with one
Slab proof. The new body is SFJ1. The four-payment checkpoint image
and trusted pin stay with the receiver. The issuer needs the parent
receipt and the registered payment request. A separate receiver checks
the result with no access to SFF1, the child receipts or the leaf records.

The later [SFO1 authenticated opening](forest-cycle.md) replaces this
wrap's native outer PCS decision with a proof and removes the original
outer opening bytes. Its forest prefix and inner opening remain native.

## The proved computation

[The compiler](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_hash.rs)
starts the same duplex at zero and absorbs the PCS and layout descriptors,
the registered statement, the original commitment and run index zero.
One packed Keccak GKR proof covers the padded forest. Each live view
has a tuple lookup, a ragged outer sumcheck and five FFT layers. The
[local equations](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_local.rs)
consume **two** prior claims per view. Consequently the first ordinary
region starts at the square of the inner mixer. The unary verifier's
fourth power would give the wrong statement.

Only after the last local prefix does the circuit absorb the two shared
Keccak claims. It lifts each claim by inserting I/O and registered segment
bits **before** the high view coordinates. The [joint reduction](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_input.rs)
weights the first view by one and the rest by fresh independent draws.
A little-endian pair fold evaluates the view selector with zero weights
for missing siblings. Both Keccak equalities extend through every view
bit, including padding. One quadratic chain binds one evaluation of the
original committed table. The recursive Slab proves the new duplex
permutations as well as these equations.

The [receiver](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_wrap.rs)
constructs the circuit using a canonical zero assignment sized by its
own keys and arity. It fills the public interface using the transmitted
coordinates, **computes both response scalars itself** for every view,
and binds all of them in the proof. Every word of the aligned 25-word
duplex state, the original commitment, the opening point and its value
are bound too. The verifier resumes the retained PCS at precisely that
state and claim. There is no source-proof acceptance flag.

## Complete receipts

The same receipts as the tree experiment span payments 4–20 and 4–28.
Both include an extra evidence edge to the first leaf. Byte counts below
include every transported section. Times are one local two-thread replay
using warm dependencies and optimization level 1. Setup is separate.

| Measurement | Two leaves | Three leaves |
|---|---:|---:|
| Original SFT2 bytes | 429,632 | 500,992 |
| Original arithmetic and framing removed | 93,400 | 114,640 |
| Retained SFT2 header and earlier query coordinates | 28,648 | 42,968 |
| SFJ1 tag, complete terminal claim and duplex state | 1,368 | 1,408 |
| New query coordinates including counts | 9,936 | 14,904 |
| Four section lengths | 32 | 32 |
| Retained original PCS opening | 307,584 | 343,384 |
| Outer tape GKR | 48,816 | 49,776 |
| Outer unified argument | 6,504 | 7,344 |
| Outer PCS opening | 204,408 | 202,104 |
| **Whole wrapped receipt** | **607,296** | **661,920** |
| Net additional bytes | 177,664 | 160,928 |
| Recursive table address bits | 26 | 26 |
| Active extension row instances | 11,114 | 12,455 |
| Duplex permutation calls | 1,551 | 2,082 |
| Issuance after registration | 995 ms | 1,306 ms |
| Fresh receiver registration | 255 ms | 373 ms |
| Decision after registration | 165 ms | 248 ms |

This wrap increases total bytes. The two PCS openings alone account for
511,992 and 545,488 bytes respectively. Earlier query coordinates still
grow with depth. The new per-view coordinates cost 124 extension fields
each in these profiles. The receiver also checks tree topology, derives
each registered state and accumulated public query, evaluates the new
registered linear queries and verifies the outer Slab and retained PCS.
The outer verifier currently allocates a dummy assignment to recover
its circuit. Caching key-dependent registration can reduce this work.

This is one reusable arithmetic wrap. Repeating it at constant size
would require closing the growing query interface and the remaining
opening obligations. The local construction retains the source
Classical128 controls. Its soundness depends on the underlying arguments,
binding and Fiat–Shamir assumptions, and on matching the compiled
relation to the native one. No joint hiding guarantee follows. Root,
endpoint, tape state and query coordinates are public. Any proposed
masking analysis must cover the complete correlated view of all releases,
including the original opening and both the parent and its wrap.

## Reproduction and negative controls

Use a compiled folded_journal binary. The first command also issues the
leaves. The second reuses a previous tree directory of the selected width.

```sh
scripts/check-payment-tree "$binary" --leaves 2 --wrap
scripts/check-payment-tree "$binary" --leaves 3 --wrap-only "$tree_directory"
```

The standalone checker refused changes to earlier coordinates, tag,
opening point, view selector, value, duplex rate, duplex capacity, query,
last proof word, length, trailing data, transport and graph topology.
The runner also changes the first shared Keccak output in the **source**
and proves the whole modified computation afresh. Both resulting packets
(607,832 and 666,200 bytes) were refused at the outer unified final
equation, before either PCS decision. The altered candidates retained
valid framing and the issuer had no native source verification gate.
