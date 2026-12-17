# Authenticating the outer opening of a payment tree

16 December 2026. The [SFJ1 tree wrap](forest-wrap.md) still left two
PCS decisions with its receiver. SFO1 compiles the **outer** 26-bit
Classical128 opening into an authenticated Slab proof. The receiver
keeps the original 48-byte outer commitment root and the new proof.
The old outer opening's fibers, sumcheck, Merkle paths and final
coefficients leave the handoff.

The [compiler](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/forest_cycle.rs)
uses the actual SFJ1 forest keys and graph statement. It replays the
outer GKR and unified arguments to derive the aligned PCS state and
single claim. The [authenticated PCS circuit](../../dsig-v2/crates/dsig-sheetpan/src/transition/wrap/authenticated.rs)
constrains the leaf sponges, every Merkle path, fold arithmetic,
selectors, final codeword and transcript for the `[5,3,3]` schedule
with 88 draws. Its public boundary pins that state, claim and root.
The receiver verifies the new proof and then the retained original
inner PCS at the state and claim already bound by SFJ1.

| Complete wire measurement | Two leaves | Three leaves |
| --- | ---: | ---: |
| Source SFJ1 | 607,296 B | 661,920 B |
| Outer opening removed | 204,408 B | 202,104 B |
| Final SFO1 | **680,656 B** | **738,176 B** |
| Issue after registration | 3.27 s | 3.40 s |
| Cold decision after registration | 240 ms | 382 ms |

The remaining native receipt sections are concrete. GKR proof bodies
are 48,816 and 49,776 bytes, unified argument bodies are 6,504 and
7,344 bytes, and the retained inner PCS openings are 307,584 and
343,384 bytes. The receiver still reconstructs the registered query
responses at 124 extension coordinates per view. The forest circuit
has 11,114 and 12,455 active extension rows, with 1,551 and 2,082
duplex calls. The cold decision times above include all these native
checks and the new SFO1 proof. They do not isolate a component timing.

Both receivers used independent processes with their own checkpoint
image and pin. A changed, re-encoded stage-two Merkle sibling kept the
SFJ1 prefix and opening codec valid. The issuer produced complete
SFO1 candidates of 681,008 and 737,728 bytes. Both cold receivers
rejected them at the authenticated argument's inner final equation.
The original 27- and 29-bit schedules and the new 26-bit coset and
leaf-hash differentials are scoped Rust controls.

SFO1 is a reusable **outer opening component**, with an API that
accepts the state, claim and opening under an explicit registered PCS
plan. It is still a terminal tree receipt. Native forest GKR and
unified replay, receiver-derived per-view public query responses and
the original inner PCS decision remain. A recurring binary tree Step
must constrain those remaining verifiers and replace growing query
coordinates with a fixed carried obligation. This result does not
establish a fixed-size tree proof or joint hiding. The receipts are
transparent and rely on the registered component soundness and
Fiat–Shamir assumptions.

The retained inner PCS has a different plan. Two leaves use a 28-bit
Classical128 table with `[6,3,3]`, final width 10 and 116 draws. Its
leaf and path work already needs 6,728 Keccak instances. Together with
roughly 3,100 reserved transcript calls this exceeds the current 8,192
instance tree. Three leaves use a 29-bit, four-stage `[6,3,3,2]` plan
with 117 draws. Moving these openings inside a proof requires a larger
or shared tree allocation and a four-stage route and selector.

For a local reproduction, issue SFJ1 with `folded_journal --project
--leaves N wrap-tree`. Give a fresh directory only `wrapped`, the
checkpoint `image` and trusted `pin`, then run `outer-tree`. A third
directory with `outer`, `image` and `pin` runs `outer-check`. Replace
`outer-tree` with `outer-false` and `outer-check` with `outer-refuse`
for the canonical false sibling control. Use N = 2 and 3.
