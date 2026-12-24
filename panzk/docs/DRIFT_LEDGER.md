# Rust / Lean drift ledger

Decisions on the drifts listed in [`ZKVM_INVENTORY.md`](ZKVM_INVENTORY.md) section 4. For each:
both sides with file and line (at the commit that fixed it), the decision, why, the fix, and the
evidence.

Decision codes:
* **(a)** Rust is right; Lean changes and its theorems are re-proved.
* **(b)** Lean is right; Rust changes.
* **(c)** Both are wrong; the correct behaviour is a third one, and both change to it.
* **(d)** The two are meant to differ (different roles); the difference is made explicit on both
  sides and related by a test or theorem.

Lean was checked on bb2 (`/tmp/dww-shared`, Lean v4.36.0, `swarm-build lake build`) with the
changed modules and every module that imports them. Two of those importers,
`PanZk.Bushel.SurfaceSyntax` and `PanZk.Bushel.VatProofs.CommonsMindSimulation`, fail at `HEAD`
with or without these changes (checked by building them against the `HEAD` versions of the four
changed files, 2026-12-10); `CommonsMindSimulation.lean` has uncommitted edits by another lane. Rust tests are run by name
(`cargo test -p <crate> --lib <name>`). "Mutation-checked" means the test was run with the old
behaviour restored and failed.

## Summary

| id | drift | decision | status |
|---|---|---|---|
| B-1 | slot grant may wrap past `2^64` | (b) | fixed, `962c509c` |
| B-4 | Rust refuses attenuation from a wrapping parent, Lean has no such condition | (d) | follows from B-1 |
| S-1 | fork-choice tie-break byte order | (b) | fixed, `8556e85c` |
| S-2 | empty mortal batch / ring order | (c) | fixed, `8556e85c` |
| C-1 | CommonsMind `temperature = 0` | (a) | fixed, `8a0515f4` |
| B-2 | peer exit: Lean owner-only, Rust admits the owner's delegates | (a) | fixed |
| V1-11, S-9 | stale crate name / snapshot magic in docs | doc | fixed |
| V1-10 | `ProgramBundle` doc cites a tooth that does not exist | tooth written | fixed |
| V2-8 | `sem_vm` arena not write-once, not bound to `pre_root` | (c) | option B implemented and proved: the root-bound entry (`SVE3`); books under the pinned `SVE1` entries still say nothing about `pre_root` |
| V2-6 | `hUniqueId` not discharged | superseded | by the exec pointer link, `dsig-v2/notes/pointer-link.md` section 5 |

## B-1: slot authority skips `no_wrap` — (b) Rust changes

**Lean.** A call context exists only for a grant whose slice ends within a word:
`AuthCtx.no_wrap : grant.sliceHi < 2 ^ 64` (`panzk/lean/PanZk/Bushel/Authmesh.lean:566`), and
`CapSys.slotCtx` takes it as a hypothesis `hnw` (`panzk/lean/PanZk/Bushel/CapGraph.lean`,
`slotCtx`). `AuthCtx.sliceEnd_toNat` uses it to say the word the tab circuit receives is the real
end of the slice.

**Rust.** `CallAuthority::Slot` took the slot's grant as it was
(`panzk/crates/panzk-zkvm/src/bushel_host.rs`, `authenticate_at_era_with_zkml`), `CapTable::genesis`
installed any holder-matching grant, the snapshot decoder (`bushel_host/snapshot.rs`) likewise, and
`AuthCtx::slice_end` computes `offset.wrapping_add(cap)`, documented as "the host builds no context
from one that does not [fit]", which was false for slots. A genesis grant with
`offset = 2^64 - 100, cap = 200` handed the Lean tab circuit `ceil = 100`.

**Why Lean is right.** The other two authority modes already meet the Lean condition: a chain's
last grant attenuates the root's own grant (`walk_chain`), and a folded grant is checked to
(`grant.attenuates(&AuthGrant::own(root))`). A slot grant is the only door without it, and the
tab circuit's `ceil` word is meaningful only when it does not wrap.

**Fix.** The property is a capability-system invariant, so it is enforced where grants enter the
table and checked where a context is built:
* `CapTable::genesis` and the snapshot decoder refuse a grant whose `slice_end()` is `None`.
  Turns cannot make one: `mint` puts the actor's own grant, `delegate` an attenuation.
* `authenticate_at_era_with_zkml`'s `Slot` arm requires `cap.grant.attenuates(&AuthGrant::own(root))`
  (`AuthFailure::NotAnAttenuation`), the same test the folded mode makes.
* Lean: `CapSys.SlicesFit`, `step_slicesFit`, `run_slicesFit` (a system whose slots fit keeps them
  fitting through any turns) and `invokeViaSlot_sliceHi_lt` (a slot invocation's grant discharges
  `slotCtx`'s `hnw`), axioms checked with `#assert_std_axioms`.

**Evidence.** `bushel_host::tests::a_slot_grant_whose_slice_wraps_makes_no_call_context`:
genesis refuses the wrapping grant and accepts a fitting one at `2^64 - 200`; a table with a
wrapping grant forced in refuses the call with `NotAnAttenuation` and leaves the escrow at 0; the
snapshot of such a host does not load while the same snapshot with a fitting grant does.
Mutation-checked three ways: without the `Slot` check the call reaches the tab and is refused as
`Tab(BudgetExceeded)`; without the genesis check `genesis` accepts; without the decoder check the
snapshot loads.

## B-4: attenuation from a wrapping parent — (d)

Rust `AuthGrant::attenuates` refuses when either slice does not fit a word; Lean `Attenuates`
(`Authmesh.lean:172-179`) compares `sliceHi` over `Nat` and has no such condition. With B-1
every grant Rust can hold fits (chains start from `own`, which ends at `2^64 - 1`; slots satisfy
`SlicesFit`), so the extra Rust condition is never the deciding one: Rust is a word-level
implementation of a `Nat` relation on the domain where the two agree. No change.

## S-1: fork-choice tie-break byte order — (b) Rust changes

**Lean.** `DpwtForkChoice.prefersChain` breaks a `cumWork` tie by
`cand.tipHash.toNat < cur.tipHash.toNat` (`panzk/lean/PanZk/Layerless/DpwtForkChoice.lean`),
`Digest50 = BitVec 400` read as an unsigned little-endian integer (`dsig-v2/lean/Dsig/Digest50.lean`,
byte 49 most significant), the convention `cmp_digest50` implements in Rust.

**Rust.** `layerless_spine::prefers_fork` compared `candidate_tip < current_tip` on `[u8; 50]`, byte
0 first, i.e. big-endian; `dark_pouw::chain::prefers_chain` did the same on its 32-byte tip hash.
Two nodes, one implementing each rule, pick different tips at equal work: a consensus split.

**Why Lean is right.** Either order is a valid tie-break, but the repository has one integer
reading of a digest (`Dsig.Digest50`, `cmp_digest50`, the sorted-gap NFT order) and the Lean rule
is the one the fork-choice theorems are about. Changing Lean would introduce a second reading.

**Fix.** `prefers_fork` compares with `cmp_digest50`; `dark_pouw::chain::prefers_chain` compares
`tip_hash.iter().rev()` lexicographically (the little-endian integer order on equal-length
arrays). Lean: `prefersChain_tie_is_little_endian`, a vector: at equal state the tip `01 00 .. 00`
(integer 1) beats `00 .. 00 01` (integer `2^392`) and not the other way, proved by kernel
evaluation of `Digest50.ofLeBytes`; the `prefersChain` doc names the order.

**Evidence.** `layerless_spine::tests::fork_choice_ties_break_on_the_little_endian_digest` uses
the same two byte strings as the Lean vector; `dark_pouw::chain::dpwt_consensus_tests::
fork_choice_ties_break_on_the_little_endian_tip_hash` the 32-byte analogue. Both mutation-checked
(byte comparison restored: both fail). `layerless_spine_dual_host_asert_fork_choice_rejects_
longer_timestamp_jump_fork` passes; it had been failing at `HEAD` with `DpwtRejected(SigmaMismatch)`
because its blocks were mined without the content binding `apply_block` checks since
`spine_block_content_commitment` landed, then `InvalidTimestamp` because it passed the clock only
in `now_ms`, which the host ignores (`F11-POW-F3`); it now mines content-bound checkpoints and
applies with `apply_checkpoint_block_at`.

**Not changed (d).** The tie key: Lean's `ChainTip.tipHash` is the checkpoint's `blockTip` field,
which the model leaves free; Rust computes it as `tip_digest_from(dpwt_block_hash, post_state)`.
The Lean theorems hold for any tip digest, so Rust's is one instance. Binding `blockTip` to a hash
of the post-state in `dpwtSpineStep` would make the model say which digest; that is a separate
strengthening, not a disagreement.

## S-2: empty mortal batches and ring order — (c) both change

**Lean (before).** `mortalBatchOk` accepted a batch for a bucket with no nullifiers when
`postNftRoot = preRoot`, and `applyMortalBatches` then upserted `⟨exp, preRoot, preNext⟩`, creating
a genesis bucket for an untouched expiry (`SpineTransition.lean`, `mortalBatchOk`,
`applyMortalBatches`). `MortalRingCommit.upsert` appended new buckets at the end of the list.

**Rust (before).** `apply_block` accepted an untouched bucket's batch only as
`NftBatchProof::Empty` and ignored it (`layerless_spine.rs`, after the mortal loop), so no bucket
was created; the ring commitment lists buckets in ascending expiry order (it is built from a
`BTreeMap`, and `MortalRingCommit::upsert` sorts). Same block, different ring, different tip.

**Why a third behaviour.** Neither empty-batch rule is useful. Lean's grows the ring with buckets
no turn uses; Rust's lets one block have many encodings (any set of `Empty` batches in the window)
that all mean the same thing. The honest producer
(`LayerlessSpineHost::prepare_block_nullifier_proofs`) never emits a batch for an untouched bucket.
So a block carries a batch for exactly the buckets its turns touch, on both sides. For the order,
Rust's ascending order is the one the digest hashes; Lean's append order depended on batch order.

**Fix.** Lean: `mortalBatchOk` refuses a batch whose bucket has no nullifiers
(`mortalBatchOk_touches`); `upsert` inserts by ascending expiry (`insertByEra`), and
`spineStep_mortalRing_ascending` proves every accepted step keeps the ring strictly ascending
(with `insertByEra_ascending`, `upsert_ascending`, `evictExpired_ascending`,
`applyMortalBatches_ascending`). `spineStep_mortal_fresh_or_collision` builds unchanged.
Rust: any batch for an untouched bucket, `Empty` included, is refused with
`MortalBucketRejected`.

**Evidence.** `layerless_spine::tests::mortal_nullifier_ring_blocks_double_spend_and_evicts_
expired_buckets_to_zero_bytes`: the live-window block padded with an `Empty` batch for bucket 4 is
refused and the ring is unchanged; the unpadded block is accepted. Mutation-checked: with the old
loop the padded block is accepted. That test was also red at `HEAD` (`SigmaMismatch`, as above);
its two accepted blocks now mine content-bound checkpoints.

## C-1: CommonsMind `temperature = 0` — (a) Lean changes

**Lean (before).** `FrontierNotaryProof.tempZeroPinned` and the module doc required the frontier
request to pin `temperature = 0` (`panzk/lean/PanZk/Bushel/CommonsMindModel.lean`).

**Rust.** `commons_mind::validate_frontier_http11_request` refuses `temperature: 0`, a missing
temperature and a negative one, and requires exactly one finite positive value
(`panzk/crates/panzk-zkvm/src/commons_mind.rs`). `veil/CommonsMind/CognitionAntiReroll.lean`
models the attack: with a deterministic request the keeper previews the completion on its own key
and abandons the lease when it dislikes the answer (attack A2).

**Why Rust is right.** The deferred-decryption notary withholds the completion from the keeper so
that it cannot peek and discard. At temperature 0 the keeper does not need the notary to peek: it
sends the same request itself. A positive temperature makes its own sample a different draw.
The Lean field is a boolean the model never interprets beyond "the request is acceptable", so the
theorems are unaffected; what was wrong was what the boolean claimed.

**Fix.** The field is `positiveTemperaturePinned`, documented with the Rust check and the Veil
attack; the module doc and the adversarial-action doc say the same; the tooth is
`tooth_frontier_subthreshold_or_deterministic_temp_refused`. `CommonsMindModel.lean` is a locked
spec; re-locked for this change.

**Evidence.** The model's `#guard` checks and teeth build (bb2). The existing Rust test
`commons_mind::tests` cases `"temperature zero"`, `"temperature zero point zero"` and
`"missing temperature"` are the Rust side of the same rule.

## V2-8: the `sem_vm` arena — a root-bound entry

**The rule.** A book that starts from committed state and settles an `ArenaHashPtr` root is emitted
with the root-bound entry, or as a state book whose root region is handed `pre_root`. The pinned
`SVE1` entry stays for books whose statement is not about a pre-state (a verifier book, a book that
computes a root from its advice); under it `pre_root` is a revert value and nothing more.

**The entry** (`panzk/lean/PanZk/Zkvm/SemVmRootBound.lean`, `rootBoundEntryCircuit`): the rows of
`entryCircuit .arenaHashPtr`, one word and one row for the cell `arg0 ^ 1`, and two more arena ports.
An arena record is a pair, so two ports read the four words: cells `arg0` and `arg0 ^ 1` hold
`pre_root`. They are enabled by `en`, so a reverted run opens `pre_root` too. The root call's record
is unchanged. The entry is a separate artifact (`SVE3`, carried with its book as `SVR1`): `SVE1` and
the state entry `SVE2`, whose words start where `SVE1`'s end, keep their bytes, and so do the
SolanaSquared step book and its verifier keys.

**What is proved.**
* `rootBound_reads`: `pre_root` is the hash record at `arg0` on every outcome.
* `unbound_entry_ignores_pre_root`: a completed run accepted by the `SVE1` entry is accepted over the
  same heap, with the same settled root, under any `pre_root`.
  `tooth_root_bound_refuses_foreign_pre_root`: the new entry has no satisfying assignment over a heap
  whose record at `arg0` is not `pre_root`.
* `arenaHashPtr_root_bound_transition_sound`, and `root_bound_trace_sound` from the rows and links of
  a trace. If the root region's contract is a run of a program `P` over the hash DAG (`RunsDag`), the
  settled root is `P`'s value on the DAG formed by blocks from the trace's sponge tables, or two of
  those blocks collide; and any evaluation of `P` on a hash-linked store gives the same root, or a
  collision lies among the two lists of blocks (`Broken H Q` names both blocks).
* The hypothesis `RunsDag` is the book's part: the entry authenticates one digest, and the book has to
  rehash each node it reads. `SemVmDagTally.tallyBook` does (add to one leaf of a tree of depth 16;
  two sponge instances a level), and `tally_sound` states its transition on trees.

**What is not covered.** The theorems start from a trace whose rows and links hold. The hiding
receiver's theorems (`SemVmHiddenBookSound`, `SemVmHiddenLayoutWf`) are stated for `SVE1` and `SVE2`
entries; extending `SemVmLinks.Trace` with this entry is open. The books emitted before this one keep
the entry they had: `dag_tally` is the only root-bound book.

**Who names a `pre_root` under the `SVE1` entry** (every receiver of the tree, read on 2026-12-24). The step, venue and Samasika
receivers are of state books and not in this list.
* `zolean`, `fp_checkpoint` with its payment cycle, and the HOL and upgrade frontiers of `fixed_point_recursion`: the receiver works out
  `settled_root` itself, as a hash over `pre_root` and the next root or the goal. So the settled root names the predecessor, and that the run
  read it is what the book's own theorem says, not the entry's.
* `market/mandate/debit.rs`: `pre_root` is a digest of the call's context, so the proof is of that call. It is the root of nothing.
* `witnessed_call`, `anchor_powercall/stitched.rs`: zero, and refused otherwise.
* `co_receipt`: a maker's pin may ask for a `pre_root` (`required_pre_root`). Until 2026-12-24 it compared the statement's word, which
  a prover chooses under this entry. Now it asks that the book opens it, and a membrane's book may be a root-bound one
  (`a_pinned_pre_root_is_one_the_book_opens`).

**Rust.** `SemVmProgram::from_lean_root_bound_book_bytes`, `opens_pre_root`, `embedded_dag_tally`.
`forged_pre_root_in_arena_hash_ptr_is_refused` presents an honest run as a transition from another
root: the verifier refuses it, and accepts it with the entry replaced by the pinned one over the same
regions (the mutation, run inside the test). `a_dag_node_that_does_not_open_its_digest_traps` changes
one node at each level and checks the hiding mode. The emitter is `semvm-root-bound-emit`
(`scripts/emit-all panzk/sem-vm-root-bound`).

The analysis this follows, of the `SVE1` entry:

**What the circuit enforces** (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean`,
`panzk/crates/panzk-zkvm/src/sem_vm.rs`):
* The arena is one committed table of pair records (cell `c` is words `2c, 2c + 1`), indexed by
  the cell number. Every read and every allocation is a lookup through a one-hot pointer
  (`PointerLinkCo` / `PointerLinkZkCo`), so a pointer is bounded by the arena itself. A cons
  allocation returns an oracle pointer `p` and checks that cell `p` holds `(fst, snd)`; a hash
  allocation checks that cells `p` and `p ^ 1` hold the sponge output.
* Within one proof every pointer names one immutable record: two reads of `p` see the same
  words. Nothing relates allocation order to address, so allocation is not fresh: `ConsAlloc(f, s)`
  may return any `p` whose cells already hold `(f, s)`. The native interpreter allocates by bump
  (`cell_id = arena_words.len() / 2`), which is one prover strategy among many.
* Cells no allocation in the trace constrains (the `initial_arena` passed to `execute`: input
  trees, Merkle paths) are free. `pre_root` enters only the revert mux
  (`settled_root = ok ? post_root : pre_root`); in `ArenaHashPtr` mode `post_root` is the hash
  record at `ret0`.

**What a statement therefore means.** "There is a heap `H`, consistent with every lookup, such
that the entry call evaluated over `H` returns `(ret0, fuel_out, status)`." For a book with scalar
inputs (fib, the dispatch book) that is the whole meaning. For the tree evaluator it says nothing
about which tree. For the Merkle book the leaf and path are free, and `post_root` is not tied to
`pre_root`: a "transition" from any `pre_root` to any root the prover can hash.

**Write-once is not the missing property.** For a functional book (no pointer comparison, no
mutation) a non-fresh allocation is unobservable: every read through `p` returns `(f, s)`. So the
pointer-link argument of `pointer-link.md` section 5 (calls are pure functions of their inputs and
the arena) holds with the arena as is. What is missing is a binding of the *input* part of the
heap, and of `pre_root`, to something public. The `sem_vm.rs` module doc's "write-once
(`birth_idx == addr`)" describes the honest prover, not the circuit.

**Options.**
* **A. Existential heap, made explicit (d).** Change no constraint; state the statement as above
  in the docs and in a future Lean semantics, and require books whose inputs live in the arena to
  authenticate them themselves. Cost: none. Leaves `pre_root` meaningless for `ArenaHashPtr`.
* **B. Root-bound input.** The entry reads a 4-word hash record at an input pointer `in_ptr`
  (four more arena ports, the mirror of the `post_root` rows) and constrains it to equal
  `pre_root`. Books that read input from the arena read it as a hash-linked DAG: a node record
  carries its children's digests, and a read of a child recomputes its hash (one sponge instance)
  and compares it with the parent's digest. By collision resistance of the sponge the statement
  becomes "`post_root` is the book's function of the state committed by `pre_root`", which is what
  the settle mux presumes. Cost: entry +4 arena ports and about 5 rows; one Keccak-p per input node
  read (the Merkle book already pays it; the tree evaluator would go from 0 to one per node).
  Touches `entryCircuit` (Lean) and its emitted layout and ports (`SVE1`), and the books.
* **C. Public input part.** With multi-part `LinkTarget`s (pointer-link section 5), the arena
  becomes two parts: a public part whose words the verifier knows and whose multilinear value it
  computes itself (`O(n_in)` verifier work, no hashing), and the witness part for allocations.
  Reads of inputs are bound to public data. Cost: a "public part" kind in `dsig-slab`'s pointer
  links (index side evaluated from public words, not from a committed segment) and verifier time
  linear in the input. Good for small public inputs; does not give `pre_root` a meaning.
* **D. Enforced write-once.** Thread an allocation counter through calls like fuel (`alloc_in`,
  `alloc_out` in the exec record) and constrain each `ConsAlloc`'s address to the counter. Buys
  freshness, which functional books do not observe. Most expensive (two more words in every exec
  record and per-allocation rows), and it still leaves inputs free.

**Decision.** B, because it is the only option that makes the settlement statement
(`pre_root -> settled_root`) mean a transition of committed state. C remains the cheap path for books
with public, non-state inputs, and D is worth its cost only to a book that needs pointer identity or
mutation; neither is built.

## V2-6: `hUniqueId` — superseded

The inventory's drift (Rust's single 8-tuple exec channel vs `ActivationChannel`'s two channels
and its unique-call-id hypothesis) is gone with the exec pointer link (commit `c5366d01`,
`dsig-v2/notes/pointer-link.md` section 5): one lookup of the combined call/return record per
caller port, and the argument uses neither multiplicities nor unique call ids. What remains is the
Lean statement of that argument (`proc_activation_trace_sound` with subset hypotheses and one
combined record), listed in `pointer-link.md` section 6 item 7.

## B-2: who may exit a cohort cell — (a) Lean changes

**Lean (before).** `PeerExitModel.exitCell` took a bare `AuthGrant g` and required
`M.owner cell = g.holder` and `grantLiveAt clk.freezeEra g`, ignoring the grant's root, mask and
scope (`panzk/lean/PanZk/Bushel/Spec.lean`). An owner holding any grant at all, rooted anywhere,
passed; a delegate of the owner did not.

**Rust.** `BushelHost::contested_peer_cell_exit` authenticates the call at the freeze era and
requires `owner == ctx.acts_for_self((b, i), PEER_EXIT_BIT)`: the owner on its own authority, or a
delegate whose grant from the owner permits `PEER_EXIT_BIT` on this object
(`panzk/crates/panzk-zkvm/src/bushel_host.rs`). Its test
`a_silent_cohort_member_cannot_hold_the_other_members_cells` pays Bob's cell to Bob's delegate
under a grant judged at the hold era, and refuses Alice on Bob's cell.

**Why Rust is right.** Every other Bushel operation decides authority by `actsForOn` over a
verified context; the exit is an operation like the others, and a cohort member who has handed
its keys to an agent must be able to exit through it while the cohort is stalled. Lean's rule was
both too wide (any grant held by the owner) and too narrow (no delegation).

**Fix.** `exitCell` takes an `AuthCtx c` and requires `c.verifiedEra = clk.freezeEra` and
`M.owner cell = c.actsForSelf M.target peerExitBit`; `PeerExitModel` gains the object `target`;
`peerExitBit = 0` mirrors `PEER_EXIT_BIT`. `contestedPeerExit_unilateral_progress`,
`_needs_shown_checkpoint`, `_binding`, `_once` and `_independent` are restated over contexts and
re-proved. New: `owner_self_acts` (the owner's own context satisfies the condition) and
`exitCell_acts_for_owner` (a paid exit's caller is the owner, or its grant's root is).

**Evidence.** `Spec.lean` and its 26 importers build on bb2 (except the two pre-existing failures
named at the top); the Rust test above passes unchanged.

## V1-11, S-9: stale names — doc

`panzk/docs/SEMANTIC_ZKVM.md` cited `crates/dsig-spine`; the crate is `dsig-slab` and its tests
file is `tests/slab.rs`. `layerless_spine/snapshot.rs` named its magic `DRGSPNS1`; it is
`SPNSNAP1`. The stale header of `SortedGapNftSlabEmit.lean` (`panzk-zkvm/src/sorted_gap_nft.rs`,
now `dsig-sheetpan/src/sorted_gap_nft.rs`) is left for the next edit of that file: a module-doc
change rebuilds its importers.

## V1-10: `tooth_wiring_dropped_store_val_forges` — fixed

`ProgramBundle.lean`'s module doc lists three negative teeth; the third is now written.
`tooth_wiring_dropped_store_val_forges` takes `toothStoreValProg` (store `7` to cell 0, load it,
check it equals `99`) and exhibits wires that satisfy the program's binary gate table, a trace
satisfying both Twist identities, and every link of `WiringSpec.Holds` except a store cycle's
written word (`WiringSpec.HoldsSansStoreVal`): the store writes `99`, the load reads `99`, the
circuit ends with `result = 0`. On the input state those wires carry, `run` rejects and the source
program computes `result ≠ 0`; the full `Holds` fails on the same wires, by `wiringSpec_sound`.
The wires are the honest ones, from `ZkvmProgram.honestWires_sat` (the completeness companion of
`wiringSpec_sound`: for any shaped state, the honest wires satisfy the table and decode to the
state and to `mexec` of it).

## Not yet decided

S-3, S-4, S-5, S-6, S-7, S-8, B-3, B-5, B-6, C-2 .. C-11, V1-1 .. V1-9, V2-1 .. V2-5, V2-7,
V2-9 .. V2-12. Of these the soundness-relevant ones to take next are C-10 (the membrane vk's
Rust-specialized `residual_outputs` is not checked against the Lean `slbc_bytes`, and sets the
output arity) and S-5 (Rust's leg matching in cut elimination is stricter than `stepOk`). (V2-9's
second half is decided, 2026-12-12: `statement_bytes` binds `bookDigest`, the digest of the Lean
`SVB6` bytes the program was decoded from, `SemVmBookDigest`; the two WPRG encodings under one
magic remain.) V2-1, V2-2 and
V2-7 are documentation in files the region-book lane is editing.

## Found 2026-12-11 and 2026-12-12 — recorded, not yet decided

Found by the lanes of those two days while doing other work. Each line: what differs, where, and
which side is stronger. None is fixed unless it says so.

**Consensus (layerless spine)**

* **S-10: the work ticket's content binding.** Rust refuses a checkpoint whose `tx_root` is not
  bound to the block's own content (`verify_dpwt_checkpoint_block_with_content`,
  `hfhss/crates/dark-pouw/src/chain.rs`; rule `F11-POW-F2`, added in `a5e4e0c7` / `50050692`).
  Lean's `verifyDpwtCheckpoint` (`PanZk/Layerless/DpwtForkChoice.lean`) checks
  `cp.txRoot = HSigma tip nextH requiredTarget jobId payloadDigest minerPk`, with no content
  argument. Rust is strictly stronger. Nine tests still mined unbound tickets until `5e4464f2`.
* **S-11: the timestamp window.** `ChainState::timestamp_valid_at` caps a timestamp at
  `min(tip_time, validator_now) + 6 * target_spacing`. Lean models no timestamp window. The rule's
  shape (the validator's clock matters only when it reads earlier than the tip) is to be confirmed
  by ember before it is modelled.

**Hiding mode**

* **Z-1: the zero-knowledge model is of an older design.** `Dsig/Crypto/ZkSpine.lean` simulates the
  legacy slab (64 revealed lanes, two BaseFold openings, a dense blinding half). What ships
  (`dsig-slab/src/zk.rs`) is one ZK-Ligero or coset ZK-BaseFold opening with the trace layer,
  `p_otp` / `mu_blind`, the sparse prefix and a masked batch: no simulator. ZK-Ligero has no Lean
  at all (its leaves are salted since `46b80afa`). `CosetZkBaseFold.lean`'s round-0 theorem leaves
  the trace slots and `p_otp` out of the committed table.
* **Z-2: two accounting inputs are argued, not modelled.** The hiding accounting
  (`dsig-binfield/src/accounting.rs`, pinned by `Dsig/ConcreteSecurity/BinZkPlan.lean`) takes
  ZK-Ligero's round bound (64) and proximity term (`2^25`) from comments. `BinZkPlan` proves the
  arithmetic from them, nothing about Ligero.
* Fixed: the hiding openings' and the P-256 opening's quantum levels credited all the grinding;
  they now credit half, with the Lean restated (`9bae7cd3`, `8ae32a01`).

**The transparent opening**

* **P-1: the proximity hypothesis.** `CWYZ26_AffineBaseFoldSound` is not proved for the query phase
  that runs (`BinPcsVerify.baseFoldOf`); the four things a proof needs are in the header of
  `Dsig/Spine/BinPcsVerifySound.lean`. An honest member is proved for constant tables only.
* **P-2: the model's reach.** `Dsig/Spine/BinPcsVerify.lean` agrees with `pcs.rs` on generated
  cases (`dsig-kats`), not by proof; it does not model parameters off the plan table or the
  external proof-of-work path; the Lean and Rust field multiplications are compared on values.

**The verifier program (`PanZk/Zkvm/SemVmTranscript.lean`, `SemVmQueryPhase.lean`)**

* **R-1: compiled regions to model functions.** Proved: `verify_ok_iff`, `qrun_iff_rootFromOpening`,
  the duplex lemmas `absorb_block` / `refill_copy`. Tested, not proved: that the transcript lanes
  compute `coins`; that a climb lane computes `qstep`; that a leaf lane computes `fill`, the leaf
  hash and `foldFiber`; that the codeword, `W`, `sigma`, `P_low~` and claims chains compute
  `finalCodeword`, `wEvalOf`, `sigmaOf`, `finalEvalOf`, `colsOk` and `sumcheckOk`; that the entry
  computes `stmtDigest`. So "an accepting run means `verify` accepts" is not a theorem.
* **R-2: coprocessors under it.** The Keccak GKR is modelled as it runs in the packed mode of
  `Keccak24` and `TurboShake12` (2026-12-22). `Dsig/Piop/KeccakGkrRound.lean` transcribes
  `verify_layer_with` (the iota shift, the product polynomial and its projection, the place
  weights of `s`, the pack rounds in Gruen's form, the position rounds, the values check, `β`) and
  proves one layer sound to `(46 + 3 (Y + 11) + 2) / |S|` (`layer_sound`);
  `Dsig/Piop/KeccakGkrSound.lean` composes the output point, the layers and the input reduction
  (`keccakGkr_sound_rcs`) and, with Keccak's constants, `keccakGkr_24round_sound`
  (`keccakGkrError b = 1697 + 73 b` for `b ≥ 4` instance bits). Tested, not proved:
  `crates/dsig-keccak-gkr/tests/lean_conformance.rs` compares the closed forms of `wiring.rs` with
  the Lean transpose, and the constants and the error count with the shapes of real `Keccak24`
  proofs (green on hbox, 3 of 3, origin/main `7b2e50983`, 2026-12-22). Not
  modelled: the checkpointed modes (`Keccak24Checkpointed`, compact, quarter: iota mixed by
  segment), the hiding variant (`zk.rs`), `eq_prefix_1600`, the generator draw of `s` (the model
  draws it from the challenge set), and Fiat–Shamir. `PortChecks.mle_blocks` covers the in-place
  form. The field rows' Lean reaches the single-lane coprocessor, not the lane-batched one that
  runs.

**Tests that contradicted the Lean, fixed:** the grant-merge test (`2dedf91d`,
`UmemPcm.SlicesAdjacent`); the layerless-spine leg order against `ConservationKernel.WellRun`
(`5e4464f2`).
