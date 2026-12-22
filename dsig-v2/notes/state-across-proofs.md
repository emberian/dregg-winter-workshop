# State across proofs

A proof proves "there exists a witness"; only what its statement binds has meaning. Today a
`sem_vm` statement under the pinned entries binds no heap: the arena is a free witness table and
`pre_root` enters only the revert mux (`panzk/docs/DRIFT_LEDGER.md` V2-8, which also has the entry
that opens `pre_root`, written after this note). This note designs the layer that
lets committed data persist from one proof into the next and bind, grounded in the mechanisms the
tree already has. It is a design; no code was changed.

Tags: **[R]** read in the code (file:line), **[I]** inferred or estimated, **[M]** measured by
`dsig-v2/crates/dsig-slab/examples/link_cost.rs` (section 4.1). Paths are relative to the
repository root.

## 0. Summary

* **The framing holds, with one correction.** "We never compute over a commitment; a commitment
  says which data" is right, and the three ways committed data re-enters a later proof (content
  addressing, cross-proof pointer links, homomorphic update) are real and distinct. The
  correction: *claims on a hash-based commitment can only be merged with other claims on the same
  commitment* (by the sum-check of `claim_batch`). Claims on two different `BinPcs` roots cannot be
  folded into one without a new commitment and spot checks (Arc / WARP) or a linear commitment
  (lattice folding). So "accumulation" in this tree has two very different meanings, and the
  design uses the cheap one: per-commitment claim reduction, verified natively.
* **Four of the existing mechanisms are one idea built four times**: Twist `umem` continuations,
  Catena carried commitments, `chained_training` segments and the proposed cross-proof pointer
  link all *share one commitment between two adjacent proofs and open it once with both proofs'
  claims*. `sheetpan` is the other idea (full recursion: verify the parent's opening in-circuit),
  and `dreggference`'s `w_mat_root` and `PrefixRadixUmem` are content addressing at the edge.
* **Core design.** A proof's statement names the *prior commitments* it reads (with their pending
  claims) and its own commitment. A pointer-link target part may live in a prior commitment; its
  index side then ends in a claim on that prior table. Openings lag by one proof: proof `t + 1`
  opens `C_t` (proof `t`'s claims together with its own reads of `C_t`), so cross-proof reads of
  the previous state cost no extra opening. Long-lived commitments (genesis tables, weights,
  persistent heap pages) keep a running accumulator `(C, r, v)`, folded by `claim_batch` in each
  proof that reads them and opened at checkpoints.
* **The cost law.** A read through a pointer link into a committed table costs the prover a pass
  over the table part (the index side and the table's evaluation at a fresh point are linear in
  its size), per proof, however few reads there are. Content addressing costs one sponge
  instance per node touched. So pointer links win for small or densely read parts and hashing wins
  for sparse reads of large state. The design therefore keeps state in **small parts**: per-proof
  arena parts of a persistent write-once heap, and pages under a hash tree for large sparse state
  (the `PrefixRadixUmem` shape, which already exists).
* **For `sem_vm`**: the heap becomes the union of committed arena parts, the state is a
  `StateRef = (parts, ptr)`, and `pre_root`/`post_root` become digests of `StateRef`s computed by
  the verifier outside the circuit. Under value semantics (pointer-opaque books) the chain of
  statements composes into `evalBook` over one committed heap. Genesis and export are the only
  places a content digest is needed.

## 1. What exists

### 1.1 `dsig-sheetpan`: full recursion over a receipt chain

* **What is carried.** The statement `StepStmt { step_vk_digest, genesis_state, current_state,
  height, total_txs }` (`dsig-v2/crates/dsig-sheetpan/src/step.rs:277-283`) [R]. The state is a
  *digest*: a 256-bit rolling receipt-chain root plus last nullifier and balance, hashed in-circuit
  with TurboSHAKE256 over 40 words per receipt (`dsig-v2/lean/Dsig/Spine/SheetpanReceiptSlabEmit.lean:5-54`) [R].
* **How the next proof reads it.** By recursion: the step circuit *is* the verifier of the parent
  proof (`circuit.rs:1-4`, `StepVk` at `:70-101`): the parent's transcript duplex sponge
  (`TranscriptCheckSpec`, `unified.rs:9-10`), its sum-checks (`EvalVm`), its `BinPcs` opening
  including the Merkle paths, with a top-8 canopy hint (`circuit_layout.rs:42-62`; the Keccak
  partition at `:1795-1840` gives `14 Q = 2,912` permutations to Merkle levels, 512 to the
  canopies, and the rest to leaves, receipts, transcript and program hashing, within
  `STEP_KECCAK_INSTANCES = 16,384`) [R]. The step's *own* claims (5: batch 1, Keccak 2, canopy 2,
  `circuit_layout.rs:79`) are folded into `UnifiedStepCo`'s inner sum-check (`step.rs:320-330`,
  `unified.rs:11-12`), so each step has one claim and one opening (`step.rs:332`) [R].
* **What is opened when.** Every step opens its own commitment, and the next step re-verifies that
  opening in-circuit. No claim is deferred [R].
* **Cost.** `bit_vars = 28` (a 32 MiB table), `Q = 208` queries, 20 PoW bits (`circuit_layout.rs:42-56`) [R].
  Runs of `tests/flat_sheetpan_ivc.rs` recorded in earlier session transcripts (machine and
  profile not recorded): prove 45-53 s per recursive step, verify 40 ms, 670 KB per step proof
  [R, from logs]. An OuterLab71 tip wrap (`SSA1`) replaces the last opening (`step.rs:407-464`) [R].
* **Lean.** `Dsig/Spine/SheetpanIvcBridge.lean` bounds the concrete `BinPcs` step error
  (`sheetpan_step_error_le_184`, `:153`; `sheetpan_binPcs_pow_opening_sound`, `:308`) [R];
  `panzk/lean/PanZk/Zkvm/StraightlineIvcReduction.lean` gives straight-line extraction of the
  whole chain from the RO log with error `(H + 1) ε_step + Q(Q-1)/2N`
  (`straightline_ivc_knowledge_sound`, `:367`; `straightline_ivc_error_bound`, `:620`), assuming
  single-step soundness `StepSound` (`:182`) [R]. The recursive verifier circuit is built in Rust,
  not emitted from Lean (`lib.rs:10-14`) [R].

Reading: recursion buys a constant-size statement for any chain length, at about 50 s per step,
almost all of it spent verifying a hash-based opening inside a circuit [I].

### 1.2 Twist `umem` continuations: one opening per shared root

* **What is carried.** A memory snapshot `M : {0,1}^logK -> u64` committed *separately from the
  slab* as `[M || B]` with a uniform blinding half `B`, under hiding `ZkBaseFold` or `ZkBitPcs`
  (`dsig-v2/crates/dsig-twist/src/umem.rs:1-17, 69-94, 163-177`) [R].
* **How the next proof reads it.** Turn `t` proves `Init(R_{t-1}) -> Final(R_t)` with Twist; the
  memory is never scanned in the clear: `Init'` and `Final'` are queried only at `(r_addr, beta*)`
  inside one unified second sum-check (`dsig-v2/notes/twist.md:839-870`) [R]. Turn `t + 1` takes
  `Init::Committed(R_t)` (`dsig-v2/crates/dsig-slab/src/twist.rs:396-440`) [R].
* **What is opened when.** Each root `R_s` once, by one hiding opening of *both* adjacent turns'
  boundary claims (`umem.rs:179-190`; `UmemChainProof` at `twist.rs` after `:540`) [R]. The
  joint blinding rank must reach `1280` for two turns on a shared root (`twist.md:858-860`) [R].
* **Cost.** `O(K)` per turn to commit the final memory; the boundary terms ride the existing
  sum-check (zero extra rounds) [R]. The opening dominates Twist: 65-85% of prover time, >97% of
  the proof (`twist.md:504-513`) [R].
* **Lean.** `TwistRam.checkRam_of_twistRealizes`, `twistRam_sound` for the memory argument
  (cited in `panzk/docs/ZKVM_CONVERGENCE.md:207-209`) [R]; the composed hiding simulator is open
  (`twist.md:862-870`) [R].

### 1.3 Catena: carried commitments and veiled pages

* **What is carried.** A `CarriedCommitment { commitment, pending }`: a hiding WHIR commitment over
  `F_p` and the claims its one opening must include
  (`dsig-v2/crates/dsig-hypergraph/src/chained_training.rs:340-365`) [R].
* **How the next proof reads it.** `chained_training`: `C(W_t)` is shared by steps `t - 1` and
  `t`; the update `W_{t+1} = W_t - eta g_t` is checked at a Fiat-Shamir point drawn after every
  commitment is absorbed, `<eq(r, .), W_t - eta g_t - W_{t+1}> = 0`, error
  `log2(n_params + 1)/|E|` (`chained_training.rs:9-23`) [R]. Across segments, `C(W_K)` is
  committed twice (`C` and `C'`), proved equal at a point `z`, and `C'` is handed on unopened with
  the one pending claim `(z, v)`; the next segment opens it once with its own claims
  (`chained_training.rs:316-336`) [R]. Veiled pages do the same per kernel step
  (`veiled_region.rs:39-52`) [R]; `catena_umem.rs` mounts these pages as leaves of a
  `PrefixRadixUmem` hash tree (`catena_umem.rs:1-60`) [R].
* **Why the second commitment.** A hiding WHIR commitment's mask allows one opening, so data that
  persists is re-committed every step; "a carried commitment whose pending claim is false can
  never be opened; nothing that was accepted is affected" (`chained_training.rs:326-330`) [R].
* **Cost.** Linear in the page size per step, read-only pages included
  (`veiled_region.rs:50-52`) [R].
* **Lean.** None for the hiding composition ("argued, not mechanized",
  `chained_training.rs:44-49, 335-336`) [R]; `chainLink_trainingStep` proves the link
  hypergraph's outputs (`:10-12`) [R].

### 1.4 `PrefixRadixUmem` and the prefix spine: content addressing over committed pages

* A radix tree hashed with TurboSHAKE256 whose leaves are pages: `RwTwistPage` (a Twist `umem`
  root), `RoShoutPage`, veiled pages (carried commitments) and anchored pages (a Merkle tree of
  salted per-word anchors) (`panzk/crates/panzk-zkvm/src/prefix_umem.rs:1-14`,
  `catena_umem.rs:14-40`) [R]. A step opens the touched leaves and carries every other maximal
  subtree as a 50-byte blind sibling [R].
* `prefix_umem_circuit.rs:1-25`: a hiding slab proof that one hidden region changed and nothing
  else did, climbing pre- and post-region digests through up to 4 hidden levels, each branch
  hashed in-circuit (`prefixSpineSlabCircuit_sound`) [R]. This is the on-chain outbox rail.

This is the hybrid the design below converges to: hashing at coarse granularity, a polynomial
commitment per page [I].

### 1.5 `dreggference`: committed weights at the chain edge

* `w_mat_root` is a 2-level SHA-256 Merkle root over the 28-byte `PTQ1_0` blocks of a weight
  matrix (`dreggference/crates/dreggference-node/src/gguf_import.rs:1866-1880, 1945-1990`) [R],
  registered on chain in `ModelRecord` (`dreggference-wire/src/protocol.rs:665`) [R].
* A later computation reads it in two ways: a dispute opens one block with its Merkle path on
  chain (`dreggference-program/src/processor.rs:616-660`, the `Dispute58` court in
  `hfhss/crates/hfhss-wire/src/col_dispute.rs:522-566`) [R]; a client's sketch records the root
  it was built from and checks it against the chain before any query (`dsketch.rs:18-22`) [R].
* Nothing is opened unless disputed (optimistic). This is mechanism 1 (content addressing) used
  exactly where the verifier is a Solana program with SHA-256 syscalls [I].

### 1.6 Lattice commitments: `Ring71`/OuterLab71 and `PikkuFold`

* **OuterLab71 (`dsig-lattice-pcs/src/commit.rs`).** Two tiers: per-row Ajtai commitments `tier1 = A ·
  leaf_row` (bit columns by additions only, `:1-6`), then `root = B · (digits(tier1) || blinders
  || masks)` (`:113-158`) [R]. `tier1` is linear in the data; the **root is not**, because it
  commits the gadget digits of `tier1` [R]. So `C(s + δ) = C(s) + C(δ)` holds for `tier1` rows,
  not for the root: a prover can update the root in `O(touched rows)` work (re-decompose the
  touched rows, add `B_i · Δdigits`), but a verifier cannot compute the new root from the old
  one [I].
* **OuterLab71 wrap (`dsig-compress/src/wrap.rs:1-12`).** Replaces a slab's `BinPcs` opening: the
  claims are batched by `claim_batch`, bridged to `Fp61` by blinded parity counts, and opened as
  one linear form on the `Ring71` root [R]. Binding only; the lattice opening is not
  zero-knowledge (`notes/compress.md`, "What remains open") [R].
* **`PikkuFold` (`dsig-lattice-pcs/src/pikkufold.rs:1-33`).** A real folding scheme over
  `Z_q49[X]/(X^256 + 1)`: `cm_acc' = cm_acc + c cm_fresh`, `u_acc' = u_acc + c u_fresh`, norm
  `B_acc' = B_acc + 18 B_fresh`, a periodic decider every `T_max` epochs [R]. Lean
  (`Dsig/Crypto/PikkuFoldSound.lean:1-45`) proves the algebra, the norm induction and two-transcript
  extraction to Module-SIS; the forking lemma and the JL lemma are not proved (`:39-43`) [R]. It
  has no caller outside its own file [R].

### 1.7 Inside one proof: `claim_batch` and the pointer link

* `claim_batch` (`dsig-v2/crates/dsig-slab/src/claim_batch.rs`) reduces `K` claims on one packed
  bit table to one by a degree-2 sum-check of `Σ_x m(x) W(x)`, `W = Σ γ^i eq(z_i, ·)`; the
  verifier computes `W~(r)` in `O(Kn)` (`:1-32`, `verify_claim_batch` `:225-248`) [R]. Lean
  `claim_batch_sound` (`Dsig/Spine/ClaimBatch.lean:164-211`) bounds the error by
  `(K - 1 + 2n)/|S|` [R]. Measured: 19.7 ms (13 claims) and 26.6 ms (19 claims) on `2^25` bits;
  a lane pass is 9.4 ms for 13 claims (`dsig-v2/notes/claim-batch.md`, section 4) [R].
* The slab opening batches whenever there are two claims or more (`slab.rs:1-4, 284-293`) [R].
  `SlabVerifier` binds layout, statement and root before any coprocessor (`slab.rs:332-403`) [R]
  and knows only its own table: there is no notion of a claim on another commitment [R].
* `PointerLinkCo` (`pointer_link.rs:1-63`): index side `Σ_j access(j) M(j) = rv` over the target's
  `2^w` entries, ending in `T_kc,τ~(r_<w_k)` per part and column (claims on the part's segment,
  batched per part by `fold_shared`, `:473`) [R]; row side per host; mirror one-hot check [R]. A
  target is a list of `TargetPart`s placed largest first (`:110-198`) [R]. Lean:
  `Dsig/Piop/PointerLink{Mirror,Batch,Sound,Rust,BinExt,Zk}.lean` (mirror lemma, batched one-hot
  check, lookup link, the Rust formulas, `GF(2^320)` instances) [R]; the multi-part target is
  not yet in Lean (`pointer-link.md` section 6 item 7) [R].
* `Layout::lift` turns a segment point into a table point with Boolean selector coordinates
  (`layout.rs:103-110`) [R], and `lane_evals` reads only the words where `eq(hi, ·)` is nonzero
  (`claim_batch.rs:20-22`) [R]: a claim on one segment costs a pass over that segment only.

### 1.8 The parallel ideas

| idea | instances in the tree | shape |
|---|---|---|
| **shared commitment, one opening, both neighbours' claims** | Twist `umem` (`R_t`), `chained_training` (`C(W_t)`), Catena `CarriedCommitment` (`pending`), the proposed lag-one link | proof `t` commits, proof `t + 1` reads, one opening covers both |
| **update checked at one random point** | `chained_training` (`W_t - eta g - W_{t+1}` at `r`), Twist (`Final = Init + Σ inc` at `r_addr`), Catena `C = C'` at `z` | two committed vectors, one identity, Schwartz-Zippel |
| **digest state, hashed in-circuit** | `sheetpan` receipt root, `sem_vm` `ArenaHashPtr` `post_root`, `prefix_umem_circuit`, Bushel chains (eight of them, `ZKVM_INVENTORY.md:655-660`) | content addressing |
| **digest state, opened outside a proof** | `w_mat_root` disputes, `PrefixRadixUmem` blind frames in the clear | content addressing at the edge |
| **recursion** | `sheetpan` only | verify the parent's opening in-circuit |
| **commitment folding** | `PikkuFold` only (no caller) | linear commitments |

The first two rows are the design below, done once in `dsig-slab` instead of per crate [I].

## 2. Cross-proof pointer links

### 2.1 Statement shape

A proof `P_t` on the slab gets a statement with three new parts [I]:

```
Statement_t = {
  app:     the application statement (sem_vm: entry region, args, fuel, outcome, ...),
  priors:  [ PriorTable { root: BinCommitment, layout_digest, segs: [SegDecl] } ],   // tables read
  pending: [ (prior_index, claims or accumulator (r, v)) ],                         // inherited
  own:     the root of P_t's table (already bound by SlabVerifier::new),
}
```

* `priors[i].root` is a commitment some earlier proof produced (its own table, or a state
  table). The verifier absorbs every prior root and its pending claims *before* `P_t`'s own
  commitment, so every challenge of `P_t` is drawn after the prior tables are fixed.
* `pending` is what the earlier proof still owes: claims on its table that no opening has checked.
* A proof is **settled** when every claim on its own table has been opened. Until then its
  statement is conditional, exactly like a Catena carried commitment.

### 2.2 A target part in an earlier commitment

`TargetPart` (`pointer_link.rs:110-121`) gains `table: TableRef = Own | Prior(i)` [I]. Nothing
else in the protocol changes:

* The index side's sum-check runs over `access(j) M(j)` as today; `M` is built from the prior
  table's words, which the prover keeps.
* It ends in `T_kc,τ~(r_<w_k)` for that part. Today `fold_shared` batches each part's claims to
  one segment claim and lifts it onto the slab table. For a `Prior(i)` part the segment claim is
  lifted with the prior layout (`layout.rs:103-110`) and returned as a **foreign claim**
  `(i, z, v)`; the coprocessor interface returns `Vec<Claim>` today (`slab.rs` `CoVerifier`), so
  it needs a second list.
* **Placement must be stable across proofs.** `placement` sorts parts largest first
  (`pointer_link.rs:186-198`), so a pointer's value depends on which other parts are present.
  A pointer stored in a record and read by a later proof must name the same cell there, so global
  addresses need a fixed scheme: `addr = (table_id, local)` with each table's part at an
  explicitly declared aligned offset, and a chunk of the one-hot pointer selecting the table.
  This is an encoding change of `LinkTarget`, not of the argument.

Soundness is unchanged in kind: `lookup_link_rejects` (`PointerLinkSound.lean`) is about any
table fixed before the link's coins, and a prior table is fixed before them (absorbed in the
statement). The new obligation is that order: a prior root absorbed *after* `τ`, `γ`, `μ` would
let a prover pick a table that matches forged reads, the cross-proof analogue of
`PointerLinkSound.rust_order_attack` [I].

### 2.3 Where the claims on old commitments go

Three regimes, in order of preference.

**(a) Lag-one opening (the previous proof's table).** Proof `t + 1` does not open its own table.
It opens `C_t`: proof `t`'s own claims (inherited as `pending`) together with `t + 1`'s reads of
`C_t`, batched by `claim_batch` into one claim and one `BinPcs` opening. Its own claims become
`pending` for `t + 2`, or for a *close* opening when the chain stops. Every proof still makes
exactly one opening; the number of openings in a chain of `T` proofs is `T + 1`; reading the
previous table is free in openings and costs one claim in the batch. This is Twist `umem`'s
"one opening per root, both turns' claims" (`umem.rs:179-190`), applied to the whole slab table [I].
Prover memory: the previous table's codeword and Merkle tree stay alive for one more proof [I].

**(b) Running accumulator (long-lived commitments).** For a commitment read by many later proofs
(genesis table, model weights, persistent heap parts), the chain carries `acc_C = (r, v)`. A
proof that makes claims `(z_i, v_i)` on `C` runs `claim_batch` on `{acc_C} ∪ {(z_i, v_i)}` with
`γ` drawn after all are absorbed and hands on the reduced `(r', v')`. The prover keeps `C`'s table
and pays one pass over the claimed segment per proof. `C` is opened at a checkpoint (once, at the
accumulator), or when it retires. The verifier's state per live commitment is `n + 1` field
elements.

**(c) Lazy list.** The verifier keeps every claim and reduces at the checkpoint. Same soundness,
no per-proof prover pass, verifier state linear in the number of claims. Good for a few reads of a
large table between checkpoints [I].

**Why not fold across commitments.** `C_t` and `C_{t+1}` are Merkle roots of different
codewords. Combining claims on them needs either a new commitment to `f_t + β f_{t+1}` checked
against both by spot queries (Arc, ePrint 2024/1731; WARP, "Linear-Time Accumulation Schemes",
ePrint 2025/753; FACS, ePrint 2025/737; the bounded-depth predecessor "Accumulation without
Homomorphism", ePrint 2024/474), or a linear commitment (PikkuFold, LatticeFold-style). A
natively verified chain does not need it: (a) already makes one opening per proof. It is needed
only for **recursion**, where each step would otherwise verify one `BinPcs` opening in-circuit
(section 4.4) [I].

### 2.4 Soundness sketch and error terms over `GF(2^320)`

Let `|S| = 2^320`, `n` the variables of a table.

1. **Binding.** A `BinPcs` root binds a codeword; the extracted table is defined once the
   opening's proximity test passes (unique-decoding radius, `pcs.rs:107-117`). Claims from
   different proofs on one root are claims on that one extracted table. Before its opening, a
   statement that depends on the root is conditional [R for the radius, I for the rest].
2. **Order.** Each claim's point is drawn by the transcript of the proof that makes it, after the
   prior root was absorbed; so for a fixed table every claim is at a point independent of it.
3. **Per-proof reduction.** `claim_batch_sound`: a false claim among `K` (the accumulator counts
   as one) survives with probability at most `(K - 1 + 2n)/|S|` (`ClaimBatch.lean:161-177`) [R].
4. **Chain.** By a union over the `T` reductions a false claim anywhere survives to the checkpoint
   with probability at most `Σ_t (K_t - 1 + 2n)/|S|`. With `T = 2^32` proofs, `K_t = 64`,
   `n = 32`: `2^32 · 127 / 2^320 < 2^-281` [I]. The opening's own error is paid once per
   commitment (`binPcsSoundnessErrorPow`, `SheetpanIvcBridge.lean:55-58`: the `K - 1` term is the
   only claim-count term) [R].
5. **Lookup link over prior parts.** Unchanged bounds: `(6 + C + m_k + P)/|S|` for the link,
   `(2 w_i + m + Q)/|S|` for the batched one-hot check, `2w/|S|` per index sum-check
   (`PointerLinkSound.lean`, `PointerLinkBatch.lean:1-26`) [R].
6. **Fiat-Shamir.** All the above are round-by-round with per-round error at most `3/|S|`, so the
   `Q`-query loss is `Q · 3 / 2^320`: negligible next to the `BinPcs` query term [I].

### 2.5 Lean obligations

In the style of `ClaimBatch.lean` and `PointerLink*.lean` (true partial sums as hypotheses where
`sumcheck_sound` takes them):

* `Dsig.Spine.ClaimAccumulate.accumulate_sound`: over a list of steps, each a `claim_batch`
  whose claims include the previous accumulator, if some claim of some step is false of `m`, the
  coin tuples on which every step accepts and the final accumulator is true number at most
  `Σ_t (K_t - 1 + 2 n) · |S|^(...)`. Induction on steps through `claim_batch_sound` and
  `two_stage_weighted_le`. Falsifiers: an accumulator value absorbed after `γ` cancels against a
  false new claim; a step that drops the accumulator from its batch accepts a false earlier claim.
* `Dsig.Spine.DeferredOpening.lag_one_sound`: if proof `t`'s coprocessors are sound relative to
  their claims (`slabSpine_sound`, `Dsig/Compiler/SlabPiopSound.lean`) and the opening made in
  proof `t + 1` verifies for `pending_t ++ reads_{t+1}(C_t)` with coins drawn after both, then
  proof `t`'s relation holds up to the sum of the two errors. Falsifier: a chain whose last proof
  is never closed accepts a false last relation (the statement must say "unsettled").
* `Dsig.Piop.PointerLinkParts`: `T~(r) = Σ_k eq(r_≥w_k, first_k >> w_k) T_k~(r_<w_k)` with each
  part's table tagged; `lookup_link_rejects` for the union. Falsifier: a prior table chosen after
  `τ` forges a read (the order attack).
* Over `GF(2^320)`: the `BinExt320` instances, as `PointerLinkBinExt.lean` does.

### 2.6 Hiding mode

The hiding slab commits data, the sparse blinding prefix, the trace masks and every sum-check mask
in **one** ZK-Ligero tree and opens it once (`dsig-slab/src/zk.rs:1-25`) [R]. Three consequences:

* **One opening per commitment** is compatible with the lag-one opening and with accumulation
  (each gives one opening per commitment), not with re-opening. Catena's `C/C'` re-commit
  (section 1.3) is the fallback when a hiding commitment must be read after it was opened.
* **Blinding capacity.** Every revealed claim value spends `320` bits of `GF(2)`-rank of the
  blinding bits it reads. The table-blinded prefix is 2,048 bits (`SPARSE_BLIND_WORDS = 32`,
  `zk.rs:71`) [R], about six independent claims [I]. A state table read by many later proofs
  needs a full blinding half `[M || B]` as Twist `umem` has (`umem.rs:5-7`) [R], and each reading
  proof should reduce its reads of it by a masked batch to **one** claim whose top coordinate is
  uniform. A running accumulator in hiding mode reveals one value per step, so after `T` steps
  the joint rank needed is `320 T` bits of `B`; the check is the `boundary_blinding_rank`
  pattern (`dsig-twist/src/zk.rs:846`) [R], and the window between re-commits is bounded by it [I].
* **Foreign finals in `PointerLinkZkCo`.** Today a final is `(1 + ρ_b) data~ + ρ_b c B` with `B`
  from the proof's own blind segment (`pointer-link.md` section 4) [R]. For a prior part the data
  term is a claim on the prior table: it must be hidden by the prior table's blinding half, with
  the point's blinding coordinate uniform there, and the own-table term split off as a separate
  claim. Not designed further here; it is stage 6.

### 2.7 Updates: new commitment, write link, or homomorphic delta

* **U1, write-once persistent heap.** Every proof commits only what it allocates; old records stay
  in old parts. No "latest value" problem exists, because nothing is overwritten. This is
  `sem_vm`'s arena semantics already (V2-8: "within one proof every pointer names one immutable
  record") [R]. Cost per proof: own allocations only. Old parts that are no longer reachable are
  retired by a compaction book that copies the live structure (cost linear in live size).
* **U2, mutable table with a write link.** Proof `t + 1` commits the whole next state `S_{t+1}`
  and proves `S_{t+1}~(r) + S_t~(r) = Δ~(r)` at a point drawn after both are committed, with
  `Δ(y) = Σ_j [a_j = y] (new_j + old_j)`. In characteristic 2 the extensions are linear over
  `XOR`, so this is exact. `Δ~(r)` is a sum over the write ports, computed like the pointer link's
  index side (a *write link*), and `old_j` is a read of `S_t` through an ordinary link. This is
  `chained_training`'s random-point update and Twist's `Final = Init + Σ inc` without the time
  ordering. **Write addresses must be distinct within a proof**: two writes to one cell XOR their
  differences and the identity holds for a state that is neither write's result. Distinctness
  needs sorted addresses (the sheetpan nullifier-ascent rows) or Twist [I]. Error `n/|S|` per
  update [I]. Cost: a full re-commit of `S` per proof (`BinPcs` encoding is global: one changed
  word changes every codeword symbol, `pcs.rs:12-20`) [R/I].
* **U3, Twist.** When a proof reads what it wrote at the same address, the `umem` continuation
  exists and already chains committed roots (section 1.2).
* **U4, homomorphic delta.** Only the OuterLab71 `tier1` rows are linear (section 1.6). A lattice
  state commitment lets the *prover* re-commit in `O(touched rows)` instead of `O(|S|)`; the
  *verifier* still needs U2's identity, because the root is not linear. The real use of linearity
  is commitment folding for recursion (PikkuFold), which needs a bridge from `GF(2^320)` claims
  into the ring (the `dsig-compress` bridge does this for one claim, `wrap.rs:1-12`) [R/I].

**When to anchor a digest root.** Only at the edges: genesis (the initial heap must mean
something: either a public table the verifier evaluates itself, V2-8 option C, or a content
digest checked once), export to a party that needs per-record inclusion without a 100 KB opening,
and chain anchors whose verifier speaks SHA-256 or Keccak syscalls (`dreggference`, the outbox
rail). A `BinPcs` root is itself a binding digest of the whole table; what it does not give is
cheap inclusion proofs.

## 3. `sem_vm` with a real state statement

### 3.1 The statement

* **Heap.** `H_t = own_t ∪ H_{t-1}` restricted to the parts the statement lists: each part is an
  arena segment of some proof's table, at a stable global address range (section 2.2).
* **State.** `StateRef = (parts: [(root, part)], ptr: Word)`. `pre_root := D(StateRef_pre)` and
  `post_root := D(StateRef_post)`, with `D` a TurboSHAKE256 digest **computed by the verifier
  outside the circuit** over public data. The entry circuit binds only words: the entry's `pre_ptr`
  is a public statement word, and `ret0` (the `ArenaHashPtr` mode's pointer, `sem_vm.rs:109-117`)
  becomes `post_ptr`.
* **Entry circuit.** Today it reads four arena words at `ret0` and equates them with `post_root`
  (`sem_vm.rs:695-707`) [R]. In this design it does not hash: `post_root`'s four words leave the
  circuit, `pre_ptr` enters it as a public word passed as `arg0` (or as a record behind it), and
  the revert mux becomes `settled = ok ? post_ptr : pre_ptr` over pointers (the parts list grows
  only when `ok`). The Lean `entryCircuit` changes accordingly.
* **Meaning.** "`(status, ret0, fuel_out)` and `post_ptr` are what the book computes from the
  value at `pre_ptr` in the committed heap `H`; `H` extends the heap the previous statement named;
  the statement is settled once the pending openings are." With value semantics (below) the chain
  of statements composes into one evaluation.

### 3.2 Value semantics and the pointer-opacity invariant

Inside one proof, allocation is not fresh and unconstrained cells are free (V2-8) [R]. Across
proofs this is still sound for the state's meaning **if pointers are opaque**: a book obtains
pointers only from allocations, from reads and from its inputs, never by arithmetic on data.
Then by induction everything reachable from `post_ptr` is either reachable from the genesis state
or was allocated, with constrained contents, by some proof of the chain. A book that forges a
pointer (`ptr = data + k`) can reach a cell no proof constrained, and the statement would then
say something about free witness [I]. The books compute addresses (`ptr << 1`, `^ 1`, `+ 2`,
`pointer-link.md` section 7) [R] from pointers, which is fine; the invariant is about where
pointer *values* come from, and it is a typing property of the book that the Lean semantics must
state.

Freshness stays unobservable under value semantics (hash-consing is allowed), so V2-8 option D is
not needed for U1 [R for the argument in V2-8, I for the extension].

### 3.3 Lean

New in `PanZk/Zkvm/SemVmSem.lean` (stage 1 of `ZKVM_CONVERGENCE.md` names `evalBook` over an
`Arena`, `:154-156`) [R]:

```lean
structure Heap where cell : Addr → Word          -- total: what the commitments hold
structure StateRef where parts : List PartId; ptr : Word
def SemVm.evalBook (B : Book) (H : Heap) (e : Entry) (fuel : Word) : Outcome × Word × Word
def PtrSafe (B : Book) : Prop                     -- pointer values only from alloc/read/input
def Extends (H' H : Heap) (P : List PartId) : Prop -- H' agrees with H on the parts P

theorem semvm_chain_sound (B : Book) (hB : PtrSafe B) (tr : List Trace)
    (hacc : ∀ t ∈ tr, SemVm.Accepts B t)          -- per proof, links as hypotheses (LinksHold)
    (hext : ChainExtends tr)                       -- each proof's parts include the previous
    (hsettled : PendingDischarged tr) :
    ∀ t, (tr.get t).result = SemVm.evalBook B (heapOf tr) (entryOf (tr.get t))
```

with the lemma that `evalBook` over a heap depends only on the cells reachable from its inputs
(so evaluating over the final heap equals evaluating over each proof's heap). Falsifier: a
`PtrSafe`-violating book reads an unconstrained cell and two heaps that agree on every constrained
cell give different results.

### 3.4 What V2-8's options become

* **A (existential heap)** becomes the meaning *within* the genesis proof only; after genesis the
  heap is the committed one.
* **B (root-bound input, hash per node)** becomes the **edge** mechanism: import of a
  content-addressed structure (a Merkle state from chain or another party) and export of one.
  Inside a chain it is replaced by the committed heap.
* **C (public input part)** becomes the cheapest **genesis anchor** for small public initial
  state (verifier evaluates the part's extension itself, `O(n_in)`).
* **D (enforced write-once)** is unnecessary for U1; its counter idea returns only as the
  distinct-address requirement of U2 writes.
* **E (new): cross-proof heap.** Parts of earlier proofs' arenas as target parts, lag-one
  openings, accumulators for long-lived parts.

## 4. Costs

### 4.1 Measured unit costs

| quantity | value | source |
|---|---|---|
| arena link, transparent, `tree 10` (8,186 reads, arena ~`2^13` words) | 26-31 ms, of which row side 12-13 ms | `pointer-link.md` sections 3, 7 [R] |
| claim batch, `2^25` bits | 19.7 ms (13 claims), 26.6 ms (19) | `claim-batch.md` section 4 [R] |
| lane pass per claim, `2^25` bits | ~0.7 ms | same [R] |
| `BinPcs` open of one claim, `2^25` bits | 27-29 ms; opening ~120-220 KB | same; `pointer-link.md` section 3 [R] |
| Keccak sponge, hiding (`WordAndZkCo`), 512 instances | 281-384 ms, 625 committed words per instance | `hiding-sponge.md` section 3 [R] |
| Keccak-GKR + `BinPcs`, transparent | 200 ms for `2^8` perms, 401 ms for `2^10` (16 threads) | `compress.md` timings [R] |
| sheetpan recursive step | 45-53 s, 670 KB, verify 40 ms | session logs [R] |

**Stage 2 measurements [M]** (2026-12-11, bb2: AMD EPYC-Milan, 32 vCPU, load average 7-12 for
most points (one spike to 42); `DSIG_THREADS=8` unless marked; five reps per point, medians
quoted, minima within 10%; `--release` unless marked; the `test` profile was within 10% of
release everywhere). `link_cost link <cols> <w> <k..> <reps>` runs `PointerLinkCo::prove` on a
target part of `2^w` entries and one host of `k` reads, with no commitment (a prior table is
already committed), and reads the phase timers `DSIG_SLAB_TRACE=1` prints (`link/<phase>`);
`link_cost sponge` runs `KeccakSponge1BlockCo` (64-byte messages: one Merkle node) with commit and
opening. The first rep of each point verifies the link and checks every claim it returns against
the table.

The prover was then rewritten without its dense passes (2026-12-11, commits 1dee099e, e936f29f,
881f5d6d; `pointer-link.md` section 9; every proof byte unchanged). **Before** is the first
measurement; **after** was taken on the same box with load 12-16 against 1-3 for a same-day
re-run of *before* (`k = 256`), so the after-numbers are if anything pessimistic.

| quantity | 1 column (arena word): before → after | 12-column record (16-word slot): before → after |
|---|---|---|
| per entry of the part, per proof (`w = 14..22`, fit `a 2^w + c`) | **0.46 µs → 0.055 µs** (8.3x; R² 0.985; 1 thread 0.50 → 0.13 µs; `test` 0.50 → 0.065 µs) | **10 µs → 0.21 µs** (48x; R² 0.97, now linear; 1 thread 10.3 → 1.05 µs; `test` 0.22 µs) |
| of which `fold_shared` (the part's claim batch) | 0.32 µs → shared with the next row | 9.0 µs → shared with the next row |
| of which the part's lane values at `r` (`T_kc~(r)` and the batch's `m`, one strided lane pass) | 0.018 µs (`mle_eval`) → 0.009 µs | 0.13-0.16 µs → 0.06 µs (whole slot) |
| of which `M` (`part_columns` + `entry_table`) | 0.073 µs → inside round 0 | 0.61 µs → inside round 0 |
| of which the index sum-check | 0.040 µs → 0.035 µs | 0.033 µs → 0.044 µs |
| of which the target claim's lane pass in the prior table's batch | 0.016 µs → 0.012 µs | 0.10 µs → 0.10 µs |
| whole part, `w = 10 / 16 / 20 / 22` | 1.4 ms / 38 ms / 0.50 s / 1.95 s → 0.48 ms / 5.1 ms / 66 ms / 0.22 s | 5.8 ms / 0.39 s / 10.4 s / 41 s → 3.2 ms / 27 ms / 0.24 s / 0.84 s |
| per read (row side + host and pointer lane passes, fit in `k = 16..65536`, R² > 0.995) | 1.8-4.1 µs → 1.3-3.2 µs (`w = 10..22`) | 7.6-11 µs → 2.9-4.2 µs |
| peak RSS, `w = 16 / 20 / 22` (table included) | 44 / 173 / 643 MB → 41 / 83 / 297 MB | 119 / 872 / 3,358 MB → 86 / 338 / 1,313 MB (the table is 1 GB) |

| sponge, transparent, commit + coprocessor + opening | `2^6` | `2^8` | `2^10` | `2^12` instances | marginal (fit) |
|---|---|---|---|---|---|
| TurboSHAKE (12 rounds), µs per instance | 749 | 806 | 361 | **232** | 206 µs + 100 ms (R² 0.976) |
| Keccak-f (24 rounds), µs per instance | 1236 | 645 | 565 | **320** | 299 µs + 155 ms (R² 0.966) |
| TurboSHAKE, 1 thread | 621 | 548 | 528 | 523 | 521 µs + 6.5 ms (R² 1.0000) |

The sponge's per-instance cost still falls at `2^12` (a fixed ~100 ms of GKR rounds and opening
at 8 threads), so `2^12` batches are used below; the commitment and opening are 10-15% of it.
Peak RSS at `2^12` instances: 725 MB.

**Where the per-entry time went, and what changed.** Before, the link's per-entry work hardly
used the thread pool (8 threads 0.46 µs, 1 thread 0.50 µs) while the sponge did (523 → 232 µs),
and three passes were dense passes over a bit table written as field passes: `fold_shared`
computed a part's lane values one bit at a time with a branch, in one `par` chunk (20x the cost of
`lane_evals` on the same bits, and cache-hostile on 16-word slots: the superlinearity);
`part_columns` materialized every column as `BinExt` (2 GB of the 3.4 GB peak at `w = 22`, 12
columns); `mle_eval` re-read those columns. After: one strided lane pass over the part
(`lane_evals_strided`) serves both `T_kc~(r)` and the claim batch; `M` is never built (round 0 of
the index sum-check runs on the touched pairs and the words, and `M` folded at `r_0` is read from
the words through byte tables); the later rounds are SIMD pair products. What remains per entry is
the index sum-check's dense rounds 1.. (35-44 ns; field multiplications, slower on this EPYC than
on the M2: 8 ns per entry there), one lane pass over the part (9 ns per word column read) and the
target claim's lane pass in the prior table's batch (12 ns per word; for a record it reads the
whole 16-word slot, unused words included). That is the floor estimated before (~0.06 µs for one
column), reached.

### 4.2 Per-operation costs

* **Per read** (any table, own or prior): one pointer word committed, **1.3-3.2 µs** of row side
  (one column; 2.9-4.2 µs for a 12-column record; before the prover rewrite 1.8-4.1 and 7.6-11 µs)
  [M], no hash. Section 4.1 of the first draft
  inferred 1-1.5 µs from `tree 10` [I]; the measured number rises with `w` because the pointer
  has more chunks.
* **Per prior part read in a proof**: the index side over the part's `2^w` entries, the part's
  claim batch and its lane pass in the prior table's batch: **0.055 µs per entry** for a one-word
  part (66 ms per `2^20`-entry part per proof), **0.21 µs per entry** for a 12-word record part
  (17 ns per word) [M], after the prover rewrite; the first measurement, on the old prover, was
  0.46 µs and 10 µs. *Before any measurement* this note inferred "on the order of 1 µs per entry,
  ~1 s per `2^20`-entry part" from one `tree 10` profile row: 2.2x too high (one-word) and 10x too
  low (records) for the old prover, and **18x too high** (one-word) and 4.8x too high (records) for
  the current one.
* **Per accumulated claim**: one lane pass over the claimed segment (0.016 µs per 64-bit word at
  8 threads [M]; ~0.7 ms per `2^25` bits in `claim-batch.md`) and ~`(2n + 1) · 40` bytes of batch
  rounds (~2 KB at `n = 25`).
* **Per checkpoint opening**: one `BinPcs` opening per commitment (~30 ms, ~120-220 KB at `2^25`
  bits).
* **Lag-one**: zero extra openings; one more claim in the next proof's batch.

### 4.3 Against content addressing [M]

Reading `k` leaves of a hash tree of depth `d` costs `k d` sponge instances (twice that for a
write path): **0.23 ms each** transparent with TurboSHAKE, 0.32 ms with Keccak-f, in batches of
`2^12` at 8 threads (0.52 ms on one thread) [M]; re-measured with the rewritten `lane_evals` at
load 3-4: 0.26 and 0.34 ms. Hiding ~0.55-0.75 ms each [R, `hiding-sponge.md`]. A pointer-link read
of a prior part costs ~3 µs plus the part's pass `E(w)`. Crossover per proof,
`k* = E(w) / (d c_hash - c_read)`, transparent TurboSHAKE, 8 threads (before → after the prover
rewrite; after with `c_hash` = 0.26 ms):

| part | `d = 20` | `d = 25` | `d = 30` |
|---|---|---|---|
| one word, `2^16` entries | 8 → **1** | 7 → 0.8 | 6 → 0.7 |
| one word, `2^20` entries | 109 → **13** (Keccak-f 79 → 10) | 87 → 10 | 72 → 8.5 |
| one word, `2^22` entries | - | 337 → 35 | 281 → 29 |
| 12-word record, `2^16` entries | 85 → **5** | 68 → 4 | 57 → 3.5 |
| 12-word record, `2^20` entries | 2,240 → **47** (Keccak-f 1,620 → 35) | 1,790 → 37 | 1,490 → 31 |

On one thread hashing is 2.3x dearer and the link is not, so the crossovers halve (one word,
`2^20`, `d = 20`: 51). The first draft inferred `k ≈ 170` for a one-word `2^20` part at `d = 20`
(`k d · 0.3 ms ≈ 2^w · 1 µs`): measured 109 with TurboSHAKE and 79 with Keccak-f, so 1.6-2.2x
high, inside the 4x the stage-2 falsifier allowed. For 12-column records it was 13x low: that part
of section 4 was falsified, and the cause was the `fold_shared` pass above, not the protocol. The
index-side cost was linear in `2^w` for one-word parts (log-log slope 0.95-0.99 for `w = 14..22`)
and mildly superlinear for records (1.14), from cache behaviour of the same pass. After the
rewrite both are linear (R² 0.97-0.99 against `a 2^w + c`), and the crossover at a `2^20`-entry
one-word part is 13 reads, 13x below the first draft's inferred 170: a pointer link into a prior
part beats Merkle paths from about one read per `2^16` entries of the part (`d = 20`).

**Page size.** The hybrid pays per touched page `E(log2 P) + log2(N/P) c_hash`, with `E` the
measured per-part cost, which has a fixed part (round overheads, byte-table setup: 0.2-1 ms one
word, 2-5 ms for records), so the linear rule `P* = c_hash / (c_entry ln 2)` is only a guide.
Measured, TurboSHAKE, 8 threads, ms per touched page (median; records below `2^10` vary by up to
1.5x between reps at this load):

| page `P` | `2^6` | `2^7` | `2^8` | `2^9` | `2^10` | `2^11` | `2^12` | `2^13` | `2^14` | `2^16` |
|---|---|---|---|---|---|---|---|---|---|---|
| one word, `N = 2^20`, before | 3.49 | 3.36 | **3.29** | 3.30 | 3.71 | 4.9 | 7.7 | - | 11.0 | 39 |
| one word, `N = 2^20`, after | 4.31 | 4.10 | 3.81 | 3.63 | 3.07 | 3.06 | **3.04** | 4.04 | 3.58 | 6.16 |
| one word, `N = 2^30`, after | 6.90 | 6.69 | 6.39 | 6.22 | 5.66 | 5.65 | **5.63** | 6.63 | 6.17 | 8.75 |
| 12-word record, `N = 2^20`, before | 5.2 | 5.5 | **4.7** | 5.8 | 8.1 | 13.4 | 24.1 | - | 95 | 394 |
| 12-word record, `N = 2^20`, after | 8.7 | 8.5 | 8.6 | 9.1 | **5.8** | 7.1 | 9.4 | 10.8 | 15.6 | 28 |
| 12-word record, `N = 2^30`, after | 11.3 | 11.1 | 11.2 | 11.6 | **8.4** | 9.7 | 12.0 | 13.4 | 18.2 | 31 |

**Recommendation: pages of `2^10` entries** (one-word pages anywhere in `2^10`-`2^12`: within 1%
of each other; records `2^10`), for every `N` from `2^20` to `2^30`: the minimum does not move with
`N` (the `log2 N` term adds the same `c_hash` per level whatever `P` is). With Keccak-f the
minimum is the same. On the old prover the minimum was `2^8`; the first draft's inferred
`2^10`-`2^12` is where the rewritten prover lands. The curve is flat over a wide range: a
one-word page of `2^14` costs 18% more than the optimum, `2^16` twice. In hiding mode hashing is
2-3x more expensive and the balance moves to larger pages.

### 4.4 Against recursion [I]

A natively verified chain of lag-one proofs pays per step what one `sem_vm` proof pays today (one
opening) plus the prior parts' passes. Recursion (sheetpan) pays ~50 s per step to verify one
`BinPcs` opening in-circuit, and buys a constant-size statement. Accumulation does not remove that
in-circuit opening for a chain of *distinct* commitments; it removes it only with cross-commitment
accumulation (Arc/WARP/FACS: `O(λ)` Merkle openings per step, no fold rounds, perhaps 3-5x fewer
in-circuit hashes than a 208-query `BinPcs` verification), or with lattice folding.

## 5. Staged plan

Each stage leaves the tree working; transcripts and wire formats of existing provers change only
where named.

1. **Lean semantics, no code** (`SemVmSem.lean`: `Heap`, `StateRef`, `PtrSafe`,
   `semvm_chain_sound` with links as hypotheses). Falsifier: the `PtrSafe` counterexample of 3.2;
   a KAT running `evalBook` and Rust `execute` on a two-execution chain sharing an arena.
2. **Measure the cost law. Done (2026-12-11, section 4.1, `dsig-slab/examples/link_cost.rs`;
   `PointerLinkCo::prove` reports its phases under `DSIG_SLAB_TRACE=1`).** One-word parts: 0.46 µs
   per entry, linear in `2^w`; crossover 109 reads at `w = d = 20` against the inferred 170, inside
   4x. 12-word records: 10 µs per entry, superlinear, crossover 13x off, from `fold_shared`'s
   bit-at-a-time pass. The prover was then rewritten without its dense passes (prover only, proof
   bytes unchanged): 0.055 µs per entry (one word) and 0.21 µs (records), linear; crossover 13 reads
   at `w = d = 20`. **Page size: `2^10` entries** (`2^10`-`2^12` for one-word pages, within 1%),
   for `N = 2^20 .. 2^30`.
3. **Foreign claims and lag-one in `dsig-slab`.** `SlabVerifier` takes `priors` and `pending`,
   coprocessors may return claims on priors, `open_prior` makes one batch and one opening per
   prior. A two-proof chain of `WordAndCo` proofs where proof 2 opens proof 1's table. Falsifiers:
   a false pending claim rejected at proof 2's opening; a prior root swapped in the statement; a
   claim value absorbed after `γ`; a chain whose last proof is never closed reports unsettled.
   Lean: `lag_one_sound`.
4. **Prior target parts in `PointerLinkCo`.** `TableRef`, stable explicit placement. Falsifiers: a
   read of a prior cell with the wrong value; a pointer into an undeclared part; a prior part
   whose words differ from the committed ones. Lean: `PointerLinkParts`, the order falsifier.
5. **`sem_vm` cross-proof heap.** `StateRef` statement, `entryCircuit` without the root rows,
   two-proof tree-evaluator and Merkle chains, a compaction book. Falsifiers: a forged `pre_ptr`
   record; a replay against another prior root; a read of a retired part.
6. **Accumulators.** `ClaimAccumulator` per long-lived commitment, checkpoint openings. Lean:
   `accumulate_sound`. Falsifier: a false claim at step 3 of 10 is caught at the checkpoint and
   not before; a step that omits the accumulator from its batch is rejected.
7. **Hiding mode.** State tables with `[M || B]`, `PointerLinkZkCo` prior parts, the joint rank
   check across proofs, the re-commit window. Falsifier: with an all-zero blinding half the
   distinguisher of `two_witnesses_are_not_told_apart_by_their_finals` names the witness.
8. **Mutable state** where a book needs it: U2's write link with sorted addresses, or Twist
   `umem` roots as prior tables. Falsifier: duplicate write addresses produce an accepted false
   state unless distinctness is enforced (the test must show the attack first).
9. **Research.** Cross-commitment accumulation over the `BinPcs` RS code (WARP-style) for a
   recursive chain; OuterLab71 incremental re-commit for large weight tables.

## 6. Decisions for the owner

1. **Lag-one settlement.** A proof is final only when the next proof (or a close opening) opens
   its table. Acceptable as the default for chains, with an explicit close at every edge?
2. **State model for `sem_vm`.** Value semantics over a persistent write-once heap with
   pointer-opaque books (U1) as the default, Twist for books that mutate?
3. **Hybrid granularity.** Accept that large sparse state stays content-addressed above pages
   (`PrefixRadixUmem` shape), with the page size set by stage 2's measurement?
4. **Edge digests.** Which edges need per-record inclusion proofs (content-addressed roots) and
   which can take a `BinPcs` root plus an opening?
5. **Recursion.** Keep chains natively verified and wrap only at edges (sheetpan, OuterLab71), or fund
   cross-commitment accumulation for constant-size chain proofs?
6. **Hiding window.** How many proofs may read a hiding state commitment before it is re-committed
   (bounded by its blinding rank)?

## 7. What I am unsure of

* **The per-entry cost** was inferred at ~1 µs from one profile row; stage 2 measured it (section
  4.1): 0.46 µs for one-word parts (the inference was 2.2x high) and 10 µs for 12-word records (10x
  low), most of it in passes that read bits as field elements. With those removed it is 0.055 µs
  and 0.21 µs (the inference 18x and 4.8x high), at the estimated floor of the index sum-check plus
  the lane passes. What is left is open: the index sum-check's rounds after the first are dense
  field folds of `access` and `M`, and they now dominate (35-44 ns per entry on the EPYC, 8 ns on
  the M2). `access` stays sparse for `log2(2^w / k)` rounds; a prover that keeps `M` implicit for
  more rounds (byte tables of `eq(r_<i, .)`-scaled weights, `2^i` table reads per output) trades
  multiplications for table reads, which pays only where multiplication is slow. Not measured.
* **Sparse index sides.** I argued that a fresh evaluation of a committed table is linear in its
  size, so no sparse algorithm avoids the pass. A deferred-claim variant that never evaluates
  until the checkpoint (regime c) avoids the per-proof pass but not the index side's need for
  `M` on the access support; whether a Shout-style prefix/suffix decomposition gets the index
  side to `O(reads + 2^(w/d))` with a committed (unstructured) table I have not worked out.
* **Hiding accumulators.** Revealing one accumulator value per step spends blinding rank; a
  design that carries the value hidden (as a committed word of the reading proof) may remove the
  window, but it entangles two tables' blinding and I have not checked it.
* **Extraction with deferred openings.** The straight-line extractor of
  `StraightlineIvcReduction.lean` assumes every step's commitment is extractable at that step;
  with lag-one it is extractable one step later. I expect the argument to go through by shifting
  the decoding to the opening, but it is not checked.
* **Placement stability** touches every pointer width (`< 2^31` cons, `< 2^30` hash,
  `ZKVM_CONVERGENCE.md:117-119`); the table-id chunk eats address bits.

Literature relied on (abstracts read via Exa): Arc (Bünz, Mishra, Nguyen, Wang, ePrint
2024/1731), WARP (Bünz, Chiesa, Fenzi, Wang, ePrint 2025/753), FICS/FACS (Baweja, Mishra,
Mopuri, Shtepel, ePrint 2025/737), "Accumulation without Homomorphism" (ePrint 2024/474);
Hotwire and Twist/Shout as already cited in `pointer-link.md` and `twist.md`.
