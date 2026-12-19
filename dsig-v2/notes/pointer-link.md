# Pointer link: Hotwire's lookup link on the slab

`crates/dsig-slab/src/pointer_link.rs` (`PointerLinkCo`) proves that ports in the lanes of host
segments read records of a committed target, through committed one-hot pointers. A target is
`2^w` record slots with columns at fixed offsets, indexed (the arena: ports carry the address) or
not (the sponge's instance table: a port names only its values). It is the
lookup link of Hotwire (Dao, Thaler, Wambsgans, "Hotwire: Linking zkVM Tables without
Fingerprints", ePrint 2026/3226, sections 4 and 5.2), without the state link. The protocol and
its soundness argument are in the module documentation; this note records why it exists, what it
replaced, what it measured, and what is open.

## 1. Why

The semantic zkVM (`panzk/crates/panzk-zkvm/src/sem_vm.rs`) is a multi-table VM in Hotwire's
sense: one table per region, linked by three grand-product buses (`dsig-slab/src/channel.rs`) for
calls, arena reads and hashes. Over `GF(2^320)` the bus's soundness loss (linear in the number of
tuples) costs nothing, so Hotwire's headline (128-bit security without grinding) does not apply to
us. Its cost argument does. Profiling (`panzk-zkvm/examples/sem_vm_bus_profile.rs`,
`DSIG_SLAB_TRACE=1`) showed the grand products themselves at under 4% of proving, and the
apparatus around them at 40-51%: an arena read went region port -> `arena_chan` -> `arena_p`
bridge segment and its `SimdWordAndCo` -> `Wiring` copy -> `arena_q` query table -> `SelfShoutCo`.

With a pointer beside each port, the read is checked in place: no channel, no bridge segment, no
query table, no copy constraints.

## 2. What changed

* `PointerLinkCo` in `dsig-slab`, with the mirror one-hot check of Lemma 4.1 in characteristic 2:
  `e~(X) e~(1 + X) = prod_h X_h (1 + X_h)` holds as polynomials iff `e` is one-hot, so it is
  checked at the index side's own point `r`, as one degree-3 term of the row sum-check. It needs
  neither the odd-weight check nor the two-point orthogonality check (O) of `notes/twist.md`.
  Tests (`pointer_link/tests.rs`) include the attack the mirror term exists for: a weight-three
  low chunk `{k^1, k^2, k^3}` against an arena holding the port's value at all three cells, which
  satisfies the lookup identity exactly and is rejected at `RowFinal`.
* `sem_vm` transparent and OuterLab71 modes use it for every arena port of the entry and of each active
  region. Segments `arena_q` and `arena_p`, the arena channel and the arena wiring are gone; each
  host with arena ports has a pointer segment `p_entry` / `p{k}` (one word per lane and port).
  The two modes now share one coprocessor sequence (`prove_transparent` / `verify_transparent`).
  A transparent trace keeps an arena whenever an active host has arena ports, and
  `validate_shape` refuses an arena-less shape then: without an arena nothing would hold an
  enabled port to a cell (the channel used to, by having no receiver).
* Hash ports `(en, in[0..8], out[0..4])` are lookups into the `keccak` segment's instance records
  (8 `Input` words, 4 `Output` words in the upper half), one pointer per port in `q{k}`. The
  `hash_p` bridge, the hash channel and their wiring are gone; a transparent trace with active hash
  ports keeps a sponge table of at least two instances, and `validate_shape` requires it. A lookup
  has no coverage condition: the channel's multiset balance also demanded that every instance be
  read exactly once, which the region's semantics never needed.
* `Wiring` sum-checks only the blocks of the layout its constraints touch (item 4 of section 6).
* Wire and transcript: `SVM3` / `SVA3`, `panzk-zkvm/sem-vm/{binpcs,outerlab}/v3`.
* The hiding mode links both kinds of port with `PointerLinkZkCo` (`pointer_link_zk.rs`,
  section 4). Gone from it: `arena_q`, `arena_p`, `hash_p`, the arena and hash `ChannelZkCo`s, the
  bridge wiring, `SelfShoutZkCo` (still used by `slab_circuit.rs`) and `port_bridge_system`.
  The ZK sponge `WordSystem` is tiled at power-of-two instance stride (`tile_lanes`, same segment
  size) so its records sit at fixed offsets of a slot. Like the transparent modes, a ZK trace
  keeps an arena for active arena ports and a sponge of at least two instances for active hash
  ports. Transcript `panzk-zkvm/sem-vm/{zk,zk-oblivious}/v3` (the ZK proof has no wire format).

## 3. Measurements (2026-12-09, M-series Mac, `--profile test`)

`sem_vm_bus_profile tree 10` (3,071 activations, 8,186 arena reads) and `merkle 512`
(513 activations, 8,196 arena reads, 512 hashes), transparent `BinPcs` at `Classical128`:

| workload    | bus (before) | + arena link | + block Wiring | + hash link | verify (ms) |
|-------------|--------------|--------------|----------------|-------------|-------------|
| tree 10     | 1657         | 1333         | 985            | 968         | 9.9 -> 3.9  |
| merkle 512  | 1489         | 769          | 736            | 645         | 19.0 -> 6.2 |

Proof sizes: tree 684,225 -> 636,156 B; merkle 823,912 -> 627,142 B (table 2^25 -> 2^24 bits,
18.4M -> 12.7M used). What remains is the regions' constraint sum-check (`RaggedSimdWordAndCo`,
56-80% of proving), the Keccak GKR and the opening.

Arena reads cost 26 ms (tree) and 40 ms (merkle) in `PointerLinkCo`, against 175 ms and 313 ms
for SelfShout, the bridge and the channel. On the 4-step Merkle path of `sem_vm_v2` scenario 5 the
OuterLab71 opening went from 51,586 B to 46,638 B and the `BinPcs` opening from 221,750 B to 123,058 B.

## 4. The hiding link (`PointerLinkZkCo`, 2026-12-09)

**Design.** The transparent protocol's index side and row side become the two phases of *one*
masked sum-check over `(j: w, u: L, b: 1)` (`L` the most lane variables of any host; hosts are
embedded raggedly), of

    sum_k E_k(u)(1 + b) [ sum_p mu en (prod_i ra_i(j_i, u) M(j) + eq(j, 0) V)
                          + lambda eq(j, 0) sum_{p,i} alpha e_i~(s_i, u) e_i~(1 + s_i, u) ]

whose sum is the public `lambda sum alpha pi(s_i)`. Nothing passes between the phases: `rv`,
`access~(r)` and the host shares are never sent, so every coin (including `lambda`) is drawn after
the commitment and before the prover's first message, and the ordering attack the Lean lane found
on the transparent link (`PointerLinkSound.rust_order_attack`) has no counterpart. The mirror
check runs at its own point `s`, drawn up front, so its sum is public; the lookup part of a
weight-three forgery sums to exactly zero and only the mirror term rejects it (tested).

**What is revealed and how it is hidden.** The `b = 1` half has weight zero and holds, in every
committed factor, a blinding value `B` (the extension at a 9-variable point `sigma` of the final's
own 512-bit chunk of the uniform segment `{arena,hash}_blind`). The sum-check's finals are
`(1 + rho_b) data~ + rho_b c B`: per target column, and per port `en`, the coordinates and the
chunks at `r`, `s`, `1 + s`. One masked degree-2 sum-check over the whole table then reduces
`sum beta^i final_i` to one `Blinding::Table` claim, streamed word by word
(`WordStreamOracle`). Run-time checks: `rho_b`, `eq(r, 0)`, `eq(rho, 0)` nonzero and `eq(sigma, .)`
spanning `GF(2^320)`. Hosts are read on their data half only, so the link never touches a
`WordAndZkCo` segment's blinding quadrants; pointer segments need no blinding.

**Proved / not proved about hiding.** Nothing is mechanised. The argument is HVZK in the
interactive model with fixed coins, in the shape `Dsig.Crypto.ZkSpine` assumes: two masked
transcripts whose claims and final values are functions of the revealed values, and revealed
values that are linear forms in the table each with fresh uniform bits (block-triangular: the
blind chunks for the finals, the sparse prefix for the table claim). The finals are not spine
claims, so their joint span is this coprocessor's own run-time check, not `check_regions`
(as for `WordAndZkCo`'s finals). Not shown: zero knowledge after Fiat-Shamir, the salted Merkle
layer, and the joint rank of the table claim with the other coprocessors' table claims beyond
what `sparse_table_blinding_holds` checks at opening. The hiding test
(`two_witnesses_are_not_told_apart_by_their_finals`) checks a concrete distinguisher only: with
the public point, neither witness's unblinded finals match a proof, and with an all-zero
blinding segment the same distinguisher names the witness.

**Measurements** (`sem_vm_bus_profile <tree|merkle> zk <n>`, `Everyday80`, `--profile test`,
same machine as section 3 but shared, load average 18-26, so +-15%):

| workload    | prove before (ms) | prove after (ms) | link(s) after (ms) | verify (ms)        | proof (B)               |
|-------------|-------------------|------------------|--------------------|--------------------|-------------------------|
| tree 10     | 8648              | 5012, 4766       | 55, 53             | 111.8 -> 102.8     | 892,302 -> 847,086      |
| merkle 512  | 26915             | 13169, 10952     | 562+227, 97+44     | 770.6 -> 682, 616  | 1,260,630 -> 1,193,166  |

Before, the arena `ChannelZkCo` took 3642 ms (tree) and 8327 ms (merkle) and the hash one 7812 ms,
plus `SelfShoutZkCo` (34 / 55 ms) and the bridge segments' `WordAndZkCo`s. Mask-bank slots
2607 -> 1495 (tree) and 3435 -> 1556 (merkle); spine claims 9 -> 6 and 11 -> 7.

**The exec channel's linear sum-check** (done 2026-12-09). After the links, the exec `ChannelZkCo`
was most of hiding-mode proving (4.3-10 s). Its final linear sum-check built one `BinExt` per table
bit for the weight and, after round 0, one per pair of bits for the table. The weight is nonzero
only on the ports' rows, so it is now word entries (`ChannelWeights`: a row's weight `c_u eq(z, r)`
as the coefficient, `beta` or `beta^2 alpha^(t+1)` times the bit basis as the 64-bit profile,
split in two profiles for a tuple word that straddles two words) streamed by `WordStreamOracle`.
The oracle has a constant-time mode for it (`new_ct`): masked sums over a word's bits instead of
byte lookups, no skipping of zero words or of `m`'s zero tail, CPU dense phase, so the channel's
"no branch on witness bits" property holds as before. The round messages are the same: a
`ChannelZkCo` proof with aligned and straddling ports hashed identically before and after, the
sem_vm proof sizes are unchanged, and the label stays `channel-zk/v2`. Same machine, load average
28-63 (heavier than the runs above):

| workload    | `ChannelZkCo` (ms) | hiding prove (ms)      | verify (ms)   |
|-------------|--------------------|------------------------|---------------|
| tree 10     | 5412 -> 74, 72     | 5913 -> 528, 503       | 137 -> 98     |
| merkle 512  | 9875 -> 113, 114   | 12482 -> 1830, 1789    | 645 -> 616-636 |

Hiding mode on `merkle 512` is now led by the Keccak sponge's `WordAndZkCo` (0.9-1.7 s), then the
batch and the links. The transparent `ChannelCo` has no table-sized step (its column sum-check
runs per port over `2^row_stride_vars` columns): 29 ms of `tree 10`'s 965 ms, 3.5 ms of
`merkle 512`'s 673 ms.

## 5. Calls and returns through pointers (design, 2026-12-09)

The exec bus balanced, as multisets, the 8-word tuples
`(region, call_id, arg0, arg1, fuel_in, ret0, fuel_out, status)` that callers emit (the entry's
root call and every enabled subcall port of every region lane) against the tuples activations
receive (every enabled region lane). The proposal on the table was Hotwire-style two-way
pointers: each enabled subcall port points at its callee activation, each activation points back
at its caller, the two maps are checked to be mutual inverses, and the call and return tuples are
read through them. That makes the matching a bijection. This design uses less: **one lookup per
caller port** of the whole 8-word record `(en, region, arg0, arg1, fuel_in, ret0, fuel_out,
status)` in the union of the region tables, through a one-hot pointer beside the port. No
back-pointers and no inverse check. (Until 2026-12-11 the record also carried a `call_id`.)

**Why a lookup is enough.** `PanZk.Zkvm.ActivationChannel.proc_activation_trace_sound` assumes
call balance, return balance, unique `(region, callId)` across activations, and every
activation's local validity (`TreeExec`, including the fuel descent `subFuel < bound`). Its proof
uses the balances only through `Perm.subset`, one direction each:
* every subcall message `(callee, subId, arg, subFuel)` is the call message of some activation `b`;
* every consumed return `(callee, subId, ret, retFuel)` is the return message of some activation `b'`;
* likewise the entry call and the final return.

`hUniqueId` exists only to prove `b = b'`, gluing the call to the return because they travel
as separate messages. sem_vm never separates them: one record carries both halves.
A lookup of the whole record gives one activation `b` with `b.region = callee`, `b.arg = arg`,
`b.fuelIn = subFuel`, `b.ret = ret` and `b.fuelOut = retFuel` at once. The theorem's strong
induction on `fuelIn` then runs unchanged: `b` is enabled (the record's `en` column is `!0`), so
`b` satisfies its region's constraints, and `b.fuelIn = subFuel < a.fuelIn` (the region's
`fuel_out <= fuel` borrow scan and `cost >= 1`). So `(ret, fuel_out, status)` of every enabled
lane, and the entry's final return, are `evalProc` of the lane's call. Nothing uses
multiplicities.

**No call ids.** Nothing in the argument reads a call id: `b`'s outputs are `evalProc` of `b`'s
`(region, arg0, arg1, fuel_in)`. Uniqueness is not structural: no inverse map is checked. Two
callers whose records are equal in every column read the same lane and both receive the correct
result; a caller whose record no enabled lane holds is rejected
(`sem_vm::tests::exec_link_rejects_forged_swapped_and_dropped_calls`).

**The argument does not use the arena.** Arena values are fixed by the committed table and read
through their own link, so `evalProc` here is the semantics *relative to that arena*. The arena is
not enforced write-once and not tied to `pre_root` (`ZKVM_INVENTORY.md`). That is a separate,
open gap; nothing above depends on write-once.

**What the multiset added and what it costs to drop.**
* *Phantom activations* (an enabled lane no caller reads): the multiset rejected them; the lookup
  accepts them. They are harmless. A phantom lane satisfies its region's constraints, so by the
  same induction its outputs are `evalProc` of its own inputs, and nobody reads them. Its arena and
  hash ports only read (lookups), so it changes nothing that another lane reads.
* *Two callers reading one activation* (equal records): accepted, harmless for the same reason.
  The two calls are the same deterministic call.
* *Dropped calls, forged returns, swapped returns* (a caller whose record no enabled lane holds):
  rejected by the lookup.
* *Activation counts*: the multiset tied the number of enabled lanes to the number of calls. Nothing
  public depends on that count. The transparent statement's activation counts are layout sizes, and
  the oblivious envelope hides them.

The cost is about what the arena and hash links cost: one pointer word per subcall port and lane,
and one target lookup. No back-pointer column has to be added to the Lean region books, and
there's no second link for the inverse.

**A target made of parts.** `callee` is a word in the lane (dynamic dispatch), so a port must be
able to read any region's lanes. `LinkTarget` becomes a list of *parts*, each a segment of
`2^w_k` records of `2^s_k` bits with its own column offsets (one region's lanes: `s_k = 6 +
word_vars`, columns at the region's `en`, `region_id`, ... words). The parts are placed at aligned
offsets of one entry space of `2^w` slots, largest first. Entries of no part read as all-zero
records (plus `idx(j)` for an indexed target). The exec record's `en` column is `!0` on every
enabled lane and on every enabled port, so no enabled port can match a gap. A region segment is then both a host (its
subcall ports) and a target part (its lanes).
* Index side: `T_c~(r) = sum_k eq(r[w_k..], first_k >> w_k) T_c,k~(r[..w_k])`. The prover sends one
  value per part and column, and each part's claims are batched on its own segment.
* Hiding link: one revealed final per part and column, each blinded by its own chunk of `blind_seg`.

The arena and the sponge are one-part targets. The arena's records are pairs (cons cells, two
words, entry `p` = cell `p`, indexed by the cell number), so an address outside the arena
matches no entry (`sem_vm::tests::arena_link_refuses_a_cell_outside_the_arena`).

**What the region books give.** They pin `region_id`; a lane's `en` is a mask, and a call port
whose `en` has bit 0 set has `en = !0` in a lane whose `en` is `!0`
(`SemVmFuelDescent.books_call_en`). Mechanising the
lookup version of `proc_activation_trace_sound` (subset hypotheses, one combined record, no
`hUniqueId`) is a Lean task; it is listed in section 6.

**Done (2026-12-09).** `LinkTarget` has parts (`TargetPart`, `LinkTarget::placement`) in both
links (labels `pointer-link/v3`, `pointer-link-zk/v2`). `sem_vm` runs `LinkKind::Exec` in every
mode; `build_channel_ports` and the exec `ChannelCo`/`ChannelZkCo` use are gone (wire `SVM4` /
`SVA4`, transcripts `.../v4`).

Tests:
* `sem_vm::tests::exec_link_rejects_forged_swapped_and_dropped_calls`. Each lie is made in the
  lanes' inputs, so every lane stays valid for its region (the test checks each lane's rows). The
  exec link is then proved on its own as well as in the full proof.
  * Rejected: a forged return, a swapped return value, a dropped activation (the callee lane run
    disabled).
  * Accepted: a phantom activation in a padding lane.
* `sem_vm_v2` scenario 9: a dropped activation in ZK mode is rejected by `exec_link`.
* Scenarios 7 and 8: the oblivious silhouettes compare `exec_link`.

Measurements (`sem_vm_bus_profile`, two runs each, load average 21-30). Every component the change
did not touch (regions, sponge, commit, batch) ran 1.3-1.45x slower than in the before runs (load
24-31), so compare with that factor in mind:

| workload        | exec before (ms)  | exec link after (ms) | prove (ms) before -> after | proof (B) before -> after |
|-----------------|-------------------|----------------------|----------------------------|---------------------------|
| tree 10         | `ChannelCo` 28.7  | 38.3, 40.9           | 965 -> 1240, 1355          | 628,616 -> 620,397        |
| merkle 512      | `ChannelCo` 3.5   | 11.1, 10.9           | 673 -> 900, 937            | 622,132 -> 618,877        |
| tree zk 10      | `ChannelZkCo` 72  | 55.6, 55.6           | 503 -> 662, 654            | 847,086 -> 829,382        |
| merkle zk 512   | `ChannelZkCo` 114 | 53.7, 55.9           | 1789 -> 2324, 2334         | 1,193,166 -> 1,177,574    |

* **Transparent:** the link costs about what the channel did on the tree (29 ms at equal speed)
  and a few ms more on the 513-activation Merkle path. Its proof is half the channel's
  (12,636 B against 24,229 B on the tree).
* **Hiding:** the link is half the streamed channel's time once normalised. The proof shrinks by
  12-18 KB, and the mask bank shrinks from 1495 to 968 slots on the tree and from 1556 to 1142
  on the Merkle path.
* **The ZK arena link** now runs first among the table-streaming coprocessors. It reads about
  85 ms where it read 48: it pays first-touch page faults on the word tables, which the exec
  `ChannelZkCo` used to pay. The sum of the two link-phase runs (141 ms) is below the scaled
  before-sum (about 160 ms).

## 6. Open

1. **Lean.** The pointer link is a PIOP in Rust with no mechanized soundness. The obligation is a
   `Dsig/Piop/PointerLink*.lean` in the style of `Twist*.lean`: the mirror lemma over a field of
   characteristic 2, the batched one-hot check, and the lookup link over the Rust's exact
   compressions.
2. **Zero knowledge** (done 2026-12-09): section 4. Remaining: (a) a Lean model of the hiding
   link (the soundness of the combined sum-check, and the hiding argument above as a
   `ZkSpine` instance whose finals are coprocessor-internal linear forms); (b) the exec
   `ChannelZkCo`'s dense linear sum-check (done, section 4); (c) the Lean emitter
   still writes `port_bridge_{3,13}.wprog` (`SemVmRegionsEmit.lean`), which nothing in Rust loads
   now; (d) `SelfShoutZkCo` remains for `slab_circuit.rs`.
3. **The hash bus** (done 2026-12-09): see section 2. It used multi-column records rather than
   Hotwire's aligned block windows (section 2.3), since the sponge's columns sit at fixed offsets
   of an instance's slot and in two halves of the segment.
4. **`Wiring` was dense** (done 2026-12-09). It allocated one `BinExt` per table bit and
   sum-checked the whole table however few constraints it had: 410 ms of the tree's 1333 ms while
   pinning a handful of entry words. It now sends one partial sum per touched block of the
   layout's cover and runs one sum-check per block (`wiring.rs` module docs): 0.1 ms on the tree,
   36 ms (from 184 ms) on the Merkle path, then 0.07 ms once the hash bridge left.
   `WiringZk` keeps the whole-table masked sum-check. Lean: `Dsig.Spine.Wiring` still models the
   single whole-table sum-check; the per-block form (partial sums that add to the target, then
   `sumcheck_sound` on the block whose sum is false) is open.
5. **Mirror elsewhere.** `dsig-twist`'s wide digits (identities (S) + (O)) and `SelfShoutCo`'s
   `Base4` zero-check could use the mirror identity at their existing points.
6. **Reading through pointers** (Hotwire section 2.4) and running the row side inside the
   regions' constraint sum-check: measured and decided against at today's shapes (section 7).
   The regions' sum-check itself is now 5-23% of transparent proving instead of 56-80%.
7. **The exec bus** (done 2026-12-09): section 5, as one lookup per call port, not two-way
   pointers. Lean: `proc_activation_trace_sound` with `Perm` replaced by the subset hypotheses
   the lookup gives, one combined call/return record, and no `hUniqueId` (a corollary of the
   existing proof, which uses only `Perm.subset`); and the multi-part target in the PointerLink
   Lean files (`T~(r)` as the selector-weighted sum of the parts).

## 7. The regions' constraint sum-check (2026-12-10)

**Where the time went.** `RaggedSimdWordAndCo` took 745 ms of `tree 10`'s 961 ms (load 14). With
phase timers (load 22-32): evaluating the rows' `A`, `B`, `C` words 2 ms, the inner sum-checks
14 ms, and the outer zerocheck everything else: round 0 over a `2^24`-entry `eq` table (a quarter),
unpacking three `2^23`-entry field tables and a second `eq` table (a third), rounds 1-23 folding
them (the rest). The outer zerocheck ranges over `64 * 2^row_vars * 2^lane_vars` points
(`eval_tree`: 104 rows padded to 128, 2048 lanes, so `2^24`). Its cost follows rows and lanes,
not committed words.

**What the lanes hold.** `eval_tree` uses 122 of its 128 words. Copies of values another table
holds: the two `cons_read`s' `fst`/`snd` (4 words, arena) and the four subcall ports'
`call_id, ret0, fuel_out, status` (16 words, the callee's record). `merkle_while_step` uses 96 of
128: 12 arena values (two `cons_read`s, two `hash_read`s), the 4 hash outputs, the subcall's 4
words. Everything else is computation. No row copies a value; the rows that exist because of
ports compute addresses (`ptr << 1`, `^ 1`, `+ 2`, the range row: 3 per `cons_read`, 5 per
`hash_read`), and every constant is a row (10 of `eval_tree`'s 104).

**Read-through: not done.** Reading a port's value through its pointer removes the value's
committed word, not a row: the constraints still consume the value. `eval_tree` would use 102
words and `merkle_while_step` 76, both still padded to 128 per lane, so the commitment, the
opening and the outer zerocheck (rows x lanes) would not move; the links would lose one
coordinate per value in their row tables, a few microseconds. It would cost new Lean region
circuits (a value word that is not committed, constraints that take `T(sigma)`), their soundness
theorems and a protocol change. It pays when it removes rows or takes a lane's words under a
power of two, and neither happens in these books.

**Row side inside the regions' sum-check: not done.** A link's row side is a degree-`(d + 2)`
sum-check over a host's lane variables: 12-13 ms of the tree's 29 ms arena link (2048 lanes, 6
ports, `d = 4`), the exec link likewise. Inside the regions' zerocheck its summand would still
be evaluated at every lane pair at that degree, so the work stays. What would go is the link's
own 11 rounds (about 2.6 KB per host of a 600 KB proof) and one `2^24`-bit `fold_shared` pass per
host (3.4-4.4 ms), for a transcript that binds the link's row point to the regions' lane point
and a new Lean model of the link. Not worth it now.

**Done: the six bit rounds in `GF(2)`** (`word_ops.rs`, "The outer zerocheck" section). Every word
coprocessor's weight splits as `E(j, row) = eq(tau_j, j) e(row)`, `j` the six bit-in-word
variables bound first. A product of two multilinear polynomials has degree at most 2 in each
variable, so in the basis `1 + r`, `r`, `r (1 + r)` it is `sum_{v in {0, 1, inf}^6} L_v(r) A(v)
B(v)`, where `A(v)` is a bit (at an `inf` coordinate the XOR of the two halves) and `C`, being
multilinear, has no `inf` terms. So one pass over the rows builds 729 field sums
`acc[v] = sum_row e(row) (A(v) B(v) + C(v))` by additions alone (64 rows at a time: a 64 x 64 bit
transpose, the `{0, 1, inf}` butterfly, an 8-bit subset-sum table of the rows' weights), and the
six round messages come from those sums (the small-value sum-check of Bagad, Dao, Domb and
Thaler, ePrint 2025/1117, in characteristic 2). The words are then read once at `(r_0 .. r_5, row)` and
the remaining rounds fold dense tables. One engine (`bit_round_sums`, `bit_round_evals`,
`unpack_rows`, `folded_round_evals`, `prove_outer_zerocheck`) serves `WordAndCo`, `SimdWordAndCo`,
`RaggedSimdWordAndCo` and the hiding `WordAndZkCo`; the three earlier implementations are gone.
The SIMD inner collapse folds lanes 64 at a time through the same transpose (`fold_lanes`).

The change is the prover's alone: the messages are the old algorithm's, bit for bit (a
side-by-side test against the old ragged prover, and proof digests of `SimdWordAndCo`, block
`WordAndCo`, `WordAndZkCo` and every hiding `sem_vm` proof, identical before and after). No
transcript, label, wire format or Lean artifact changed.

Same-load A/B of the outer zerocheck alone, messages asserted equal:

| shape                                   | old (ms)   | new (ms) |
|-----------------------------------------|------------|----------|
| `w = 24` (`eval_tree`, 128 x 2048)      | 732, 619   | 29, 30   |
| `w = 23` (`merkle_while_step`, 128 x 1024) | 310, 399 | 16, 32   |

`sem_vm_bus_profile`, `--profile test`. Other lanes landed the slab's claim batch and changes to
the sponge and the hiding opening during this work, so the totals mix their changes with this one;
the regions' rows are this change's:

| workload      | before: regions / prove (ms, load)          | after: regions / prove (ms, load 22-30) |
|---------------|---------------------------------------------|-----------------------------------------|
| tree 10       | 745 / 961 (14); 1442, 1554 / 2295, 2342 (22-32) | 36, 48 / 180, 212                    |
| merkle 512    | 805 / 2360 (56)                             | 19, 16 / 285, 329                       |
| tree zk 10    | r0 493 / 1393 (60-68)                       | r0 146, 171 / 696, 659                  |
| merkle zk 512 | r0 220, sponge 2328 / 4554 (60-68)          | r0 72, 61, sponge 531, 629 / 2183, 2737 |

**What remains.**
1. *The hiding mode's inner sum-check.* The regions (and the sponge) in the hiding mode are
   `WordAndZkCo` on a `tile_lanes` system, whose inner sum-check streams the whole segment
   (`tree zk 10`'s `r0`: six streamed rounds of about 8 ms, then dense rounds over `2^19` words).
   On a tiled system the data half's weight is `eq(r_inst, inst) W_template(j, word)`, so a prover
   can run the rounds over `(j, template word)` on the lane-folded table (`2^(6 + s)` entries,
   `fold_lanes`), the instance rounds on the `2^lv` per-instance values, and stream only the
   blinding half (`3 * 2^mv` words, which then sets the floor). Same messages, prover only.
2. *The links' row sum-check* runs through the generic `prove_multivariate_with` at degree
   `d + 2` over `1 + np (1 + nc + 2 d)` tables (67 for the tree's arena host): 12-13 ms per
   2048-lane host. A kernel specialised to its summand would cut it.
3. Transparent `tree 10` is now spread out: commit 32, regions 39, arena link 31, exec link 32,
   claim batch 22, opening 29 ms.
4. Read-through becomes worth it for a book whose ports carry copy rows or whose value words take
   a lane over a power of two.

## 8. Lean model of multi-part targets and of the exec link (2026-12-10)

Files: `dsig-v2/lean/Dsig/Piop/PointerLinkParts.lean`, `panzk/lean/PanZk/Zkvm/ExecLookup.lean`,
`panzk/lean/PanZk/Zkvm/SemVmFuelDescent.lean`.

**Defect (fixed, see below): the hiding exec link read lanes no region constrains.**
`exec_parts(.., zk = true)` gave region `k` a target part of `2^(max(lv + wv, 6) - wv)` lanes, the data half of its
`WordAndZkCo` segment. The tiled system (`WordSystem::tile_lanes(lv)`) constrains the first
`2^lv` only. The words past them are zero in the honest witness (`WordAndZkCo::fill`) and bound
by nothing: no row reads them, and `build_zk_wiring` pins none. Whenever `lv + wv < 6`
(`ExecLookup.zkPartVars_gt_iff`), a prover writes any record with `en = 1` in a free lane, and a
call port reads it.
* The condition is common. Nine of the 21 book regions have 17 to 26 words (`wv = 5`), so any of
  them run exactly once (`lv = 0`) has one free lane. Examples are `leaf_transform`,
  `contract_*`, `guarded_op`, `branch_even` and `branch_odd`.
* Counterexample (`branch_even_zk_part_has_free_lane`, `tooth_unconstrained_lane_forges`): take
  `oblivious_branch_and_loop` with an even `arg0`. `dispatch` (71 words) calls `branch_even`
  (17 words) once. In the hiding exec target, `branch_even`'s part holds 2 lanes.
  * Lane 0 of `branch_even` is the honest activation.
  * Lane 1 is free. The prover writes `(en 1, region 1, arg0, arg1, fuel_in F', ret0 999,
    fuel_out F', status 0)` there.
  * `dispatch`'s first call port holds the same `(ret0, fuel_out, status)` oracle words, with its
    pointer at the free lane's entry. Each region circuit holds, every lookup holds, and the entry returns a
    value computed from `999` instead of `arg0 + 0x1111`.
  * The transparent and OuterLab71 modes use `lanes = lv` and are not affected.
* **Fixed 2026-12-11.** `exec_parts` gives every part exactly the `2^lv` constrained lanes, in
  every mode. A part may be smaller than its segment's lane space (`TargetPart::fits` only asks
  `seg.vars >= s + w`; the column points read the first `2^lv` lanes of the data half). Hosts keep
  the data-half geometry: a port in a free host lane only reads, and no part includes it.
  Hiding transcripts are `panzk-zkvm/sem-vm/{zk,zk-oblivious}/v6`.
* Regression test: `sem_vm::tests::a_hiding_call_cannot_read_an_unconstrained_lane`, through a
  tamper hook on the hiding prover (`prove_zk_with_shape(.., tamper)`). The forger plants the
  record in `branch_even`'s second lane, re-runs `countdown_loop` honestly on the forged argument
  so every lane satisfies its region, and claims the resulting (false) statement. Before the fix
  the proof verified; after it the verifier refuses at `exec_link`.
* The same question for the other hiding targets: the sponge part has exactly the `2^lh` tiled
  instances, all constrained; the arena is free witness by design (section V2-8 of
  `panzk/docs/DRIFT_LEDGER.md`).

**Multi-part targets (`PointerLinkParts`).**
* The Rust placement (a stable sort by decreasing `w_k`, then a running sum) has three
  properties: every offset is a multiple of its part's size, the intervals are disjoint, and they
  fit in `2^w` (`rust_placement_sound`; `rust_placement_example` checks the order on concrete
  sizes).
* The verifier's selector formula is the extension of the summed table (`mle_entryTable`).
  `entry_table`'s `M(j)` is the compressed record of the covering part, or of the all-zero record
  in a gap (`entryTable_eq_coord`).
* The per-part lookup conclusion follows: a port reads `rec k u` when `σ = first_k + u`, and the
  zero record in a gap (`parts_lookup_rejects`).
* Falsifiers:
  * placed smallest first, the selector formula evaluates a table other than the summed one
    (`misaligned_selector_wrong`);
  * overlapping parts XOR into one slot, and a port reading `x ^ y` passes against records `x`
    and `y` (`overlap_xor_forges`);
  * a gap passes any all-zero port (`gap_zero_port_passes`).
* Chunk boundaries do not interact with part boundaries: `pointer_product` is over the global
  index `σ`.
* Transcript order, transparent link: the part values `t_vals` are absorbed after the index
  sum-check fixes `r`. Each part's claim batch draws its `β` after them, and `λ, λ2` come after the
  shares, as before (`lambda_separation`).
* Transcript order, hiding link: every coin is drawn before the prover's first message, and
  multi-part adds only finals after the sum-check.
* No new ordering issue.

**Calls and returns as lookups (`ExecLookup`).** `exec_lookup_sound`:
* Hypotheses: every enabled lane runs its region body, with each call answered by one full
  record and strict fuel descent. Every record that an enabled lane's call reads is the record of
  an enabled lane satisfying its region.
* Conclusion: every enabled lane's `(ret, fuel_out)`, and the root's, is `evalProc` of its call.
* No call ids, no multiplicities. Phantom lanes are allowed (`tooth_lookup_phantom_lanes`). The lookup refutes the return swap that the balanced
  multisets accepted (`tooth_lookup_rejects_swapped_returns`).
* Strict descent is load-bearing (`tooth_equal_fuel_cycle_forges`: a lane at equal fuel reads its
  own record and returns anything).
* `exec_port_reads_lane`: a port whose `en` value is nonzero never reads a gap, and reads a
  constrained lane exactly when every part has no more lanes than its region constrains. That is
  the hypothesis the hiding mode breaks.
* `en` is a full word in both places, a mask:
  * The port's `en` is its enable `ok & cond`, a mask; with bit 0 set it is `!0`, and so is its
    lane's `en` (`SemReg.compile_call_en`, `SemVmFuelDescent.books_call_en`).
  * The lane's `en` is a mask (the preamble row `en = en sar 63`).
  * The gap protection needs a column that no enabled port can set to zero: `en = !0`.
* Semantics are relative to the committed arena: a book's semantics (`SemVmRefine.BookSem`) is
  over any heap the arena ports agree with. It is not bound to `pre_root` or write-once (drift
  V2-8).

**What an accepted trace means (`SemVmRefine`, 2026-12-11).**
* `evalSrc`: a source program's meaning, a pure function of `(arg0, arg1, fuel_in)` and the
  replies to its queries (calls, arena reads, allocations, sponge instances), returning
  `(ret0, fuel_out, status)` and the log of queries with their replies.
* `compile_refines`: for every source program, every assignment satisfying its compiled circuit
  with `en = !0` is an evaluation: the lane's `ret0`, `fuel_out`, `status` words are the
  evaluator's on the replies its enabled ports hold, and its log is exactly those ports in order.
* `ExecLookup.exec_lookup_derives`: the exec link argument for any record type and any relational
  region semantics; `exec_lookup_lane_sound` (`TreeRun`, `evalProc`) is now its deterministic
  instance (`derives_evalProc`).
* `book_sound`, `entry_sound`: if every lane satisfies its circuit, every enabled exec port's
  words are a lane's record, every enabled arena port reads one heap, and every enabled hash port
  is a sponge instance, then every enabled lane's and the entry's record derives in the book's
  big-step semantics. The semantics is a relation: an allocation may return any cell holding its
  pairs, so there is no `evalProc` to equal.
* The ports these hypotheses name are the ones Lean emits (`SVB3`, `SVE1`) and Rust loads.
* Teeth: `tooth_book_sound_satisfiable` (a two-lane trace meets every hypothesis),
  `tooth_heap_load_bearing` (a lane reading `999` where the heap holds `0` satisfies its circuit
  and is outside the semantics).

**Strict fuel descent in the regions (`SemVmFuelDescent`).**
* `SemReg.compile_calls_fuel_strict`: for any source program, any `1 ≤ cost`, and any
  assignment satisfying its compiled circuit, every call port whose `en` has bit 0 set has
  `fuel_in <` the lane's `fuel_in`.
* `books_fuel_strict` applies it to all 21 regions of the seven books.
* The compiler's invariant `SemReg.Inv` is kept by every operation (`SemReg.good_step`); only a
  call and a trap change the running `ok`, status and fuel.
* `cost ≥ 1` is load-bearing (`tooth_cost_zero_no_descent`). Rust checks the book's `cost` field,
  and for Lean-emitted books that field and the circuit's constant come from the same `SemSrc`.

**Still open.**
* Composed 2026-12-17 (`PanZk.Zkvm.SemVmLinks`, `SemVmLinkChecks`): every link is built from the
  compiled regions' ports and a committed trace, the heap is the committed arena and the sponge
  the committed sponge tables, and `trace_sound` says the lanes are in the book's semantics or
  some link's defect (`rowsDefect`, `groupDefect` of a region's static links, `alignedVal`, on those
  same links) is zero on at most `coins / |S|` of its coins. What is still a hypothesis or another
  layer's: that an accepting verifier means the defect is zero at its coins (the links'
  sum-checks, claim batches and the opening), the one-hot check of the pointer chunks, the region
  circuits' own coprocessors, and the sponge coprocessors (`trace_sound_real` names them).
* The masked sum-check's soundness and the hiding argument are not modelled.

## 9. The prover reads the target as bits (2026-12-11)

`state-across-proofs.md` stage 2 measured the link per entry of a target part (`link_cost`, bb2):
0.46 µs for a one-word part and 10 µs for a 12-column record, most of it in passes that read bits
as field elements. Three commits rewrote the prover side of both links; the verifier, transcripts,
labels and wire formats did not change.

* `fold_shared` (a part's or a host's lane values at the shared point, for its claim batch) was a
  bit-at-a-time loop in one `par` chunk. It is `dsig_binfield::pcs::lane_evals_strided`: the
  `BinPcs` lane pass, generalized in place to rows of several interleaved words (a record slot, a
  host lane). `lane_evals` is its one-word case.
* `part_columns` (every column materialized as `BinExt`, 40 bytes per word) is gone. `T_kc~(r)`
  comes from the part's lane values at `r`, which the transparent link's claim batch then reuses,
  so a part is read once after the index sum-check. The hiding link, which has no batch on the
  part, reads only the columns' words (`column_values`): reading whole slots made its `sem_vm`
  links 5-10% slower until that change.
* `M` is never materialized (`EntryWords`). Round 0 of the index sum-check runs over the pairs
  `access` touches (at most one per enabled port) and reads their entries through byte tables of
  `gamma_c eq(tau_b, .)`. `M` folded at `r_0` is read from the words through tables scaled by
  `1 + r_0` and `r_0`. Later rounds are SIMD pair products. The hiding link's entry rounds share
  this.

**Gates.** Keccak digests of `PointerLinkCo` and `PointerLinkZkCo` proofs with their openings
(`link_cost digests`) on four fixtures: an indexed one-word target with a zero-lane host,
12-column records, a multi-part indexed and a multi-part record target. They are identical before
and after, on the M2 and on bb2 (the GFNI byte-table path). `sem_vm_bus_profile` now prints a
proof digest: `tree 10` and `merkle 512`, transparent and hiding, are identical. The tests in
`pointer_link/tests.rs`, `lane_passes`, check `fold_shared`, the entry values, `fold0`, `round0`,
the sparse fold, `part_values`, `column_values` and the whole index sum-check against the old
definitions on random tables. Those include zero words, high variables and a one-entry part at an
odd offset. Each test was mutation-checked by breaking the strided index, the high bits, the `c2`
term, the index term, the odd-offset table and the sparse fold, one at a time.

**Measured** (bb2, release, 8 threads, five reps per point; *after* at load 12-16, *before* at
load 1-3):

| | one word: before → after | 12-column record: before → after |
|---|---|---|
| per entry of the part | 0.46 → 0.055 µs | 9.9 → 0.21 µs |
| part of `2^20` entries | 0.50 s → 66 ms | 10.5 s → 0.24 s |
| per read | 1.8-4.1 → 1.3-3.2 µs | 7.6-11 → 2.9-4.2 µs |
| peak RSS, `w = 22` | 627 → 297 MB | 3,044 → 1,313 MB |

On one thread a one-word part costs 0.13 µs per entry, against 0.50 µs before. The lane passes now
use the thread pool.

What is left per entry is the index sum-check's later rounds (35-44 ns on the EPYC, 8 ns on the
M2: dense folds of field tables), one lane pass over the part and the target claim's lane pass in
the slab's batch. These three are dense for a reason: the sum-check's factors are field-valued
(`access` carries `eq(tau_k, u) mu_p`, and `M` is a `gamma`- and `tau_b`-compression), so the
regions' small-value engine (section 7) does not apply: neither factor is a bit. What helps is
that `access` is sparse, and round 0 uses that.

`sem_vm` (`DSIG_SLAB_TRACE=1`, sum of the proof's links, median of 5; bb2 load 13-27, so totals
move within noise):

| workload | links, release: before → after | links, `test`: before → after | prove, `test`: before → after |
|---|---|---|---|
| `tree 10` (2 links) | 161 → 128 ms | 167 → 133 ms | 607 → 493 ms |
| `merkle 512` (3 links) | 120 → 92 ms | 152 → 114 ms | 947 → 751 ms |
| `tree 10` hiding | 349 → 361 ms | 505 → 384 ms | 1794 → 1546 ms |
| `merkle 512` hiding | 726 → 757 ms | 926 → 761 ms | 3497 → 3227 ms |

The `sem_vm` targets are small (an arena of about `2^13` words, `2^10` Keccak records). There the
link's time is its row side and, in hiding mode, the lane phase and the linear sum-check over the
whole table. These changes did not touch either, so the hiding links' release times stay within
the run's noise.

## 10. Ports as rows (2026-12-12)

**What changed.** The row side ran one sum-check per host over its lanes and ended with one value
per port and column: a host of `P` ports sent `P (1 + C + 2d)` field elements, and its verifier
did a row summand, a claim and a weight per port. Now a *row* is one port of one lane, the row
sum-check runs over `port_vars + lane_vars` variables, and it ends with one value per column:
`1 + C + 2d` elements a host. The pointer segment was already indexed by `(lane, port)`, so its
claims became point claims at the row point. The host's became *gathers*: the row column `en`
at `(pi, rho)` is `sum_{p < P} eq(pi, p) Host~(en_word_p, rho)`, a linear claim on the host whose
weights are the public port list, and likewise each coordinate. The claim batch of the link takes
a weight per claim (`Weight`: a point, as before, or a `Gather`); the other links' claims are
points and their proofs are byte-identical.

A host of `P` ports has `2^port_vars` rows a lane. A row of no port has `en = 0` and no
coordinates (the gather has no term for it), and it holds no pointer: its pointer word is zero,
which is what `sem_vm`'s tiled layout commits there (`Axis::zero(pv, ports)`), so nothing more is
committed. The mirror check then reads a port's chunk against `pi` and the chunk of a row of no
port against zero, and the target's `pi` term is weighted by `live = sum_{p < P} eq(tau[..pv], p)`.

Coins: one row point `tau_k` over the port and lane variables, one weight `mu_k` and `d` mirror
weights `alpha` per host (`P + P d` before). Label `pointer-link/v4`; `HostLinkProof` carries
`en`, `coords[C]`, `chunk[d]`, `mirror[d]`. The hiding link (`pointer_link_zk.rs`) is unchanged.

**Lean** (`Dsig.Piop.PointerLinkRows`, new; `PointerLinkBatch`, `PointerLinkRust` changed).

* `mle_portRows`: the gather. `mle_gather`: the weight `Gather::eval` computes.
* `rows_lookup_rejects`: an enabled port that misreads makes the lookup defect over rows vanish
  on at most `(6 + C + pv_k + m_k + K) / |S|` of the coins; `lookup_link_rejects` with one slot
  per host. The `P` of the old bound (one `mu` per port) is `pv_k + K`.
* `rows_onehot_rejects`: a chunk of a port that is not one-hot makes the batched mirror defect
  vanish on at most `(2 w_i + pv + m + d) / |S|`; the old bound had `P d` where this has `d`.
  It stands on `batched_defect_rejects` (`PointerLinkBatch`), the last two stages of
  `batched_onehot_rejects` for any per-row defect, since a row of no port has another defect
  (`rowMirror`). `rows_mirror_complete`, `rows_lookup_complete`: completeness.
* `PointerLinkRust.rowSummandRs`, `rowTargetRs`, `row_identity`: the Rust forms of one row, the
  target with `live`, and the identity `sum - target = (A - access) + lambda2 (R - rv) + lambda O`
  with `O` the batched `rowMirror`; `live_weight` is the hypothesis `hlive` of `row_identity` as
  `row_target` computes it.
* Teeth: `rowsDefect_ignores_padding` (a row of no port is not read, so `p0 < P` carries weight),
  `padding_row_needs_the_live_weight` (the zero chunk fails against `pi`),
  `rows_instance_rejects` / `rows_instance_complete` (three ports, two lanes, `GF(2)`).

Not proved: the composition into one statement about `PointerLinkCo::verify` (as before this
change: the pieces are `lambda_separation`, the two rejections, `sumcheck_sound` and
`claim_batch_sound`, and the gathered claim is an instance of `ClaimBatch.LinClaim` by
`mle_portRows`, which is stated on `Nat`-indexed tables and not bridged to `ClaimBatch`'s).

**Tests** (`pointer_link::tests`, 18). The fixture's first host has three ports in four port
slots. New: `a_row_of_no_port_must_hold_no_pointer`;
`finals_that_cancel_in_the_row_summand_are_caught_by_the_host_batch`;
`a_gather_is_the_row_columns_extension_and_a_false_one_is_refused` (the gather against the
definition of a row column, the verifier's weight against the weight table, and a false gather
refused by the batch); `a_gathers_weight_is_its_tables_extension`. Each refusal with its check
switched off (hbox, the tests under one mutation of the verifier at a time):

| mutation | tests that then fail |
|---|---|
| mirror term off | `a_row_of_no_port_must_hold_no_pointer`, `pointers_that_are_not_one_hot_are_rejected`, `a_weight_three_pointer_that_passes_the_lookup_fails_the_mirror` |
| target without `live` | the honest proofs (5 tests): the weight is needed for completeness |
| claim batch's final check off | `a_gather_is_..._a_false_one_is_refused`, `finals_that_cancel_...` |
| index final check off | the wrong value, wrong address, out-of-range, parts and records tests (5) |
| gather without `eq(pi, p)` | the gather's definition test and the honest proofs (7) |
| row final check off | row of no port, one-hot, weight-three, coin order (4) |

**Measured** on the `BinPcs` verifier program (`sem_vm::query_tests::query_phase_measure`; hbox,
i9-12900, 8 threads, release, `-C target-cpu=native`; counts from a `dsig-field/opcount` build,
one run, deterministic). Verifying the program's own proof:

| shape | proof bytes | `GF(2^320)` products | permutations | arena link bytes |
|---|---|---|---|---|
| `vp_c13` | 1,012,781 → 474,469 | 1,017,063 → 598,004 | 41,548 → 30,387 | 597,428 → 60,412 |
| `vp_c17` | 1,431,585 → 647,241 | 1,387,115 → 767,560 | 54,949 → 38,463 | 863,588 → 80,324 |
| `vp_c22` | 1,815,893 → 710,299 | 1,747,737 → 855,038 | 73,546 → 50,079 | 1,197,468 → 93,884 |
| `vp_c27` | 1,997,245 → 754,953 | 1,961,120 → 951,549 | 80,604 → 54,248 | 1,346,868 → 107,196 |

(Corrected 2026-12-12: the permutation column includes the measuring test's own digest of the
proof's bytes, `bytes / 136` permutations that are not the verifier's. The verifier's counts are
34,101 → 26,898, 44,422 → 33,703, 60,193 → 44,856 and 65,918 → 48,696; `structure.md` 1.2.)

The prover, same machine and build without `opcount`, before and after binaries alternating in
one session under the bench lock, load 0.78 at the start, 5 runs each, median (min):

| shape | prove ms | verify ms |
|---|---|---|
| `vp_c22` | 1,618 (1,613) → 1,491 (1,485) | 38.8 → 20.8 |
| `vp_c27` | 2,056 (2,035) → 1,796 (1,744) | 43.4 → 23.1 |

The prover's field products rose (whole prover, `opcount` build: `vp_c22` 154.1M → 163.1M,
`vp_c27` 188.5M → 206.0M, `vp_c17` 93.8M → 96.0M, `vp_c13` unchanged): ports padded to a power of
two, and `port_vars` more rounds of degree `d + 2`. Its time fell, because a host's row sum-check
runs over `2 + C + 2d` long tables where it ran over `1 + P (1 + C + 2d)` short ones. The arena
link at `vp_c22` (`DSIG_SLAB_TRACE=1`, one run each, load 0.61): 391 → 248 ms, of which row
sum-checks 202 → 71 ms, row tables 32 → 37 ms, row batches 142 → 124 ms. Per host, every row
sum-check above a millisecond is faster (the largest, 31.6 → 6.4 ms); the hosts of one lane go
from 0.1-0.2 ms to 0.5 ms. (The prover's permutation count moves both ways with the transcript,
`vp_c17` 7.6M → 3.5M and `vp_c22` 3.9M → 7.3M; the opening searches a proof-of-work nonce,
`find_pow_nonce`. I did not separate that search from the rest.)

**Against the prediction** (`structure.md` section 2: after ports as rows `vp_c22` should verify
in about 0.83M products and 59k permutations with a proof of about 0.7 MB): 855,038 products
(3% over), 50,079 permutations (15% under), 710,299 B.

Not done: the same change for the adjacent and static links (values per port and column) and
for the permutations in place (25 values per port and boundary); the hiding link.

## One segment sumcheck per link

`PointerLinkCo::shared_batches()` keeps the index, target batches,
host row sumchecks and their finals. It changes the transcript domain and defers
the host and pointer segment batches until **all** row finals are absorbed.
SemVM runs every pointer link, hiding and transparent, in this mode. Both sides
choose it before allocating pads. Lean `Dsig.Spine.SharedLinkBatch.shared_link_batch_sound`
proves the error bound below for the stage as `shared::verify` runs it.

For each segment group $g$, draw independent challenges $b_g$ and $c_g$.
Use $b_g$ in the existing power batch over that segment's linear claims to
obtain weights $W_g$, folded values $M_g$ and claimed dot product $v_g$.
Write $n_g$ for its free variable count and $n$ for the maximum. Just before
round $i$ (zero based), draw the fresh $c_g$ and add every $c_g v_g$ with $n_g = n-i$ to the running
claim. Send two evaluations of the summed quadratic for all active groups.
At the end, include any zero-variable groups and check against

$$
\sum_g c_g W_g(r_{n-n_g},\ldots,r_{n-1})
          M_g(r_{n-n_g},\ldots,r_{n-1}).
$$

The verifier computes each weight evaluation itself. Each terminal $M_g$
still goes to the slab at the lifted point with its own shared coordinates.
No table gets an extra dummy Boolean dimension, which would sum to zero in
characteristic two. The prover retains all host folds until this pass starts.
The existing wire codec puts the joint rounds in the first host batch, with
every other segment batch storing an empty round list and its terminal value.
The verifier checks those lengths. Actual inner savings are
$80(\sum_g n_g - n)$ bytes, excluding any changes in the slab opening.
The cost model for fully shared hosts also removes redundant list headers
and combines row rounds. Neither saving is counted here.

An interactive error accounting check for this stage alone works as follows.
Condition on committed tables and fixed row finals. Pick a segment with a
false linear claim. Its batched discrepancy is a nonzero polynomial in $b_g$
of degree at most the claim count minus one. Choose the first dimension
with a false claim. When its groups enter, draw fresh $c_g$ **after** fixing
the preceding rounds. This timing matters because in characteristic two a
constant offset to a round polynomial cancels in its Boolean sum. A nonzero
discrepancy is canceled at an insertion only with probability at most $1/|E|$.
Between insertions each round with nonzero discrepancy has a nonzero difference
polynomial of degree at most two, giving at most $2n/|E|$ total round error
conditional on binding the terminal values. The padded channel and transcript-derived challenges still require
composed analysis. The two-witness test exercises a fixed view before opening.

Run from the repository root with a warm test build.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-slab --lib -- pointer_link::tests
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- gigacircuit_sparse_ram_qrom148 --nocapture
```
