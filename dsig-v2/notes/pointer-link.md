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
* `sem_vm` transparent and Akita modes use it for every arena port of the entry and of each active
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
* `Wiring` sum-checks only the blocks of the layout its constraints touch (item 4 of section 5).
* Wire and transcript: `SVM3` / `SVA3`, `panzk-zkvm/sem-vm/{binpcs,akita}/v3`.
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
Akita opening went from 51,586 B to 46,638 B and the `BinPcs` opening from 221,750 B to 123,058 B.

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

## 5. Open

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
6. **Reading through pointers** (Hotwire section 2.4). A port's `val` word could be the entry its
   pointer selects instead of a committed word, which needs the region's constraint sum-check to
   take reads; and the row side could run inside `RaggedSimdWordAndCo`'s sum-check instead of its
   own, as Hotwire runs it inside the constraint sum-check.
7. **The exec bus** (calls and returns) is a tree, not Hotwire's state chain. A design with
   two-way pointers (each enabled call port to its callee activation and back, checked as mutual
   inverses) would replace it; at under 3% of transparent proving and about 6-14% of hiding proving
   (section 4) it is the last to do.
