# Joining RV64 memory events to Twist

The [boundary verifier at 2e7ee28c](rv64-boundary.md) checks a SemVM
execution with a settled event digest and a separate Twist continuation
with the same RAM endpoints. The prover [constructs both witnesses and
compares final images](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1729-L1784).
That comparison runs only on the host. Replacing the fixture's reload with
a padding read preserves both memory images. Even an independent host
check of every event would leave the verifier's statement unchanged.

## Read the three hash ports

[Region 5](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L572-L640)
already constrains the exact event tuple. For each enabled
[`SemEffect::Hash(h)`](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L1985-L1996)
in `program.regions()[5].effects`, use bit 0 of `h.en_word`.
The eight inputs are the previous four digest words followed by
`[1, is_store, 8 * cell, full_word]`. The four outputs are the next digest.
Filter the **effect** enable. The region enable alone includes mapped
loads. The global sponge table also contains unrelated hashes.

These are zero-based lane word indices decoded from the [SVB6 artifact](../../panzk/crates/panzk-zkvm/artifacts/rv64im/rv64im_gpt_mmap.sembook)
with SHA-256 `85d2accbf53cd88336525d29600dc53371e409429cbe186bb46f9586f093b89e`.
Use the program descriptors in code and pin the expected port shape in
a regression test. Ranges in this table are inclusive.

| Effect | Action | Enable | Previous | Event words | Next |
| --- | --- | ---: | --- | --- | --- |
| 14 | RAM load | 387 | 21–24 | 66, 388, 389, 327 | 390–393 |
| 25 | SB or SW old-word read | 688 | 21–24 | 66, 388, 689, 19 | 690–693 |
| 26 | SD, SB or SW write | 787 | 695–698 | 66, 66, 689, 785 | 788–791 |

[Step](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L716-L807)
passes `hint0` to region 5 through a context pair. On a RAM load it
supplies the whole word before extraction or sign extension. For SB and
SW it supplies the old word used in the merge. The second event starts
from the first event's output. SD uses only the source register, even
though the Rust tracer supplies the old word. Division also uses hints.
Neither hint values nor nonzero tests recover event membership or order.

## A join that reuses the existing hashes

This is a proposed proof relation. It needs no second sponge computation
and leaves the guest book unchanged. The extra work is a 16-row private
table, a channel and constraints on the table and its links.

1. Add one row per Twist cycle in the same hiding slab. Store `live`,
   `prev[4]`, `store`, `addr8`, `word`, `next[4]`. Constrain flags to 0 or
   1, `store <= live`, and `live[j+1] <= live[j]`. Use the bit of `live`
   to enable a [ChannelCo](../../dsig-v2/crates/dsig-slab/src/channel.rs#L1-L29)
   receiver for `(prev, live, store, addr8, word, next)`. Emit the twelve
   input and output words from each of the three ports above. Include
   all enabled emissions with multiplicity. The current `SemChannelSpec`
   targets only region lanes, so construct the extra receiver at slab
   level and bind its layout and gates on the verifier side.
2. Set the first `prev` to `[0x52563634524d4556, init_pc, init_a0, 0]`.
   Use the [boot-anchored](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L892-L905)
   region 1 row-zero `arg0_word` for the PC and the verified public
   argument for `a0`. Require each next row's `prev` to equal the
   preceding `next`. Require `next = prev` on padding and the last
   `next = cert.final_ev_acc`. Forbid a live output equal to the seed
   by requiring at least one differing bit across the four words.
3. Use [UmemTwistCo::position](../../dsig-v2/crates/dsig-slab/src/twist.rs#L359-L365)
   for each committed bit. Require `ra = wa` in every cycle. On live rows
   require the **whole** `addr8` to equal the zero-extended four-bit
   address shifted left three, and `word = wv`. Require `wv = rv`
   whenever `store = 0`, including padding. The host pads with reads of
   cell zero. Any same-cell, unchanged-word padding meets this relation.
   The standard GPT pins base zero and 16 words. For general frames also
   constrain the unshifted cell and addition against overflow before
   shifting. [Translation](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L345-L356)
   bounds the relative index only.

**Why order follows.** A [call lookup](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L23-L33)
allows unused valid lanes. Region 5 has no adjacent-row execution
guarantee. The multiset alone therefore cannot establish order or
reachability. With the gates above, the reached guest path and the
cycle prefix both end at the same digest. Assuming collision resistance,
equal outputs of two live transitions force equal inputs, including
the event and predecessor. Walk backwards until one path hits the seed.
Every reached guest event appears among the enabled emitters, so the
no-return-to-seed gate applies to both paths. Neither can have an extra
prefix. This gate excludes executions that hash back to the raw seed,
a restriction beyond collision resistance. An alternative is to carry
a bounded event count from boot through the reached step chain and bind
its terminal value to the prefix length. A prover-chosen count on
unanchored region 5 lanes does not suffice.

[TwistWitness](../../dsig-v2/crates/dsig-twist/src/witness.rs#L18-L78)
has no live or store tags. A write of the existing value, a load and
padding can have identical columns. Their classification has to come
from the guest relation. No check of `inc` can reconstruct it.

## Independent ELF test vector

The [showcase inputs and instructions](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1929-L2005)
give `65539 * 42000 + 0x1234 + 0x2a = 2752642702 = 997 * 2760925 + 477`.
The first four loads use the mapped object. Steps 11 and 12 use
`sp + 16`. With zero-based cycles, the expected witness is

| Cycle | Guest event | ra = wa | rv | wv | inc |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 | SD | 2 | 0 | 2760925 | 2760925 |
| 1 | LD | 2 | 2760925 | 2760925 | 0 |
| 2–15 | host padding | 0 | 0xabcd0001 | 0xabcd0001 | 0 |

Only cell 2 changes. Starting at
`[0x52563634524d4556, 0x7f0100000000, 42000, 0]`, append
`[1,1,16,2760925]` to the seed and then `[1,0,16,2760925]` to the first
digest. Applying [TurboSHAKE12](../../dsig-v2/crates/dsig-field/src/drglink.rs#L12-L18)
to each 64-byte input gives these little-endian u64 words in hex.

```text
SD  c88bb2421ed51c75 3db01d9791d925f7 344b6c75f4e5b294 e9b947dec67cc87d
LD  cd3456c71a2339b2 642e82bd71806dbd 68fd63aa9fddc386 251707e69aecf0cf
```

Compare these constants to both the interpreter ports and the Twist
projection independently of `trace.twist_ops`. For a composition test
keep the guest fixed and produce internally consistent Twist witnesses
with the same endpoints. Replace cycle 1 with a read of cell 0, swap
the store and reload (the earlier read returns zero), or change cell 0
in padding and restore it one cycle later. Each must fail the join.
Test zero and sixteen live rows, reject a seventeenth, and exercise SB
at offset 3 of `0x1122334455667788` with source `0xaa`. Expect an old-word
read immediately followed by a write of `0x11223344aa667788` at the
same cell. Check that an unchanged-value store still consumes a live
write slot.

The [ELF regression](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L2045)
now computes the expected chain independently of the event log from the
initial PC, argument and expected quotient. It checks the host trace and
certificate against the result after the reload and distinguishes that
digest from the store alone. All three RV64 tests passed. The independent
Twist projection and the in-proof join remain to be implemented.
