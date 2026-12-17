# Immutable Arena reads in a Sheetpan transition

[The compiler](../../panzk/crates/panzk-zkvm/src/word_ivc/arena.rs)
lowers the memory effects of emitted SemVM regions to WordAnd equations.
The initial Arena has a registered number of two-word cells. Each call
may use fresh existential contents unless its registration fixes them.
There is no automatic authentication of the heap by a state root.

The same lowering serves three registrations. The standalone
`ArenaRelation` returns a record. [EndpointIvc::register_with_arena](../../panzk/crates/panzk-zkvm/src/word_ivc/sem.rs)
takes `(entry, initial_cells)` pairs and binds the terminal record to the
endpoint hash. The two payment entries fit together at four lanes with
`[(0, 4), (1, 4)]` and TurboSHAKE12. The [call compiler](../../panzk/crates/panzk-zkvm/src/word_ivc/calls.rs)
uses one read-only heap across every expanded frame.

For receiver-held immutable inputs, [public read projections](judgment-plans.md)
can replace the full decoder. The first eight records of a 31,489-cell
OpenTheory input fit one 529,872-byte proof this way. The access schedule
is disclosed.

## Running one HOL activation

[The emitted HOL book](../../panzk/crates/panzk-zkvm/artifacts/zolean/zkhol_semvm.sembook)
contains `hol_env_entry` at index 9. This entry checks a sentinel or a
real environment entry and returns the four words of a newly allocated
record. It has 13 read sites, conditional opens, and no sponge calls.
The [Lean source](../../panzk/lean/PanZk/ZkLean/SemVmBook.lean) names it
`zhEnvEntrySrc`.

`ArenaRelation::compile(&program, 9, 15)` embeds the emitted region and
pins its enable, identifier, input fuel to the exact region cost,
successful status and zero remaining fuel. The four input ports are
`[entry, arg0, arg1, fuel]`. The four output ports read both payloads
of the terminal pair allocation. The result pointer must equal the
aligned start of this allocation. The key therefore checks the words
at `ret0` and `ret0 ^ 1` in that order.

In the real-entry fixture, input `[9, 0, 0, 1]` gives
`[1 << 62, 0, 0, 0]`. The item uses two cells, its node array points
to a record in cells 6 and 7, and the final allocation starts at 16
after padding cell 15. These are local checks of one environment entry.
The relation does not certify the rest of the environment or a HOL theorem.

| Registration | Words | Rows | Padded lane |
|---|---:|---:|---:|
| Emitted region alone, before memory and public bindings | 157 | 154 | — |
| Region with 15 existential cells | 382 | 993 | 2,048 |
| Same region with all 15 cells pinned | 382 | 1,023 | 2,048 |

Both relations passed `Program::check` (as cycle programs) on the emitted
execution; the table's last column is the padded SSP1 lane width they had
before the move to the cycle. With `bind_prefix(&cells)` the verifier fixes a prefix in the
key, one equation per word. The test checks that changing the item to
a valid low sentinel works under the existential relation and fails
under the pinned prefix. Pinning the entire fixture changes the key.
The verifier must choose the key and expected input and result.

The fully pinned environment entry issued a 525,304-byte receipt. For
the unpinned version each extra cell added 15 words and 52 rows. At 32
cells the relation registered at 637 words and 1,877 rows. At 40 the
2,048-row bound stopped compilation. This is a reason to share decoding
across reads or prove a table lookup for larger inputs.

## What the rows enforce

* Each read or allocation enable is a whole mask, either zero or all
  ones, contained in the active region mask. Disabled reads return zero
  pairs and disabled allocations return a zero pointer.
* A constant address is inferred from straight-line XOR rows and checked
  again on the enabled read. Repeated addresses share their pair. For an
  endpoint arm where every read addresses a distinct initial cell, the
  read oracles themselves represent those existential pairs. Both payment
  entries require zero extra Arena words. The standalone and read-only
  call registrations retain explicit cells so a verifier can pin them.
* For a data-dependent address, candidate sources include initial cells
  and earlier allocations, including alignment padding. Each selected
  source must be present and match the full address and both words.
  Rotation by one fixes each selector to a whole mask. Their XOR must
  equal the read enable. Different addresses cannot both match, and the
  construction below makes alternative sources at one address disjoint.
  Thus an enabled read chooses exactly one source. An out-of-bounds or
  future address has none.
* Initially only the registered length is possible on an active arm.
  For each reachable length, an allocation splits its mask into taken
  and skipped branches by AND with the enable and XOR with that result.
  The taken branch advances to the next aligned start plus the record
  size, checking each cell address. It inserts a zero pair in any gap.
  The skipped branch preserves the length. Merging equal lengths by XOR
  preserves one live length by induction. Every new source appends
  strictly beyond the previous last cell, so two live writes cannot
  alias. The emitted codec admits one- and two-cell allocations.

The general read decoder costs one selector per candidate source per
dynamic read. Several conditional allocations can also grow the set of
possible lengths. A fully decoded heap is capped at 4,096 words and 2,048 rows; any other
relation is capped by the cycle program bound (2^19 words), and
`program()` refuses what `Program::new` refuses. This is a bounded construction. The standalone entry rejects
other effects, carries and implicit channels. The endpoint compiler
handles its own hashes separately. The bounded call compiler rejects
allocations.

## Refusal checks and replay

A second HOL test changes one of two replies for cell 1 and recomputes
the entire local witness. Every emitted region row still holds. The
joint memory equations reject it. Separate memory fixtures exercise
addresses `3, 0, 3`, conditional padding, reads before allocation,
misaligned pointers, disabled replies and forged return words.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib word_ivc::arena::tests -- --test-threads=1
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib hol_env_entry_receipt -- --ignored --test-threads=1 --nocapture
```

The first group checks the equations and transition keys. The separate
receipt test requests a full transparent proof for the fixed fixture
and checks that mutating any expected output word invalidates admission.
