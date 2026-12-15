# How tall would a shared RV64 commitment be?

**Merge the interpreter and Twist first.** The 16-step guest and the
memory witness can share a new commitment. The caller's RAM commitment
already exists when proving starts. The two snapshot openings alone
cost 204,752 bytes in the [recorded ELF run](../foundations/rv64-execution.md#measurements).
A target of 195–235 kB for the entire receipt requires changes beyond
stacking the current witnesses.

## Price the same statement

These are bytes of serialized proof components from the 981,512-byte
run. Each column sums separately. The SemVM non-opening cost is
[stable across the schedule sweep](../foundations/rv64-execution.md#can-a-larger-compact-schedule-fit-the-interpreter).
Subtracting it and the Twist proof from the combined non-opening
subtotal gives the theorem residual, including its certificate fields.

| Component | Outside openings | Openings | Total |
| --- | ---: | ---: | ---: |
| Interpreter | 133,064 | 203,488 | 336,552 |
| Mapped-object theorem | 156,904 | 207,704 | 364,608 |
| Twist turn | 5,136 | 70,464 | 75,600 |
| Initial and final snapshots | 0 counted | 204,752 | 204,752 |
| Total | 295,104 | 686,408 | 981,512 |

The [982,408-byte run](rv64-boundary.md#regression-results) gives the
same 295,104 bytes outside openings. Both totals exclude outer framing,
roots, public inputs and boundary claims. In the table above, even free
openings for all three internal proofs would leave 499,856 bytes if
their other messages and both snapshot openings stayed fixed. This is
an accounting control. Joint batching can change those other messages.

## Count words before choosing a row count

[SemVM's hiding layout](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L3609-L3690)
already tiles heterogeneous regions. Each ordinary region pays its
compiled word count times the next power of two in activations.
Read the little-endian u32 at byte offset 8 of each embedded WPRG
in the [guest book](../../panzk/crates/panzk-zkvm/artifacts/rv64im/rv64im_gpt_mmap.sembook).
Use the lane exponents printed by the [fixture](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs)
with absent regions contributing zero.

| Region | R0 | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Words per lane | 350 | 684 | 328 | 165 | 142 | 803 | 373 | 24 | 30 | 83 |
| Padded lanes | 1 | 16 | 2 | 4 | 4 | 8 | 1 | 1 | 0 | 16 |

* **Guest regions use 21,327 words.** The [boot](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L844-L915)
  adds 28 hashes, counting the 14-hash predicate and three-hash bus
  helper. Region 9 hashes eight descriptors twice each and five code
  pairs once each. Regions 6 and 7 add five hashes. The two RAM events
  bring the total to 56. The [hiding sponge](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L360-L371)
  uses 325 words per instance, and [shape rounding](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L2746-L2778)
  allocates 64 instances, or **20,800 words**. Dropping both RAM hashes
  still leaves 54 instances rounded to 64. It could shrink the region
  circuit and its pointer ports, and would change the settled statement.
* **Twist adds 50 words** for its [four segments](../../dsig-v2/crates/dsig-slab/src/twist.rs#L1-L19).
  Sixteen cycles times eight address bits give two words, plus 16 each
  for read values, write values and increments. The standalone logical
  layout rounds to the [128-word minimum](../../dsig-v2/crates/dsig-slab/src/layout.rs#L188-L206).
  In a shared layout add the segments once. Join rows, gates and masking
  still need space.
* **The theorem adds at least 24,252 words.** The [witness](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1373-L1516)
  has ten expressions, one level, one export and no shared facts.
  [Depth four](../../panzk/crates/panzk-zkvm/src/zolean.rs#L162-L177)
  gives 31 [recursive calls including the root](../../panzk/lean/PanZk/ZkLean/SemVmBook.lean#L1083-L1150)
  to build the expression table. The [level and export roots](../../panzk/lean/PanZk/ZkLean/SemVmBook.lean#L2669-L2676)
  bring R4 to 33 activations. Its [compiled width](../../panzk/crates/panzk-zkvm/artifacts/zolean/zklean_semvm.sembook)
  is 343, so 64 lanes use 21,952 words. Six expression leaves and four
  applications add 8 × 190 + 4 × 195. This omits every other theorem
  region and its sponge. The 33-to-64 jump makes the table builder
  worth examining independently.

The combined lower bound is **66,429 words**, before entry circuits,
pointers, arenas, multiplication, remaining theorem work or masks. Even
the interpreter alone has 131,072 logical words and a 65,536-word tiled
capacity before hiding, as reported by `RV64_PROFILE_OPENINGS=1`.
Capacity includes unused space. Both tested 22-bit hiding layouts failed
to fit and the 23-bit candidates worked. Measure the actual data and
aligned mask allocation again after merging.

## A 456-coefficient row carries 384 data words

The [row experiment](../foundations/row-argument.md#degree-455-with-the-same-layout)
retains 72 random coefficients per data row and eight wholly random
rows. Its 32 rows carry 24 × 384 = 9,216 words. Holding that allocation
rule fixed, then rounding the total row count up to a power of two,
gives this arithmetic screen.

| Included partial data | Words | Minimum data rows | Rounded total rows | 56 distinct samples |
| --- | ---: | ---: | ---: | ---: |
| Guest regions, sponge and Twist | 42,177 | 110 | 128 | 55,104 B |
| Also the three theorem regions | 66,429 | 173 | 256 | 112,448 B |

Each sample costs eight bytes times the row count minus five recovered
symbols, assuming rank five. At 256 rows the sample bytes plus a
456 × 40-byte response and the previous 30,480-byte Merkle path example
already total 161,168 bytes. These figures exclude other opening data
and all circuit messages. The existing lab schedule does not establish
hiding or soundness at the larger heights. Recheck row rank, joint
masking with the earlier batch, additional folding rounds and query
security before treating the screen as an opening design.

## What can move into one proof?

A shared prover can commit the guest and Twist columns together and,
if it has the theorem witness, include the [second SemVM execution](../../panzk/crates/panzk-zkvm/src/zolean.rs#L4538-L4558).
Preserve the theorem's environment, goal and bus checks. Retain
authentication against both [independently blinded snapshots](../../dsig-v2/crates/dsig-twist/src/umem.rs#L45-L88).
Each contains 16 data and 16 blinding words plus a separate mask bank.
Copying these values into the shared table alone gives no equality
proof against the preselected root. Changing the output to a slice of
the shared commitment also changes how the next turn can open it.

Twist already checks memory in cycle order. A sorted timestamp column
alone cannot establish which operations the guest executed. Either
reuse [the existing transition hashes](rv64-ordered-events.md) or
derive bounded consecutive indices from the reached step chain, with
the halt count bound to the live prefix. SB and SW consume two adjacent
indices. Match address, kind and full word at each index. Require
unchanged writes for reads and padding. For multiset matching use the
[multiplicative channel](../../dsig-v2/crates/dsig-slab/src/channel.rs#L1-L22).
In characteristic two a global additive LogUp sum loses two identical
terms. Sorting cannot repair a missing multiplicity check.

First compare a joint guest and Twist proof against the same standalone
run. Its saving is the two original internal openings minus the new
opening and the net increase in other messages. Record the table size
before and after reserving masks, retain both boundary openings and
the theorem, and test a missing reload with unchanged endpoints.
