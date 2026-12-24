# Ports: three ways to connect a port of a `sem_vm` row

A *port* is a group of words in a row of a region (a call's record, a memory cell, a hash
instance) that must equal a record somewhere else. Until 2026-12-11 every port was a lookup. This
note adds two cheaper kinds for regular data flow, fixed per port by the program, says what each
costs, and what the Lean says. Code at `1c4bab6f`; measurements against `2dcafa27` (the tree
state the work started from). Tags: **[M]** measured, **[C]** from code, **[E]** estimated.

## 1. The kinds

| kind | the fact | protocol | committed | claims |
|---|---|---|---|---|
| lookup (`PointerLinkCo`) | the port's record is the record of *some* row of a target, chosen by a pointer | index sum-check over the target, row sum-check (degree `d + 2`) per host, part / host / pointer batches | one pointer word per port per lane | 1 per part + 2 per host |
| adjacent (`dsig-slab/src/adjacent_link.rs`) | an enabled port of lane `u` holds the record of lane `u + 1` of the same region | shift check (degree 3 over the lanes), lane batch through the successor relation (degree 2), word batch (degree 2 over the lane's words) | nothing | 1 per host |
| aligned (`dsig-slab/src/aligned_link.rs`) | the port of lane `u` holds entry `u` of a companion table, in every lane | per column one value at a random point `(tau_b, rho)`: one claim on the host, one on the companion; each side's claims batched | nothing | 1 per host + 1 per companion |

**Adjacent.** With `N_c(u) = A_c,tau(u + 1)` (zero at the last lane):
`sum_u eq(tau, u) sum_p mu_p en_p(u) sum_c gamma_c (P_pc,tau(u) + N_c(u)) = 0`. The check ends at
`rho` with `N_c(rho)`, which is not a point evaluation; `N_c(rho) = sum_v S(rho, v) A_c(v)` with
`S` the successor relation, whose extension the verifier computes in `O(lane_vars)`
(`successor_eval`: `sum_k prod_{i<k} x_i (1 + y_i) (1 + x_k) y_k prod_{i>k} eq(x_i, y_i)`). One
degree-2 sum-check over the lanes batches `N_c(rho)` with the port columns at `rho`; it ends at
`rho2`, where every column's claim shares the lane point and one more sum-check over the lane's
words reduces them to one claim. A port's first value word is its own `en` word (the co checks
it), so an enabled port's tuple is never the zero tuple: an enabled port at the last lane, or one
whose next lane is padding, is refused.

**Aligned.** The companion holds an entry for *every* row, disabled and padding rows included:
an aligned port has no enable. In `sem_vm` an aligned hash (`Effect.hashAl`) is performed in every
lane, and the companion's padding instance (tiling's one copied instance) is the hash of the
padding lane's inputs. Companions: `KeccakCo` for the 25-word Keccak-p permutation (`SP.perm`,
50 columns), `KeccakSponge1BlockCo` for the one-block 64-byte sponge (`SP.hashAl ins 4`, 12
columns), both on the book's hash kind.

**Placement.** The executor records a lane when it ends, so a callee ends before its caller. It
also records, per lane, the lane of its adjacent callee, and lays each region out as its chains
one after another (`chain_order`, `sem_vm.rs`): a chain ends where its port is disabled; the next
lane starts another chain or is padding. Several chains in a region (a loop entered from several
places) work; two enabled adjacent calls from one lane are refused by the executor.

**Carried inputs.** Loop state wider than `(arg0, arg1)` travels in the row's words: a region has
`ncarry` carried inputs (`SemSrc.ncarry`, words `wCarry i`), part of its record
`(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status, carry..)`. A call passes them
(`SOp.call .. carry adj`). Lookup links are split by record width (a pointer link needs one column
count); a shape whose call ports of some width have no active region of that width is refused.

## 2. Counts [M]

bb2 (32 cores), release, `-C target-cpu=native`, `Classical128`, `--features dsig-field/opcount`,
one run each (counts are deterministic except the prover's `Permutation12`, which includes
grinding). Raw: `dsig-v2/notes/ports/measure-1.log`.

**Whole programs** (the same program written with lookups and with the new kinds; verifier
`GF(2^320)` multiplications and permutations, proof bytes, the committed table):

| workload | variant | committed | proof B | verify ExtMul | verify Perm12 | prove ExtMul | exec+hash link B |
|---|---|---|---|---|---|---|---|
| `merkle 512` | lookup | 2^22 | 330,396 | 176,029 | 6,515 | 5.25M | 8,068 + 6,228 |
| | adjacent + aligned | 2^22 | 325,271 | 175,767 | 6,419 | 5.35M | 4,308 (root call) |
| | digest carried | 2^22 | 330,798 | 182,026 | 6,685 | 5.33M | 3,428 |
| `merkle 4096` | lookup | 2^25 | 468,972 | 185,880 | 8,223 | 29.48M | 9,468 + 7,548 |
| | adjacent + aligned | 2^25 | 467,873 | 185,471 | 8,222 | 29.42M | 4,628 |
| | digest carried | 2^25 | 471,118 | 192,298 | 8,446 | 27.56M | 3,428 |
| `sumcheck 2^12` (stage 1) | lookup | 2^26 | 426,848 | 37,213 | 7,930 | 31.50M | 9,348 |
| | adjacent | 2^26 | 425,098 | 37,068 | 7,906 | 31.23M | 4,628 |
| `sumcheck 2^14` | lookup | 2^28 | 529,878 | 48,209 | 8,921 | 133.70M | 10,628 |
| | adjacent | 2^28 | 530,228 | 47,764 | 8,941 | 131.68M | 4,868 |
| `Digest50` climb, depth 16 | carried + aligned perm | 2^18 | 138,416 | 106,646 | 3,042 | 3.26M | |
| perm chain, 64 rows | carried + aligned perm | 2^19 | 158,669 | 95,488 | 3,146 | 3.14M | |

The lookup rows match the `2dcafa27` build to within the proof's own variation (`merkle 512`
verify 175,921 / 6,405 before, 176,029 / 6,515 after: the codec and labels changed, the protocol
did not).

**The links alone** (`ports_bench`, `dsig-v2/notes/ports/ports_bench.rs`: one host, the same
words, each link run by itself):

| link | lanes | committed extra | proof B | prove ExtMul | verify ExtMul | prove ms (8 thr / 1 thr) | verify ms (8 / 1) |
|---|---|---|---|---|---|---|---|
| call, lookup (8 columns) | 2^10 | 65,536 | 5,668 | 157,394 | 2,295 | 10.1 / 4.0 | 0.27 / 0.11 |
| call, adjacent | 2^10 | 0 | 4,236 | 98,382 | 1,616 | 6.8 / 2.5 | 0.15 / 0.08 |
| call, lookup | 2^14 | 1,048,576 | 7,908 | 3,208,601 | 3,271 | 82.1 / 75.4 | 0.41 / 0.15 |
| call, adjacent | 2^14 | 0 | 5,036 | 1,066,077 | 1,960 | 57.1 / 35.2 | 0.24 / 0.10 |
| permutation, lookup (50 columns) | 2^10 | 65,536 | 9,348 | 1,035,757 | 4,835 | 45.5 / 20.8 | 0.45 / 0.19 |
| permutation, aligned | 2^10 | 0 | 4,028 | 640,756 | 3,422 | 26.7 / 10.8 | 0.28 / 0.12 |
| permutation, lookup | 2^14 | 1,048,576 | 11,588 | 9,404,223 | 5,811 | 171.1 / 271.8 | 0.54 / 0.22 |
| permutation, aligned | 2^14 | 0 | 4,028 | 737,761 | 3,422 | 26.8 / 52.8 | 0.29 / 0.12 |
| the companion (`KeccakCo`, either kind) | 2^14 | | 50,722 | 6,095,787 | 69,352 | 185.3 / 608.3 | 3.4 / 1.4 |

## 3. Timings [M]

Same box and build without `opcount`, min of 3, 8 and 1 threads (`DSIG_THREADS`), both versions
from one tree state (`after` = `2dcafa27` + this work; the lookup rows are the same programs).
Load average 2.9-5.2 at the start of the run (another tenant), 1.6-4.3 at the end: differences
under ~20% are noise (the lookup `merkle 512` at one thread took 166 ms in the `before` build and
199 ms in the `after` build, with no protocol change).

| workload | lookup prove / verify ms (8 thr) | new kinds (8 thr) | lookup (1 thr) | new kinds (1 thr) |
|---|---|---|---|---|
| `merkle 512` | 194 / 4.7 | adjacent 249 / 4.9; carried 235 / 9.0 | 199 / 4.6 | adjacent 288 / 4.6; carried 196 / 4.8 |
| `merkle 4096` | 952 / 16.0 | adjacent 991 / 14.6; carried 997 / 15.2 | 1,266 / 5.8 | adjacent 1,537 / 5.9; carried 1,546 / 6.1 |
| `sumcheck 2^12` | 737 / 7.1 | 742 / 7.1 | 1,150 / 2.9 | 1,621 / 2.8 |
| `sumcheck 2^14` | 2,067 / 8.3 | 1,903 / 8.2 | 5,058 / 3.7 | 5,054 / 3.7 |
| `Digest50` climb 16 | | 92 / 2.9 | | 72 / 3.3 |

## 4. What the numbers say

* **In isolation the new kinds are what the design promised**: no committed bits (the pointer
  segment was a word per port per lane), 1.4-1.7x fewer verifier multiplications, a 1.5-3x cheaper
  prover for a call, 1.6-13x for a 50-column permutation port (the lookup's row side grows with
  columns times lanes; the aligned prover reads each column once through byte tables).
* **In these programs the connections were not the cost.** The verifier is the opening and, for
  hashes, the Keccak GKR (69k multiplications of the companion alone); the links are 1-3k of
  37-192k. The pointer segments are a few percent of a lane, and did not cross a power of two of
  the committed table in any workload. Prover times moved within noise, except:
* **An aligned hash costs one instance per row, padded to the rows' power of two.** The Merkle
  walk has 513 rows for 512 hashes (the loop's last row hashes nothing useful), so its companion
  has 1,024 sponge instances against the lookup's 512: twice the GKR prover work (`Permutation24`
  1,024 vs 512 in the prover counts), which is why `merkle` adjacent proves slower. Aligned pays
  when (nearly) every row hashes and the rows are not just past a power of two.
* **The stage-1 cost per field row is not in the links.** Making the sum-check loop adjacent
  removed a 9 KB lookup and changed nothing measurable in the prover; the 24 µs per field row of
  `recursion.md` 8.1 is elsewhere (the six arena reads per round, the region's own segment, the
  opening). The variant with the round's data as advice words in the row was not built (section 7).

## 5. What the Lean says

* `SemVmRegionsEmit`: `CallPort.carry`, `CallPort.adj`, `Effect.hashAl`, `SemSrc.ncarry`;
  `execPorts_kinds` and `hashPorts_kinds` (every port has exactly the kind the program gives it);
  `compile_ports_sound` extended (an aligned port's enable is the lane's). Codec `SVB5`.
* `SemVmRefine`: `compile_refines` gains the carried inputs as an argument (`carryOf`); its
  conclusion is otherwise the same. `book_sound`'s statement is unchanged. `book_sound_ports`:
  the lookups, `AdjFact` (what the shift check certifies) and `AlignedFact` (the aligned check and
  the companion's own coprocessor) give `book_sound`'s `hExec` and `hHash`
  (`adjacent_gives_hExec`, `aligned_gives_hHash`, `hExec_of_kinds`, `hHash_of_kinds`). Teeth:
  `tooth_book_sound_ports_satisfiable`, `tooth_adjacent_last_row`, `tooth_adjacent_second_row`,
  `tooth_aligned_other_row`.
* `PortChecks`: `group_defect_rejects` (the hosts of one segment are one group, each host's
  defect over `(port, lane)` rows with any pointer of the lane, batched by per-host weights;
  error `(6 + C + pv + m + 1) / |S|`), `group_check_sound` (with the one degree-3 sum-check over
  the prover's tables: `+ 3 (pv + m) / |S|`), `LaneBatch.adjacent_lane_batch_sound` (the lane and
  word batch as one linear batch on the segment), `aligned_link_rejects` / `aligned_link_sound` (`(6 + m) / |S|`), `succEval` with
  `succEval_bits` and `succ_sum` (the verifier's closed form is the successor relation's
  extension, the identity the lane batch uses). Teeth over `Int`: a holding chain, a chain whose
  second row disagrees, an enabled port at the last lane, a swapped companion row, and
  `tooth_group_last_zero_tuple` (an enabled port holding the zero tuple at the last lane would pass:
  the reason for the co's "first value is the `en` word" check).
* Not in Lean: the lane batch's and word batch's sum-checks composed with `shift_check_sound`
  (they are ordinary claim batches, `claim_batch_sound`'s shape), a compiled book with an adjacent
  call as a concrete instance, and the meaning of the `Digest50` climb as TurboSHAKE256 (Rust
  tests it against `dsig_field::keccak::turboshake256`).

## 6. Hiding and oblivious modes

The hiding prover refuses books with adjacent or aligned ports or carried inputs. What each needs:
the adjacent check's three sum-checks and the aligned check's evaluation values reveal column
values at random points, so they need masked sum-checks and blinded claims as `pointer_link_zk.rs`
does for the lookup (a blinding segment summed into the claimed sums, the final values opened
from the masked table); the aligned check also needs the companion as a hiding table
(`WordAndZkCo` over the tiled sponge, as the lookup's target already is). For the oblivious mode
the chains' placement is data-dependent but every lane is constrained the same way; the envelope
fixes the lane counts, so nothing more is needed beyond the hiding mode.

## 7. Where the design in the brief was wrong or changed

1. **Loop state does not fit the call record.** A record carries `arg0, arg1`; a 25-word sponge
   state or a 400-bit digest needs carried inputs in the record. That changes `Query.call`,
   `SRec`, `evalSrc` and `compile_refines`' statement (one more argument), not `book_sound`'s.
2. **An aligned port has no enable.** The companion proves its relation in every row, so a
   disabled row must hold a real instance: aligned hashes are always performed.
3. **The shift check is three sum-checks, not one.** It needs the enable (degree 3), and it ends
   at `A(rho + 1)`, which is not a point claim: a lane batch through the successor relation, then
   a word batch. "No sum-check" for the aligned check is also not quite so: each side's column
   claims are batched by a sum-check over the row's words (the pointer link's batch).
4. **The last row is refused through the record's contents**, so the co requires each port's
   first value to be its `en` word.
5. **Lanes end callee-first**; adjacency needs an explicit layout step, not just placement.
6. **Lookup exec links split by record width**, and a wide callee region must be active.
7. **The 24-round permutation with a midpoint** was not built: `KeccakCo` still refuses
   `Keccak24Checkpointed` (no midpoint segment); Keccak-256 books run `Keccak24`.

## 8. Not done

* (b)'s variant with the round's data as advice words (a new prover-chosen effect).
* The general sponge: TurboSHAKE256 over a message of any length and Keccak-256 as a library
  region absorbing a block per row. Built instead: the one-block `Digest50` node climb (100-byte
  messages, domain `0x1B`), and the chain of bare permutations; a multi-block absorb is the same
  row with a block read from the arena, and padding checked by the region.
* The hiding mode (section 6).

## 9. Files

`dsig-v2/crates/dsig-slab/src/{adjacent_link,aligned_link}.rs`; `panzk/crates/panzk-zkvm/src/sem_vm.rs`
(loader, executor, layout, links); `panzk/crates/panzk-zkvm/tests/sem_vm_ports.rs`;
`panzk/lean/PanZk/Zkvm/{SemVmRegionsEmit,SemVmRefine,PortChecks}.lean`; measurement examples
`dsig-v2/notes/ports/{ports_measure,ports_bench}.rs` (copy into `panzk-zkvm/examples/` and
`dsig-slab/examples/`), raw output `dsig-v2/notes/ports/measure-1.log`.

## 10. Since: the permutation in place, static links, coefficients (2026-12-12)

Commits `f65cb0c6`, `91c2bd01` (round 2), `16715033`, `6d88cd81` (round 3). Raw runs:
`dsig-v2/notes/ports/{measure-2-inplace-shift,bench-2-inplace-shift,measure-3-coef}.txt`.

**The permutation in place** (`dsig-slab/src/keccak_in_place.rs`). The Keccak GKR's instance table
is every permutation port of every host, block by block, read in place from the region's own
words: no companion, no aligned link, and one GKR per book (padding instances are `Keccak-p(0)`,
which the verifier adds itself). Lean: `PortChecks.mle_blocks`, `SemVmRefine.AlignedFact` (a
permutation port is an instance in every lane). Committed bits per permutation: 7,745 → 4,545 on
the chain, 12,231 → 9,029 on a Merkle-node row.

**Static links** (`dsig-slab/src/adjacent_link.rs`). A port of lane `u` reads the record of a row
that is a fixed function of `u`: lane `u + s` of its own region (the shift check summed over
gamma-compressed columns, `2 P + 2` tables), lane `u + s` of another region of any lane count, or
one fixed row `r` of any region for every lane (a broadcast). The verifier's `S_s~` is a two-state
carry automaton (`shift_eval`). At `2^14` consumer lanes and an 8-column record, GF(2^320)
products [M, Mac opcount]:

| link | prover | verifier | committed |
|---|---|---|---|
| lookup (`PointerLinkCo`) | 3,208,601 | 3,271 | 1,048,576 bits |
| adjacent (own region, shift 1) | 443,973 | 1,912 | 0 |
| across regions (shift 3) | 366,145 | 2,175 | 0 |
| broadcast (row 5 of a `2^10`-lane source) | 275,000 | 1,681 | 0 |

A static link across regions or to one row sends the host's columns at the shift check's point and
takes one word batch there, then reduces `N(rho)` on the source (a word batch at the Boolean row
`r`, or one degree-2 sum-check `sum_v S_s(rho, v) A(v)` with both points padded to `max(m, mB)`
bits). Two claims per host instead of one; its prover is cheaper than the local link's lane batch.
Since `adjacent-link/v3` every host of one segment shares one shift check, one lane batch and one
claim (`adjacent_link.rs`, groups). Lean (`PortChecks`): a `GHost` has any pointer `σ` that is a
fixed function of the lane, into any entries: `group_defect_rejects`, `group_defect_complete`,
`group_check_sound`, `LaneBatch.adjacent_lane_batch_sound`; `shiftW_bits` (the automaton
is `[y = x + s]` on the cube) and `mle_shiftTab` (it is the multilinear extension in its second
argument at every first argument).

**Coefficients on field terms.** A term is `κ · X_slot^(2^f)`: `κ` scales each bit's weight, so a
product by a constant costs one product per term in the prover's weights and the verifier's closed
form, and no row. `SOp.extLin` takes `(a, f, κ)` (`SP.extLinC`, `SP.extScale`), BXPR v2.
Lean: `BinExtRecursion` (`evalLinTerms`, `linWeightTab`, `evalLinWeight` and the two transpose
proofs), `ELin.frobBy` / `ELin.scale`, `estepX`; `SemVmRefine.tooth_coef_satisfiable`,
`tooth_coef_load_bearing`. Workloads [M, bb2 opcount]:

| workload | field rows per lane | lane words | committed bits | prover products | verifier products |
|---|---|---|---|---|---|
| final-codeword butterfly ×1,024 (`fc_butterfly_rows` → `fc_butterfly`) | 32 → 15 | 1,024 → 512 | 67.1M → 33.6M | 34.06M → 22.00M | 34,371 → 30,348 |
| sum-check rounds ×4,096 | 4 → 2 | 128 → 128 | 45.6M → 45.6M | 36.217M → 36.209M | 34,752 → 34,733 |

The butterfly is 16 points with the `2^27` row's final twiddles (`Subspaces::new(24, 22)`, steps
`12..15`; 15 of its 32 twiddles are zero and cost nothing either way). The sum-check round's slot
block is 8 slots with 7 or 5 of them used, so its two saved rows save no committed bits.

Timings [M, bb2, 8 threads, min of 5; each run started only when the 1-minute load read under
1.5, and it read 1.21 to 1.48]:

| workload | before (`5e4464f2`) | after (`16715033`) |
|---|---|---|
| permutation chain, 4,096 / 8,192 rows | 334 / 606 ms | 350 / 524 ms |
| `Digest50` climb, 1,024 / 4,096 rows | 304 / 744 ms | 324 / 815 ms |
| sum-check rounds, 4,096 | 630 ms | 640 ms |
| final-codeword butterfly, 1,024 rows | (rows) 516 ms | (coefficients) 422 ms |

The chain and the climb run the same code in both trees, so their spread (up to 14%) is the noise.
The chain costs 42 µs per permutation at the margin (4,096 → 8,192) and 64 µs on average at 8,192;
a Merkle-node row of the climb 160 µs at the margin. The butterfly's 17 fewer rows per lane save
94 ms at 1,024 lanes, and its 32 field rows per lane cost at most 516 ms / 32,768 = 15.7 µs each,
everything else in the lane included.

**A linear form grows.** Free products by constants and free sums mean a value can be a long
linear form: a butterfly output after `L` layers has up to `2^L` terms, and the verifier pays one
product per term per row that uses it. The codeword at the queried positions only (117 of `2^12`
at `2^27`) is `117 · 513` terms [E] if every queried point is one form of the 513 coefficients; the
whole final FFT as forms is not worth materializing.

**The schedule.** A word that no row reads and nothing writes holds zero (the slot tails, unused
slots, and the words between a small body and its aligned slot block).

**Not built.** The `SemSrc` syntax for static links (a read of a record at a row fixed by the
reader's own row, with its meaning in `evalSrc` and `book_sound_ports`), and the executor's layout
of two regions so that lane `u` of one meets lane `u + s` of the other.

## 11. Static reads in the program language (2026-12-11)

A region reads a lane's record without calling it: `SP.look c src pos ncarry` (Lean `SOp.look`,
`Effect.look`, `LookPort`; codec `SVB6`, effect tag 7 and a static-port list after the adjacent
ports). `pos` is `StaticAt.shift s` (row `u + s` of `src`'s table for the reader's row `u`) or
`StaticAt.row r` (a broadcast). Its values are the record's `arg0, arg1, fuel_in, ret0, fuel_out,
status, carry..`.

**Meaning.** To the region semantics a static read is a call that spends nothing: its reply is a
record of region `src` that derives (`callRec` adds it to `Runs`' list, so `BookSem` derives it
like a callee). A derivation is finite because an enabled read names a lane that ended with more
fuel than its reader has at the read (one borrow scan per read, `FuelAfter`), and a call's reply
`fuel_out` is at least the caller's later fuel; `book_sound` orders records by
`derivMeasure r = (2^64 - fuel_out) 2^64 + fuel_in` (`compile_fuel_out`,
`compile_calls_fuel_strict`). The compiler invariant `Inv` gained that fuel fact
(`FuelAfter.mono`), which every existing region already met. `book_sound`'s statement is
unchanged; `book_sound_ports` gains `StaticFact` (an enabled read of row `i` holds the record of
row `pos.rowOf i` of its source's table), `static_gives_hExec`, `tooth_static_wrong_row`.

**Placement.** The executor lays a region's table out chain by chain as each chain's head ends
(replacing `chain_order`); a lane runs as a predicted row (a head: the next free row; an adjacent
callee: its caller's row plus one), a read is answered from rows already laid out, and a lane that
read is checked to land on its predicted row. The prover adds one static host per (source,
target) group to `AdjacentLinkCo`.

**Test book** `static_reads` (`staticReadsBook`): a state chain, and a chain whose row `u` reads
row `u + 1` of the first (shift across regions) and its row `0` (broadcast). Tests
`sem_vm::tests::static_reads_prove_and_refuse_lies_at_the_static_links` (a lie in a shift read, in
the broadcast and in a read lane's `fuel_out`, consistent everywhere else, is refused at
`adjacent_link` and verifies with `skip_check("static")`) and
`a_static_read_names_a_lane_that_ran_before` (a read claiming less `fuel_out` than its reader has
fails the reader's rows). Counts [M, Mac, opcount, `measure-4-static-reads.txt`]: 1,024 / 4,096
rows per chain, table 2^23 / 2^25, proof 231,944 / 228,944 B of which the adjacent link (two
adjacent hosts, one shift and one broadcast host) 16,484 / 17,924 B, verifier 34,095 / 36,261
`GF(2^320)` products and 4,472 / 4,214 permutations.

**Satisfiable.** `tooth_static_reads_satisfiable`: the executor's run of `staticReadsBook` on
`(2, 5)` (five lanes, the words `jit.eval_1_vec` gives) meets every hypothesis of
`book_sound_ports`, `StaticFact` with three enabled reads (a shift across regions and two
broadcasts) decided by the kernel through `staticFact_of_lookOk`.

**Different lane counts** (`PortChecks` section 4d). The Rust reduces `N(ρ)` by a degree-2
sum-check over the *source's* `mB` variables of `S_s~(pad(ρ, n), v) A(v)`, `n = max(m, mB)`, and
checks the last round against `shift_eval(pad(ρ, n), pad(ρ₂, n), s) A~(ρ₂)`. `cross_shift_sum`:
`N~(ρ) = Σ_{v < 2^mB} S_s~(ρ ‖ 0, v) A(v)` for `N(u) = A(u + s)` (`0` past the source's last lane),
any `n ≥ m, mB`. `shiftEval_restrict`: that summand's factor, extended over the `mB` variables, is
`S_s~(ρ ‖ 0, ρ₂ ‖ 0)` at `ρ₂`. Both rest on `shift_sum` (the lane identity for any stride) and
`mle_append_zeros` (a point padded with zeros reads the smaller cube). No factor
`Π(1 - ρ₂,hi)` appears: the sum-check runs over the source's cube, not a padded one.
`tooth_cross_shift_unpadded`: summing over the host's cube with the source unpadded is wrong.

**Not done.** The hiding mode refuses static reads.

**Prover growth from 2^23 to 2^25** (counted by phase, `DSIG_SLAB_TRACE` with opcount deltas,
Mac, one run, `measure-4b-static-reads-phases.txt`): commit `BaseMul` 8.91M → 159.4M and opening
`ExtScalarMul` 0.98M → 13.35M; every other phase grows 3.8x or less, except the opening's
`ExtMul` (0.79M → 6.29M). The plan row changes rate: Classical128 2^23 is
`log_inv_rate 2, folds [5, 3], 179 queries`, 2^25 is `log_inv_rate 4, folds [6, 3], 89 queries`,
so the codeword per bit is 4x longer (commit permutations 49K → 655K).

## 12. The `BinPcs` transcript as a program (2026-12-11)

(Section 13 replaces the template hash chain below with a public table and adds the challenge
checks and the query list.)

`panzk/lean/PanZk/Zkvm/SemVmTranscript.lean`: for a plan-table row, a protocol label and a claim
count, `txEvents` walks `BinPcsVerify.coins` and `txStream` gives the absorbed byte stream `S` (every
byte a constant, a data byte or a squeezed-block byte) and the refill positions; `txLanes` the
permutations in the duplex's order (an absorb lane per 136-byte chunk, the last partial chunk
included; a refill lane before the chunk its refill falls in). `txBook`: an entry and one chain
region carrying the sponge (25 words), the last squeezed block (17, the challenges) and a hash
`h_u` (4). Per lane, one permutation of the duplex and:

* its template (42 words: mode, the chunk's and the block's arena cells and parities, the bits of
  the block's byte shift, `A[17]`, `B[17]`) read from the arena, pinned by
  `H(template_u ‖ h_{u+1}) = h_u` (three permutations), `h_0` a constant of the entry;
* `V = (C & A) ^ B` of its chunk `C` of `S` (arena advice): an absorb lane needs `V = 0` (`A, B` the
  constant mask and constants: every label and length byte) and permutes `st ^ C`; a refill lane
  permutes the copy `st ^ V` (`A, B` the prefix mask and the padding), keeps `st`, and checks that
  `S` holds the squeezed block at byte `p + 7` (three conditional 128-bit shifts per word).

**Why templates are pinned by a hash and challenges are carried, not read at fixed rows.** A
static read returns *some valid lane* of the source region at that row (`book_sound_ports`); a
lane whose inputs are free (a constants table, a lane of a chain) can be another lane than the
intended one unless the reader checks its identity. Values are pinned along an adjacency chain
from a lookup-called head (or from the entry). So the transcript's challenges stay on its chain,
and the constant per-lane data is bound by a hash chain whose head is a constant. The same caveat
applies to `staticReadsBook`: its reader checks only `arg0` of the shifted read.

**Tests** (`panzk-zkvm/src/sem_vm_transcript_tests.rs`, on the KAT openings of `pcs_verify_kat.rs`;
the model's coins are `tests/data/binpcs_coins.txt`, written by `BinPcsVerify.coins` under Lean):
`transcript_program_draws_the_model_coins` (c13, c17 with two stages and grinding, c22: `eta`,
`alpha`, every round's challenges, every query index, the grinding word); `transcript_run_proves_and_each_check_refuses_its_forgery` (a label forged consistently, a
template that agrees with it, a squeezed block absorbed altered: each traps, and runs and proves
under the book without that check, `tx_c13_{nov,noh,nob}`); `transcript_binds_the_absorbed_proof_words`
(a proof with one lane value changed draws other coins from `eta` on; the honest run with the word
changed in its arena afterwards is refused by the arena link, and verifies with it switched off).

**Counts** [M, Mac, opcount, one run, `measure-5-transcript.txt`]:

| shape | lanes (refills) | table committed | chain region | proof | verifier products | verifier perms |
|---|---|---|---|---|---|---|
| c13 | 124 (35) | 2^23 | 2^23 | 300,928 B | 152,387 | 6,156 |
| c17 | 190 (39) | 2^24 | 2^24 | 299,336 B | 158,405 | 5,970 |
| c22 | 283 (28) | 2^25 | 2^25 | 302,244 B | 158,498 | 5,989 |

A lane is 839 words (691 AND rows, no field rows), 4 permutations (3 of them the template hash),
46 arena reads (template 23, chunk 9, block 10 when it refills). No field rows; links: arena, exec,
one adjacent chain, the permutation in place.

**Not bound by this program.** The root and the claims are absorbed but not tied to an outer
statement; the openings (fibers, siblings) are the query phase's; the grinding word is drawn but
not checked against `pow_bits`; consumers of the data fields (the field half, the query phase)
must read the same arena words the chain absorbed. No Lean theorem yet that an accepting run
computes `coins`.

## 13. Public tables; the transcript's own checks; whom a static read names (2026-12-12)

**Public tables.** A program may read a table whose content is a constant of the program
(`SP.tread c key tbl pos n`, Lean `SOp.tread`, `Effect.tread`, `TablePort`; codec effect tag 8 with
the rows, no new port list, so every older book's bytes are unchanged). Nothing commits the table:
the verifier knows it. The read's port is `(en, key, vals..)` and the link checks it against the
record of row `pos.rowOf i` of `tableRec tbl j = (!0, j, row_j..)`: the key is the row's own index,
so the port says "the row my key names", and the key must be the row its position names.
*Meaning*: a query `.table tbl key` whose reply `ReplyOk` requires to be `tbl[j]` with `key = j`
(no derivation: the reply is a constant, not a lane). `book_sound` gains `hTable` (an enabled read
holds the row its key names), `book_sound_ports` gains `TableFact` (an enabled read in row `i` holds
`tableRec tbl (pos.rowOf i)`, which exists): one row, not "some valid lane", since the table has no
free inputs. `table_gives_hTable`; satisfiable instance `tooth_table_read_satisfiable` (the
executor's run of `tblBook`, a broadcast read of row 1); teeth `tooth_table_wrong_row` and
`tooth_table_reply_pinned` (no run of `tblBook` returns anything but the row's value).
*Link* (`dsig_slab::adjacent_link`, `RecordSource::Public`): the static host's shift check as
before (targets `Shift(s)`, now also `Shift(0)` = the reader's own row, and `Row(r)`), but `N(rho)`
is not reduced on a segment: the verifier computes `N(rho) = sum_v S_s(rho, v) Y(v)` (or `Y(r)`),
`Y(v) = sum_c gamma_c T_c,tau(v)` from the table's words, one byte-table read per word and the
shift relation's table over `max(m, mB)` bits. One claim per host (on the host), no lane batch, no
source word batch. Rust test `adjacent_link::tests::static_links_to_a_public_table` (a lie refused
and opening without the link, a read of the next row and of a row past the table's end refused).
*A verifier inside a program* would not evaluate `Y`: `N(rho)` is a claim on a public matrix at
the point `(tau_b, gamma, rho)`, the object route C carries (`recursion.md` 2.3: ZoltraaK folds its
claims on the program tensor and on Keccak's matrix by one sum-check per child and leaves the last
evaluation to the root). Ours would be the same: the inner verifier emits `(point, N(rho))` as an
output claim, claims on the same table fold across children, and the outermost verifier evaluates
`Y` once, natively, or (for a structured table such as the transcript's, a function of the plan
row) through that structure.

**The transcript on a public table.** Each lane's template (95 words: the 42 before, then the
challenge masks `M1[17]`, `SEL[17]`, `M0[17]` and the query words' cell and parity) is row `u` of a
public table, read at the lane's own row keyed by `u`. The hash chain (`H(template_u ‖ h_{u+1})`,
three permutations, 46 arena reads) is deleted. A template that agrees with a forged label is
now refused by the table link (`TABLE_LIE` in the executor; verifies with `skip_check("table")`).
Counts before (`70b572a5`) and after, [M, Mac, opcount, one run, `measure-6-transcript-table.txt`]:

| shape | perms per lane | chain region | committed table | proof | verifier products | verifier perms |
|---|---|---|---|---|---|---|
| c13 before | 4 | 2^23 | 2^23 | 300,928 B | 152,387 | 6,156 |
| c13 after | 1 | 2^23 | 2^24 | 305,349 B | 183,188 | 6,574 |
| c17 before | 4 | 2^24 | 2^24 | 299,336 B | 158,405 | 5,970 |
| c17 after | 1 | 2^24 | 2^24 | 309,689 B | 183,655 | 6,694 |
| c22 before | 4 | 2^25 | 2^25 | 302,244 B | 158,498 | 5,989 |
| c22 after | 1 | 2^25 | 2^25 | 310,647 B | 182,518 | 6,687 |

A lane is 911 words (842 AND rows); the chain region keeps its size (1,024-word stride before and
after). The after column also carries the new checks below: the query list's region (`r2`,
62 words a lane, 2^21 at c13's 463 queries) pushes c13 past 2^23, and the verifier's products grow
by the public table's `Y` (95 + 2 columns, a byte-table read per word, at 124-283 rows) and the
second static host. The proof's permutation part fell from 56,598 to 48,678 B (c13).

**The transcript's own checks.** The refill lane that draws a challenge word checks it: the grinding
word's low `pow_bits` bits are zero (`M0`; the model's `pow` refusal), and each query word reduced
to its bits equals the arena's `q_i` (`M1`, `SEL`, nine more arena reads). Region 2 (`qSrc`, a chain
of `Q` lanes) checks the arena's `s_0 < .. < s_(K-1)` against the `q_i`: `q_i = s_(p_i)` with
`p_i < K`, and for `j < K`, `s_j < s_(j+1)` and `s_j = q_(r_j)` with `r_j < Q`; the entry checks
`K ≤ Q`. So the list is exactly the sampled set, sorted and deduplicated, where the query phase will
read it. Tests: `transcript_query_list_is_the_sampled_set` (an entry dropped, one added, a repeat,
two swapped, a position past the end: each traps); `transcript_refuses_the_pow_tampered_case`
(the known-answer case `c17/nonce`, refused by the model with `pow`, traps; the book without the
challenge checks runs it); and the challenge check is the fourth of
`transcript_run_proves_and_each_check_refuses_its_forgery`'s forgeries (a query word one off,
which `tx_c13_noc` runs and proves).

**Whom a static read names.** A static read of row `r` of region `R` holds the record of *some*
valid lane at that row (`book_sound_ports`, `StaticFact`): a lane whose inputs the program did not
pin is any run of `R` the prover cares to lay out there. Position alone names the intended lane
only when the row's content is fixed by something the verifier pins:
* a public table (`TableFact`: no free inputs, the row is a constant);
* a chain whose head is pinned at its row (read statically by a lane the verifier pins, which checks
  the head's inputs), each later row pinned by the adjacent link to the previous row's callee;
* a lane whose record the reader checks in full against values it already holds.
Checking an index word (`arg0 = u + 1`) is not enough: a second chain carries the same indices.
The forgery against `staticReadsBook` went through (a proof that the program on `(5, s0)` returns
the answer of the chain from another `s0`, laid out first, verified); the book's start now reads
row 0 of the chain after both calls and checks its inputs `(0, n, s0)`, and the forgery is the
refusal test `a_static_read_trusts_only_a_pinned_row` (every forged lane is a valid run; the start
traps; the proof is refused). No Lean statement: it is a property of a program, not of the machine
(the machine's fact is `StaticFact`, already stated as "some lane at that row").

**The duplex, word by word** (`SemVmTranscript` section 5, Lean): `absorb_block` (absorbing a whole
136-byte block from its start is `keccakP12` of the sponge with the block's 17 words xored into
the rate, word `j` the xor of bytes `8j .. 8j + 7` at their places) and `refill_copy` (the copy a
refill permutes is `keccakP12` of the sponge before the block with the words of the bytes absorbed
so far and of the padding xored in). Not proved: that a lane of `txSrc` computes those words from
its template and arena reads (a statement about `evalSrc` of the 911-word lane), and that
`txEvents`/`txStream` lay the bytes out in `coins`'s order. Those two are the missing links of
"an accepting run computes `coins`".

**Every proof field and what binds it** (transcript half).
* Bound by being absorbed (every later challenge depends on them): the 64 lane values per claim,
  each round's `(c0, c2)` and fold terms, the inner roots, the final coefficients, and the nonce
  when `pow_bits > 0`.
* The nonce when `pow_bits > 0`: also checked, the grinding word's low bits zero.
* Constants, checked against the public table: the protocol label, the descriptor, the claim
  count, every label and length prefix, `"squeeze"`, the zero bytes past the stream's end.
* Squeezed blocks: each checked where it is absorbed by the refill lane that squeezes it.
* Query indices: drawn, reduced to their bits, checked against the arena's `q_i`, and delivered as
  the checked sorted, deduplicated list `s`.
* Not bound by this program: the root and the claims (absorbed, but not tied to an outer
  statement); the nonce when `pow_bits = 0` (not absorbed; the model refuses a nonzero one with
  `shape`, which a decoder or the query phase must check); the openings (fibers, siblings: the
  query phase's); and whatever reads the data fields later must read the same arena words the
  chain absorbed.


## 14. The query phase's hash-bound part as a program (2026-12-12)

`panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean`, `vpBook`: the transcript program (`txEntrySrc` now takes
the query phase as its continuation; `txBook`'s bytes are unchanged) followed, per stage `s`, by two
chains, each head called by the entry with all its inputs and each later lane bound to its
predecessor's call by the adjacent link. No static reads.

* **Leaves** (region `3 + 2 s`), a lane per queried fiber: the fiber's symbols, its leaf digest
  (TurboSHAKE256, domain `0x1A`, one permutation per 136-byte block), and the queue's item `j`
  checked to be `(2^h + q_j, digest)`. Stage `0` reads `q_j = s_j` from the transcript's list and the
  base words; a later stage derives `q_j = prev[pp] >> k` from the first unconsumed index of the
  stage before, checks the arena's `L_s[j]`, and takes each symbol `t` either from the folds of the
  stage before (`F_{s-1}[pp]`, when `prev[pp] = q 2^k + t`) or from the sent symbols (`fill`). The
  last lane checks that the sent symbols were exactly the opening's count.
* **Climb** (region `4 + 2 s`), a lane per Merkle node, the model's merge order on one queue: the
  front item with its partner if the next item is it (`m = n ^ 1`), else with the next sibling
  (`sp < nsib`, its seventh word two bytes); `Q[tp]` must be `(n / 2, node)`; at index `1` the node
  must be the root (stream bytes at a compile-time offset: the words the transcript absorbed) and
  every sibling used.
* **Entry**: the counts (`nbase = K 2^k`, `next = 0` at stage `0`; `nbase = 0` later), the chains,
  and with `pow_bits = 0` the nonce `0`.

**Merkle layout, by count.** One queue gives exactly the model's nodes, one permutation each, with
no lookup: a lane reads the queue's front (one or two items), the next sibling and the item it
writes, all at positions it carries. At c22 the climbs are 976 + 636 lanes; one row per query per
level would be 177 × 13 + 167 × 11 = 4,138. At 2^27 that is the model's 2,980 nodes against 5,253.

**What pins each read.** Queue items: each is checked equal to what the lane at its position
computes, and read only below the next free position. Stage lists: the transcript's checked `s`, or
checked by the lane that derives the entry. Roots: the stream words the transcript chain absorbed.
Opening words and counts: the Merkle checks and the derived counts. The folds `F_s`: only by the
next stage's Merkle check (they are the prover's committed symbols there); that they are
`foldFiber` of stage `s`'s fibers, and that the last stage's equal the final codeword, is the field
half, not built. Refusal tests with forgeries: a leaf item and a node item that are not the hash of
what they claim, a base count one short with the words there, an extra sibling, a nonzero nonce, a
later stage's list entry and count.

**Lean.** `qstep`/`qrun` model the climb lanes; `qrun_iff_rootFromOpening`: on leaves that are
nonempty, strictly increasing and below `2^h`, the chain reaches node `root` with every sibling
used iff `rootFromOpening h leaves sibs = some root` (through `qrun_climb`, `qrun_climb_none`: a
level's lanes do what `climb` does to it, since a level's last item never pairs with the next
level's first; `climb_shape`: the next level is halved, increasing, nonempty).
`qrun_satisfiable`, `tooth_qrun_needs_increasing`. Not proved: that a compiled lane computes
`qstep` (a statement about `evalSrc` of the region, the same missing link as the transcript's), and
that the leaf lanes compute `fill`, `dedupSorted (prev.map (· >>> k))` and the leaf hashes.

**Tests** (`panzk-zkvm/src/sem_vm_query_tests.rs`): `query_phase_accepts_the_honest_openings` (c13,
c17, c22; lane counts = fibers and nodes); `query_phase_refuses_the_tampered_openings` (every KAT the
model refuses with `merkle:0`, `merkle:1` or `shape` that reaches the query phase traps: c13
`base_fiber`, `sibling_extra`, `sibling`, `sibling_missing`, `base_pop`, `base_ext`, `nonce_nonzero`;
c17 `ext_fiber`, `ext_pop`, `ext_push`, `inner_base`, `sibling1`; c22 `ext_fiber`; the four
fixed-count `shape` cases have no advice of the row's layout; `params_queries` traps in the
transcript); `query_phase_run_proves_and_each_check_refuses_its_forgery` (five forgeries, each run
and proved by the book without its check; a changed advice word refused by the arena link);
`query_phase_later_stage_list_and_count`.

**Counts and times** [M]. Committed table: c13 2^24 (as the transcript alone), c17 2^25, c22 2^26.
Proof 355,133 / 426,091 / 466,069 B; verifier products 250,838 / 336,770 / 345,244 and permutations
8,312 / 10,398 / 11,677 (Mac, opcount, one run). Prove / verify at 8 threads on hbox, release,
`-C target-cpu=native`, min of 3, 1-minute load 1.27 to 1.41 at the start of each run: c13 749 / 6.5
ms, c17 997 / 8.9 ms, c22 1,459 / 9.0 ms. 2^27 [E]: three stages, about 2^27 committed, about 3 s.

**Every proof field and what binds it** (with section 13). Fibers (base and sent) and siblings:
the Merkle checks against the root and the inner roots. Their counts: checked against the counts
the program derives. The nonce with `pow_bits = 0`: checked zero. The root and inner roots: read
from the stream words the transcript absorbed. Not bound: the root and the claims to an outer
statement (they are arena words at compile-time stream offsets; the entry returns one word, so an
outer statement needs the entry to expose them, as `ArenaHashPtr` does for roots); the fold
challenges and the final coefficients as the field half's inputs (the transcript carries the
challenges; the field half is not built).

## 15. The field half, the field checks and the statement (2026-12-12)

`panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean`, `vpBook`, is now the whole of
`Dsig.Spine.BinPcsVerify.verify` for one opening, after the transcript (section 13) and the
query phase's hash-bound part (section 14):

* **Folds** (in every leaf lane, `foldSP`): `foldFiber` of the lane's fiber at its index `q`. At
  level `loc` (`m = k - 1 - loc`) pair `u` has `x = twiddle(step + loc, q 2^m + u)` and
  `y = point(step + loc + 1, q 2^m + u)`; both are `GF(2)`-linear in the index's bits and `u < 2^m`,
  so `x = X(q) + twiddle(.., u)`, `y = Y(q) + point(.., u)` with `X`, `Y` linear forms with constant
  coefficients over the bits of `q` (one field slot per bit). A level costs one product `b Y(q)` and
  one per pair: `2^k + k - 1` products per fiber (the model's count is `2 (2^k - 1)`). The fold is
  checked against the arena's `F_s[j]` (the symbols the next stage reads, so `F_s` is no longer
  advice pinned only by the next Merkle check), or at the last stage against the final codeword's
  entry `q`.
* **Final codeword** (region `3 + 2 S`, one lane, `fcwSrc`): the absorbed final polynomial in the
  codeword's order and the `finalVars + 1` `fcLayer`s with the twiddles as coefficients of linear
  forms, kept as terms by the emitter and made one slot every `mat = 4` layers (a product by `1`), so
  a form has at most 16 terms. Every entry is checked against the arena table the last stage's
  leaf lanes read at their fiber index.
* **Field checks** (region `4 + 2 S`, one lane, `fieldSrc`): per claim the column check
  (`laneDot`, 63 products); `sigma` by Horner (319 products) over the rows of the combined lanes
  (`Σ_i eta^i lanes_i`, a `64 × 64` bit transpose per limb, word operations); the claim chain (a
  fold round 4 products, a tail round 2; `a^2` is a Frobenius term, free); `P_low~(r_tail)`
  (`hcTransform` is sums, then `2^finalVars - 1` products); `W~(r')`: the powers `alpha^u`, `u < 64`
  (62 products; `alpha^64`, `alpha^128`, `alpha^256` are Frobenius terms), `sTab`, `tTab` as linear
  forms with the dual tables as coefficients, and per claim `Σ_b tTab[b] Σ_a sTab[a] prods[i'(a, b)]`
  (`i' ↔ (i' mod 5, i' mod 64)`), `prods[i'] = w^(2^i') Π_t (1 + r'_t + z_t^(2^i'))` with the
  Frobenius powers free: `320 wordVars + 325` products per claim; then `claim = P_low~ W~`.
* **Statement**: the entry runs in the `ArenaHashPtr` mode and returns the cell of
  `stmtDigest root claims` (TurboSHAKE256, domain `0x2E`, 32 bytes, of the root, six zeros and the
  claims' bytes), computed from the stream's words. The row, the protocol label and the claim count
  are the program's constants (its book).

**What binds each field now** (with sections 13 and 14): the folds `F_s` are checked by the lane
of the fiber they fold; the codeword table by the codeword lane; the claims, the lanes, the round
messages, the fold terms and the final polynomial are stream words the transcript absorbed and the
field checks read; the statement cells by the entry. Not bound by the program: the row, the
protocol label and the claim count, which are the book's constants (an outer statement names the
book).

**Lean.** `verify_ok_iff`: `verify` accepts exactly when the claims and the counts are the row's
and `colsOk`, `sumcheckOk`, the grinding word, the nonce and `queryPhase` hold, the checks the
program makes. Not proved: that each compiled region computes the model's function it checks
(`txSrc` the coins, a climb lane `qstep`, a leaf lane `fill`, the leaf hash and `foldFiber`,
`fcwSrc` `finalCodeword`, `fieldSrc` `colsOk` and `sumcheckOk`, `stmtWords` `stmtDigest`):
statements about the regions' `evalSrc`, run by the known-answer tests, not proved.

**Tests** (`sem_vm_query_tests.rs`, run on a clean export of `34773679` with these files on hbox):
`verifier_program_gives_every_case_the_models_verdict` (all 51 cases: 41 run and get the model's
verdict; 10 have no advice of the row's layout and are refused by construction: the four decode
cases, the two claims cases, the four fixed-count shape cases); `query_phase_final_codeword`
(`offcode0/hit` traps and runs and proves without the fold check; an unread codeword entry
changed traps and runs and proves without the codeword check); `field_checks_refuse_on_their_own`
(with the query phase off, the eight c13 ringswitch and sumcheck cases trap and run without the
column and sum-check checks); `verifier_program_states_the_root_and_the_claims`.

**The emitter.** Books are emitted by `lake env lean --run`, which interprets: a Frobenius term
`x^(2^f)` costs `f` squarings of its constant coefficients in the interpreter (so the field checks
take one Frobenius step at a time), and a lane's compile is quadratic in its values (list
environments). The c13 book takes about three minutes, c22 about 25; the c22 book is 13 MB
(1.3 MB compressed).

## 16. The field half as chains, and the link batch's weights (2026-12-12)

Section 15's codeword and field checks were two single lanes, 8,192 and 65,536 words at c13
(131,072 and 262,144 at c22). They are now eight regions of uniform lanes (`SemVmQueryPhase`
sections 3 and 4): the codeword as two butterfly chains (`A = vars / 2` layers, then the rest; the
values between them advice checked by the lane that computes them), a lane per claim (column
check, combined-lane prefix), `W` as a chain of eight Frobenius indices per lane with
`z^(2^i')`, `w^(2^i')` and the sum carried, `frobCoeffs` in one lane, `sigma` as a lane per limb,
`P_low~` as a lane per 16 coefficients, and the claim chain with the end in one lane.

| c13 region | words | lanes | AND rows | field rows |
|---|---|---|---|---|
| codeword, first chain | 512 | 16 | 304 | 8 |
| codeword, second chain | 2,048 | 8 | 524 | 48 |
| claims | 8,192 | 1 | 3,798 | 129 |
| `W` | 2,048 | 40 | 428 | 82 |
| `frobCoeffs` | 4,096 | 1 | 1,176 | 135 |
| `sigma` | 4,096 | 5 | 1,052 | 66 |
| `P_low~` | 1,024 | 4 | 352 | 21 |
| end | 1,024 | 1 | 426 | 18 |

**What was slow was not the width itself.** The proving time (51.7 s at c13) was the arena link's
claim batch: `SegClaims::weights` built a dense `eq` table over the host's whole lane
(`2^(6 + word_vars)` entries) for each of the `4 · ports` claims a host leaves, so a lane of `P`
ports and `W` words cost `P · 64 W`: 34 s for the claims lane alone. A claim's point ends in Boolean
coordinates (the port's word, the pointer's port), so its `eq` table is zero off one block; the
weights now cost each claim its other coordinates' table. Proof bytes are unchanged (c13 digest
`2c20907c679e3d22` before and after, 51,704 ms and 823 ms).

Prove and verify, hbox, 8 threads, min of 3 (load 2.7 to 3.5, an orphaned process of this lane's
earlier run using two cores), beside the hash-bound part alone (section 14):

| shape | committed | prove | verify | proof | hash-bound part alone |
|---|---|---|---|---|---|
| c13 | 2^25 | 779 ms | 37.9 ms | 1,012,781 B | 2^24, 749 / 6.5 ms, 355,133 B |
| c17 | 2^27 | 1,646 ms | 45.5 ms | 1,431,585 B | 2^25, 997 / 8.9 ms, 426,091 B |
| c22 | 2^28 | 2,449 ms | 60.8 ms | 1,815,893 B | 2^26, 1,459 / 9.0 ms, 466,069 B |

The proof and the verifier's time grow with the ports per lane (every port's claims are proof
elements, whatever the lane count): the claims lane reads about 230 cells, `frobCoeffs` about 220.

Books: c13 1,118,042 B (was 2,046,506), c17 1,379,233 B (5,367,544), c22 2,132,014 B
(12,978,007), q18 1,621,932 B (8,892,175). A book's size follows its regions' AND rows (about
75 bytes each) and field terms (about 50 bytes each): `frobCoeffs`' 4,096 constant coefficients
(the dual table) are about 200 KB of every book, the transcript about 175 KB. Emission: 65 to
140 s per shape, 484 s for c13 and its ten variant books (c22 was 25 minutes).
