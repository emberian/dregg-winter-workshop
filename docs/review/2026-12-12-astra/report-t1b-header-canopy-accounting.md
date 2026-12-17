# Target 1b review: header, canopy paths, and 384-bit accounting

Reviewed repository: `emberian/dregg-winter-workshop` at `16e43650d431d42f679033d6e10435277a82b584`.

## Scope and status

This lane reviews only Target 1's last three bullets: the proposed header and cross-protocol separation, the proposed canopy-path encoding, and the 384-bit accounting (including the list-decoding charge discussed in `notes/explore-pcs.md` section 11). I did not run builds or tests on this shared desktop.

The tree is still in the expansion phase described by `notes/wire.md` section 9: the typed transcript work is present, while the canopy proof encoding and the 384-bit constant flip are not. I therefore distinguish defects in the proposed format from implementation gaps that are expected before F; an unimplemented planned step is not treated as a finding.

I read `docs/review/2026-12-12-astra/brief-review.md` and `dsig-v2/notes/wire.md` in full, and began from the invariants stated in sections 2.3, 3.3, 4.3, and 9: headers must distinguish protocols/programs/shapes/modes without labels; embedded openings begin on a block boundary; canopy paths accept exactly the leaf sets accepted by the merged encoding, including repeated samples and upper nodes sent once; and every affected security envelope must still meet its stated target at 384 digest bits.

## Findings

I found no security finding in the assigned scope. In particular, among the production modes and
PCS shapes I followed, I found no pair of protocols, programs, shapes, or encodings that has the
same proposed header; no canopy proof that accepts a leaf assignment rejected by the merged proof
without also producing a Merkle collision; and no shipped row whose required integer query count
changes when the binary digest is shortened from 400 to 384 bits.

This is a review of the specified format, not an endorsement of code that is already complete. The
current tree still has 50-byte binary digests, the old byte-framed header, and only a helper that
extracts canopy nodes. The implementation conditions and tests below are therefore pre-flip gates.

## Checks that held

### 1. Header and cross-protocol separation

The proposed header in `notes/wire.md:202-222` is injective for the distinctions assigned to this
lane, assuming the byte-string encoder remains length-prefixed and the fixed-width words are
written in the stated order:

1. The format word separates this wire from its predecessor.
2. The length-prefixed application context separates protocols. The four production SemVM entry
   points already use four distinct contexts at `panzk/crates/panzk-zkvm/src/sem_vm.rs:91-94`:
   plain PCS, OuterLab71, hiding, and oblivious hiding.
3. The word descriptor separates target, rate, query count, grinding, final size, fold schedule,
   opening encoding, and domain offset. Thus two PCS shapes cannot collide merely because they
   happen to have the same number of transcript calls, and merged and canopy proofs cannot be
   reinterpreted as one another. The existing descriptor uniqueness check over the shipped rows is
   useful evidence, although F must update it for the word descriptor.
4. The layout is canonical and includes the segment names, word counts, offsets, and axes; it
   separates two applications of the same program book to different slab shapes.
5. The six-word program digest separates programs. The current program-book digest covers the
   book name, root mode, regions, ports, effects, and field metadata, while the statement separately
   includes the sponge kind/domain/rounds (`sem_vm.rs:1481-1525, 1845-1847, 2359-2372`). This
   separation matters because `with_hash_kind` deliberately changes the active hash without
   changing the loaded book digest (`sem_vm.rs:1528-1537`). F must retain those two hash-kind
   words among the program-fixed public header words. A collision after that is a digest collision,
   not a parse ambiguity.
6. The program-fixed public values separate statements, and the six-word commitment root separates
   commitments.

I also followed the proposed inside-a-proof handoff through the current slab call graph. Claim
consolidation can absorb a final claimed value immediately before `pcs::open`; the verifier mirrors
that at `dsig-v2/crates/dsig-slab/src/slab.rs:439-468`. Therefore the required `align()` cannot be a
comment or a property of only the common no-batch case: it must flush any pending words after
`consolidate`/`consolidated` and before both the internal- and external-PoW PCS entry points. With
that placement, the opening receives the 25 duplex state words at a genuine block boundary, and no
application-specific pending word can become the first word of the PCS schedule. A bare PCS opening
need not acquire this extra boundary; it writes its own complete header.

I tried two cross-mode reinterpretations and did not elevate either to a finding:

- After a squeeze, forgetting a byte position at the handoff does not lose live transcript state:
  the proposed duplex is word-oriented, and the next opening action absorbs, which intentionally
  discards unread rate output. The state and mode still have to be handed over exactly.
- Internal PoW nonce zero and an empty external-PoW byte string can be made to absorb the same word
  in isolation. They do not create a false verifier acceptance: both modes prove the same PCS
  relation, both charge the same configured grinding work, and an external verifier supplies and
  checks its expected payload. A real nonempty consensus header cannot be replaced by the internal
  nonce. This is worth pinning in a mode test, but it is not a protocol-confusion attack.

Four details are mandatory when F lands: use the specified six-word program digest rather than
routing it through the seven-word application-`Digest50` representation planned for
`absorb_app_digest` (`transcript.rs:81-85`, `notes/wire.md:886`); retain the active hash kind's domain
and round count beside that digest; make encoding and domain offset actual descriptor words rather
than labels that the new duplex ignores; and perform the symmetric alignment in every
inside-a-proof prover and verifier route, including external PoW.

### 2. Canopy-path encoding

I compared the proposed decoder in `notes/wire.md:391-412` with the current merged decoder
(`dsig-v2/crates/dsig-field/src/merkle.rs:127-160, 330` and
`dsig-v2/crates/dsig-binfield/src/pcs.rs:917-949, 2480-2603`). The claimed equivalence holds under
the same no-Merkle-collision event already required by the merged proof.

For one stage of height `h`, let `c = min(h, ceil(log2 t))`, where `t` is the configured number of
sampled queries. The encoding sends exactly the `2^c` nodes at depth `c`, left to right. Hashing
that fixed-length array once produces the commitment root. For each raw sampled index `i`, the
fiber digest and the `h-c` siblings reconstruct the unique depth-`c` node numbered
`i >> (h-c)`. Consequently every path is tied both to its claimed position and to the one canopy
already tied to the root. Omitting, duplicating, reordering, or appending a canopy or sibling must
be rejected by the fixed-length decoder rather than ignored.

The edge cases also line up:

- **Repeated samples.** The canopy format retains raw draw order and checks a repeat again. If two
  copies of the same index supply different fibers but reach the same root, the first differing
  node on their paths is a Merkle collision. The merged format checks the one deduplicated fiber;
  absent a collision, both therefore permit the same value at that position.
- **Queries that collapse after a fold.** The later-stage fiber omits the one symbol computed from
  the preceding trajectory. If two trajectories collapse to one later position and compute
  different omitted symbols, their completed leaf digests cannot both follow valid paths to the
  same canopy node without a leaf/node collision. This supplies the equality that the merged
  format obtains by sorting and deduplicating the shifted indices.
- **Top levels sent once.** All paths stop at the canopy. Because the complete ordered canopy is
  hashed to the root once, a prover cannot choose a different upper sibling for different queries.
- **Full canopy.** If `c = h`, there are no path siblings and the canopy is the ordered leaf-digest
  vector. The same argument degenerates correctly to hashing that full vector to the root.

This is an acceptance-set statement, not a claim that an arbitrary serialized merged proof can
always be converted to a canopy proof: a merged frontier node need not reveal its descendants. For
an honestly built tree, or in the soundness experiment conditioned on no hash collision, the two
encodings accept exactly the same committed leaf assignments. That is the statement the planned
Lean `rootFromPaths` theorem should use. An unconditional theorem asserting literal preimage
uniqueness would be too strong.

The present `open_with_canopy` does not yet implement this wire format. It extracts each complete
tree level (`pcs.rs:1986-1995, 2188-2238`) and then produces the ordinary sorted/deduplicated merged
opening (`pcs.rs:2267-2288`). Its test at `pcs.rs:3107-3117` checks only that each extracted canopy
hashes to the expected root. That is consistent with the staged plan, but it is not evidence for
repeat or collapse handling. Those cases need direct tests before F.

### 3. Independent 384-bit accounting

I ported the integer arithmetic of `accounting.rs` to a scratch BigInt/rational calculation and
parsed the checked-in plan rows rather than trusting `notes/wire/accounting.txt`. I separately
evaluated the ZK-BaseFold rows and the two hiding query rules. I did not invoke Cargo or Lean.

At adversary budget `t = 2^64`, the digest-only terms at `D = 384` are:

```text
classical: 4 t^2 / 2^D = 2^(2 + 128 - 384) = 2^-254
QROM: (1016071/10^6) 6380 t^3 / 2^D
      = 2^-(384 - 192 - log2(6380) - log2(1.016071))
      = 2^-179.337658...
```

The corresponding 400-bit levels are `2^-270` and `2^-195.337658...`. Both 384-bit collision
terms remain far below the `2^-128` target; in the tight rows the proximity term, not the digest
term, determines the integer query count.

My row-by-row results were:

| family | independently checked at 384 | one fewer query |
|---|---:|---:|
| transparent PCS plan | 104/104 meet | 104/104 miss |
| Standard128 ZK-BaseFold subset | 123/123 meet | 123/123 miss |
| Standard128 ZK-Ligero | 307 queries meet | 306 miss |
| `zk_pcs` feasible shapes, `word_vars = 7..53` | no count changes from 400 | n/a |

The closest transparent classical row is the `bit_vars = 26` row. With agreement
`270465/2^20`, 88 queries, and 20 classical grinding bits, its round-by-round level is
`192.032750...` bits and its classical envelope is `128.032750...` bits; 87 queries give only
`126.077832...` envelope bits. The closest named QROM transparent row (`bit_vars = 13`) has
637-query envelope `128.032789...` bits and 636-query envelope `127.617754...` bits. For the
Standard128 Ligero rule, 307 queries give `128.488095...` QROM bits while 306 give
`127.658020...`. The tightest feasible `zk_pcs` shape retained about `0.00177` bits of margin at
384, so even that f64-derived integer count does not cross a boundary.

The list charge is present rather than silently assumed to be one. In Rust,
`accounting.rs:627-652` charges the Johnson list bound `l` to batching, ring switch, and sum-check:

```text
rbr = max(l(K-1)/q, 319l/q, 2l/q, theta^t 2^-credit + mca/q^2)
soundness = l(K-1+319+2w)/q + mca/q^2 + theta^t 2^-credit
```

Lean states the same summed bound at `Dsig/Spine/Batch.lean:1320-1327`. The query and MCA terms
are charged once, which is correct: they are the event that the received word is not close to the
bounded list, not a separate bad event for every list member. The absent whole-proof theorem that
composes every consumer with this list is the already-declared gap in the brief; I found no new
arithmetic consequence that makes one of the PCS rows fail. The proposed F edit must still replace
the remaining literal 400s in both Rust (`STANDARD128`, the unique-decoding query helper, and the
envelopes) and Lean (`Batch.lean:1919-1931`) so the implementation actually proves the arithmetic
checked here.

## Pre-flip tests I would require

The current tree does not contain the new decoder, so these are proposed targeted test names and
the exact commands I would ask the owner to run after adding them; I did not run them here.

```text
cargo test -p dsig-field --lib -- duplex::tests::align_flushes_pending_words_and_preserves_state --exact
cargo test -p dsig-binfield --lib -- pcs::tests::header_separates_target_encoding_domain_program_and_protocol_mode --exact
cargo test -p dsig-binfield --lib -- pcs::tests::canopy_paths_match_merged_on_repeats_collapses_and_full_canopy --exact
cargo test -p dsig-binfield --lib -- pcs::tests::canopy_paths_reject_wrong_length_order_fiber_and_sibling --exact
cargo test -p dsig-binfield --lib -- accounting::tests::binary_rows_are_tight_at_384_bits --exact
```

The canopy equivalence test should use a deterministic transcript that actually contains (a) an
identical raw query twice, (b) two distinct raw queries that collapse after a fold, and (c) a stage
where `c = h`; merely sampling until one happens would make the test probabilistic. The header test
should mutate one field at a time and compare the transcript state after alignment, including the
claim-batch and external-PoW routes.

## Not reached

- I did not run Rust, Lean, or generated-artifact checks on this shared desktop.
- I did not review the other Target 1 bullets, coprocessor transcript schedules, or hiding-mode
  privacy. I inspected those files only where necessary to follow the assigned handoff and
  accounting claims.
- There is no canopy decoder or new `rootFromPaths` theorem to audit at this revision. I reviewed
  the proposed acceptance relation and the existing merged verifier it must match.
- I did not attempt to prove collision resistance of TurboSHAKE256, the named proximity hypothesis,
  Fiat-Shamir, or the known missing whole-proof list-composition theorem.
- I did not audit systems that deliberately keep non-binary 400-bit application digests; the 384-bit
  claim here is only for the binary commitment/opening family identified in `notes/wire.md`.
