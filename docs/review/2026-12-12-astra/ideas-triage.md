# Triage of the outside model's idea reports and zkVM analyses

2026-12-12. Written by a read-only agent of the workshop's coordinator, who had it judge each idea
against the workshop's own notes (structure.md, wire.md, hiding.md, explore-pcs.md, recursion.md,
proximity-lean.md, MAP.md). The reports themselves are not in this repository: twelve `ideas-b*.md`
and three `analysis-semvm-*.md`, written against `a774fe46`, kept in
`~/archive/locke-reports-2026-12-12/dww/`. Nothing here was built or run; claims checked against
code are marked "checked", everything else is taken from the reports or the notes.

The outside reports converge on one strong idea, which three of them reach independently. Most of the rest is either already built or planned in the notes, or would only matter outside the three pieces of work in flight. I built nothing and ran nothing. The claims I checked against code are marked "checked"; everything else is taken from the reports or the notes.

## Shortlist, best first

**1. Replace the 64 lane values per claim with a few scalar rounds** (b2 §3, b1 §3, b4 §1; b3 §2 has a related variant of the same weight W).
- **The idea:** the 64 lane values per claim (2,560 B) and the ring-switch weight W are swapped for six scalar send-and-draw steps that walk up the subfield tower (240 B). The verifier's endpoint becomes about 64 terms of 21 factors each.
- **Why it is credible:**
  - Three reports reach it independently.
  - b2's error argument is sound as written: if the sent value Y is wrong by ε ≠ 0, the new discrepancy Δ + σ(ε) + aε vanishes for exactly one challenge a. That gives 6/|E| per list member in place of the 319/q ring-switch term. This does not change any query count; the field terms are not what binds.
  - The cost it removes is measured: W evaluation is 7,360 of the opening's 26,707 data products at 2^27 (`recursion.md` 1.2).
- **What it buys:**
  - (a) Shrinks three of the verifier program's port-heavy regions: claims (608 ports), `frobCoeffs` (232) and `W` (103) of 2,021 at `vp_c22`. At the S5 end state the opening is most of the remaining products, so this moves the floor.
  - (b) A short discrepancy argument instead of the `RingFrobCoeffs` weight.
  - (c) The largest gain. The lanes are 320K of the 320K + 20f₀ − 5 words that route (i)'s rank check must cover (`hiding.md` 5.5). The check is about 28M products per claim and 74.8M at 2^27 with 8 rows. With the lanes gone the check shrinks, fewer uniform rows are needed, and small hiding tables may become possible. b4's six cancelling mask pairs give exact simulation for the new sends.
- **First experiment:** b2's own falsifier, a script in GF(16) ⊂ GF(16³). Expand two steps by coordinates and by the twisted terms; perturb the first Y and check its repairing challenge has exactly one root. Then prototype it in `pcs.rs` behind a descriptor flag.
- **What it breaks:** every BinPcs proof byte, `BinPcsVerify.lean`, the known-answer files, and `OpeningMask`'s hypotheses. It has to be folded into the wire switch's flip F or wait for a second flip; that is your call.

**2. Build the next stage's tree by re-encoding the coefficients instead of folding the codeword** (b1 §1).
- **Checked:** `pcs.rs:2305` runs `fold_code` over the whole stage code to build the next tree.
- **The idea:** the honest next codeword is determined by about H+1 coefficients, so re-encode them with the additive FFT at step f on the coset. b1 counts about 24M against about 493M base products. The "sufficient statistics" half (two 64×64 matrices for the first stage's messages) is separate and riskier.
- **What it buys:** a prover-only change with every byte identical. It speeds up the transparent open (448M products at 2^27), the hiding uniform open (523M) and each recursion step's time.
- **First experiment:** swap the call at one stage boundary, assert the inner root is unchanged on the known-answer shapes, and count operations with `opcount`.

**3. Feed wiring straight into the claim batch as a linear claim** (b4 §3).
- **Checked:** `wiring.rs`'s header states the wiring as Σ W(x)m(x) = target, which is linear in the bits. Transparent wiring proves it with its own per-block sum-checks; the hiding version is `WiringZk`, a masked sum-check over the whole table (187 ms of `tree 13`'s 1,599 ms).
- **What it buys:** wiring becomes one more sparse-weight term. That removes the `WiringZk` twin (`hiding.md` §8 item 1) and the wiring rounds.
- **Not checked:** I found sparse `Weight`/`Gather` terms in `pointer_link.rs`'s local batches, but did not confirm that `claim_batch.rs` takes bit-level sparse weights.
- **First experiment:** on `tree 13` transparent, compare verifier products and rounds before and after.

**4. End each region's check at a residual linear claim** (b2, its "breakthrough" section: send only A per region).
- **What it buys:** removes about 248 of the regions' 273 sum-check rounds at `vp_c22`, and 21.6 KB of 25.3 KB of region bytes. Rounds × c_r is the term `structure.md` §2 says dominates H after S1.
- **The catch:** the residual's weights are the constraint rows at the endpoint. That is public-matrix work, so this is only worth it together with carried claims (`structure.md` §9 item 5).
- **First experiment:** b2's own test. Count the new terminal's verifier products against the inner sum-checks it removes, on `vp_c22`.

**5. Decide before F whether Merkle node hashes carry their address** (b4 §4, b1 §2).
- **The idea:** both ideas need every node hash to include tree id, height and index. b4 §4's argument for the unopened stage-0 siblings, which `hiding.md` 5.5 lists as not covered, rests on it.
- **Why now:** per `wire.md` 3.1, a node block uses words 0–12 of 16 data words. The address fits in words 13–15 at no extra permutation cost, and F re-fixes the node format anyway. After F it would take another flip.
- **First experiment:** b4's four-leaf erasure check on paper, then a decision for you.

**6. A Lean route to Merkle binding: the "frozen-read" lemma** (b12 §1B).
- **The idea:** at the first draw after a root is bound, snapshot the hash dictionary. Charge collisions and late fills of already-named digests. Every accepted opening then reads the snapshot word.
- **What it buys:** a route for need (4) in `proximity-lean.md` §6. It avoids the always-true "Collision ∨ P" statements that MAP §4.2 flags. At 384-bit digests the cost is M(3M+R)/2^384, about 2^-254 at 2^64 calls.
- **First experiment:** the height-one lemma in Lean, including a root submitted before its preimage.

**7. A width-two automaton for each affine round message** (b12 §2).
- **What it buys:** a proof device for honest list members beyond `constMember_honest`. Checked: that theorem is at `BinPcsVerifySound.lean:208` and zeroes every correction. It would also give a checked generator for `stage_rounds_transpose`.
- **First experiment:** b12's own falsifier. Compute a 3×3 minor across one bit cut at small w; any nonzero minor kills the width-two claim.

## Remaining ideas, one line each

**b1**
- §2, short hashes in buckets with two tolerated bad paths: speculative. It goes against your 48-byte decision (`wire.md` 0a), and the quantum version has no proof.
- §4, reset the polynomial and raise the rate at each root: speculative. b1 itself declines it at 2^28 (gain under 7%), and it puts a new lemma on the query phase, the hardest open Lean item.
- Virtual fiber / row interleaving: already considered (`structure.md` 4.4, `tiling.md` 2.3(a)); it is yours to decide, and the fixed point does not need it. b1 adds a degree-one verifier formula; it needs a new commitment.
- "Stop grinding": contradicted for (a). Grinding costs the verifier one permutation. Removing it adds about 15 queries at roughly 38 permutations each in a verifier inside a proof (`wire.md` §0).

**b2**
- §1, one affine terminal across all link hosts: mostly planned (ports as rows for the other links, item 4; carried claims, item 5). The new part (a zero-start index sum-check that never sends the target's evaluation) is speculative. Its 93,884 → 6,360 B figure is unchecked.
- §2, put pointers in mask words to bring `tree 13` from 72.35M bits under the 67.1M-bit (2^26) cliff: speculative. The seven free slots per lane are unverified.
- §4, Fenwick-tree batching of reads across proofs: outside (a)–(c).

**b3**
- §1, prove a successful call once for every larger budget: outside (a)–(c). The zkHOL analysis's 2^(h+1) visits supports the motivation.
- §2, path identities: as a fixed-point lever, overtaken. Its 88M-bit estimate uses word counts from before §4.5's live-range packing; `vp_c27` is now 133.2M bits. It also targets the opening, which `structure.md` §0 measures at 1% of products.
- §3, one lane pool across regions: speculative, outside.
- §4, zkHOL assumptions as poles: outside.
- "Stop" (the `AdvLay.i1` scratch table): already planned (S3, static reads in place of the arena).

**b4**
- §2, rectangular code with masks in the cross terms and scalar folds: speculative. It would remove route (i)'s check and abort, but needs a new commitment and gives up "hiding soundness is the transparent opening's". Its scalar lemma runs into the notes conflict below.
- §3, adjacent link at 10 slots instead of 52: new and plausible, but unchecked.

**b11** (passkey masked counts, exact-cover transport, court decoder) is outside (a)–(c). Its "A ker D ⊆ im B" test restates route (i) as a design tool.

**b12**
- §1A, charge one violated check per member instead of the sum: correct, but buys nothing on queries; the l-terms do not bind (`explore-pcs.md` §11).
- §1C, first-draw charging: written against the old refill transcript. Redo it after F's duplex.
- §3, synthesize the verifier from determinacy: speculative.
- §4, Lean/HOL4 commuting square: outside.

## b5 to b10, by summaries

None touches (a)–(c) except as noted.
- **b5:** a new exact FHE refresh over a two-neighbour number field (`hfhss`).
- **b6:** trace-based mask computation for miners and alternating public matrix-product audits.
- **b7:** QSAG journal-position signatures. Its §3 commits Poseidon permutation boundaries and checks the interiors with a layered sum-check: the analogue of committing only what crosses a port, with nothing that transfers directly.
- **b8:** dreggference packing along time and seed-revealed reservations.
- **b9:** funding the scheduling dual, return onions, anonymous stamps.
- **b10:** integer-range codes and an error-locator side channel for Dragon's Breath.

## The three analyses against our notes

**The displaced-reader forgery appears in all three.** The goals analysis uses spare single rows; the drift and zkHOL analyses use a second full chain. It is already known and committed as `a_reader_at_another_row_reads_a_second_chain` (`structure.md` §9 item 3). The planned single-chain check refuses both variants as I read their tables, provided the source region is declared a chain. The goals variant has a different shape, so it is worth adding as a second fixture.

**Gaps our notes do not name:**
1. **Checked:** `SemVmProgram` keeps `name`, `regions` and `root_mode` public while `book_digest` is private and computed once at load (`sem_vm.rs:1552-1559`). Code that changes a loaded program keeps the old digest.
2. **Checked:** `statement_bytes` (`sem_vm.rs:2461`) absorbs the digest, hash domain, rounds, statement and shape. The SVE1 entry artifacts and the hiding WPRGs are fixed by verifier code, outside the digest. This matters once the verifier program takes a child's digest as input.
3. The verifier plan (layout, link hosts, companion parts, wiring) is built by Rust code with no Lean statement. A program verifying a whole proof must reproduce it. `structure.md` 4.6(a) treats it as bound by the digest; that binds the book, not the derivation of the plan from it.
4. Small items: the books whose artifacts ship (16) are more than the set the blanket Lean corollaries cover (14); the statement serializer reserves 14 words and writes 15; the wiring builders enumerate every multiplication slot of every padded lane.

**Notes conflict.** `explore-pcs.md` §10 says no scalar MCA bound at the Johnson radius is available in characteristic 2. `explore-pcs-capacity.md` §1 item 4 cites DKT26 Thm 5.12, a scalar-line MCA at Johnson "in every field", machine-checked in ArkLib. This decides whether a scalar-fold BinPcs, and so b4 §2, is live at all.

Nothing measured in the notes is contradicted by the analyses.

**Not read:** b5–b10 beyond their summaries and first sections; MAP §§2, 3, 5, 7–9; `hiding.md` §§1–4, 6, 7; the other sections of `recursion.md`; the astra reviews except where the notes cite them.

The reports and analyses are in `/Users/ember/archive/locke-reports-2026-12-12/dww/`.
