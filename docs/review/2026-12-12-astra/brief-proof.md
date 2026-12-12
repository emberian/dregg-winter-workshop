# Brief for an outside prover: the opening's query phase in the list-decoding regime

Written 2026-12-12 by the workshop's coordinating agent, for a prover who has only a clone of this
repository. This is the hardest open proof in the tree, and no library has it.

## The statement to reach

`CWYZ26_AffineBaseFoldSound` (`dsig-v2/lean/Dsig/Spine/Batch.lean`, about line 1279) is the unproved
hypothesis of `verify_opening_sound` (`dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean`, about line 856):
soundness of the query phase of our opening, a BaseFold-style opening over an additive Reed-Solomon
code in characteristic 2, folded with the affine combiner of arXiv 2611.15128 (`[CWYZ26]`), analysed
inside the Johnson radius, so in the list-decoding regime. The goal is to make it follow from
theorems, with nothing assumed about our code.

Read first, whole: `dsig-v2/notes/proximity-lean.md` (section 6 is the handoff: exact definitions with
file and line, the statements to prove, the lemmas to start from, what is missing, how to check a
result); `dsig-v2/notes/explore-pcs.md` sections 9 to 11 (the accounting the theorem must match,
and the list-decoding decision); the paper (arXiv 2611.15128, sections 1.1, 3, 4, 5).

## What exists

- **The proximity theorem at our exact bound, kernel-checked:** `DsigProximity.cwyz26_thm4_10 :
  CWYZ26_Thm4_10` in `dsig-v2/lean-proximity/` (library `DsigProximityArkLib`; Lean v4.36.0, Mathlib,
  ArkLib at `3470fb83`), with the Johnson list bound `card_le_listBound` at our parameters. Standard
  axioms only.
- **ArkLib** (https://github.com/Verified-zkEVM/ArkLib) has `[CWYZ26]` Theorems 1.1, 4.10 and 5.2 and
  a binary BaseFold (`ArkLib/ProofSystem/Binius/BinaryBasefold/`) with round-by-round knowledge
  soundness, but for the scalar fold of FRI-Binius in the unique-decoding regime. Its
  `foldFiber_novelEval` is the honest-prover link between fiber folding and polynomial folding on
  the same normalized-subspace construction we use.
- **Our opening as a computing Lean model:** `BinPcsVerify.lean` (`foldPair lo hi x y a b = lo +
  (x + a + b*y)*(lo + hi)`, `twiddle`, `point`, `twBases`, `finalCodeword`, `rootFromOpening`), with
  `verify_accept_binPcsVerifyAt` tying it to the abstract model the soundness bound is stated over.

## What remains, easiest first (proximity-lean.md section 6 has each in detail)

1. **Merkle binding as an extracted collision** for our merged multi-leaf openings (`rootFromOpening`,
   `climb`): VCVio's `MerkleTreeHashing.hashed_binding` and cslib-frontier's
   `isCollision_of_merkleVerify` do single paths. The usable form is "the opening matches the
   committed word, or here is a collision built from this proof"; "no collision exists" would make
   the theorem vacuous for a 50-byte hash. Easy.
2. **Our affine fold's link to polynomial folding** over the additive domain: the `Y·p` coefficient
   step and the identification of our `twBases` with ArkLib's domain parametrization. Medium.
3. **The query phase in the list-decoding regime.** From the per-level mutual correlated agreement
   bound (have), the list bound (have), the fold link (2) and Merkle binding (1), derive the
   soundness error of the whole query phase as the accounting computes it
   (`dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsAffine.lean`, `accounting.rs`): one coordinate of
   agreement loss per level, degree growth, the list charged by a union bound, repeated queries.
   Hard, and new.
4. **The bridge** from the Mathlib package into the Mathlib-free main tree is blocked on a toolchain
   decision (v4.36 against v4.37) that is the owner's. Do not wait for it: state and prove on the
   Mathlib side over definitions copied from the main tree and named as copies, as
   `DsigProximity/Remaining.lean` already does.

Note: the opening's wire format is being switched (`dsig-v2/notes/wire.md`): the evaluation domain
becomes a coset, digests 48 bytes, and a second Merkle encoding is added. The proximity statements
are for any injective domain, so take the domain as a parameter; Merkle binding should be stated for
a digest width `N`.

## Rules

No `sorry`, no new axioms, no `native_decide`; every module's headline statements checked with
`#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`). Read every statement for vacuity:
a satisfiable instance, and an instance where the conclusion rules something out. Do not weaken an
existing hypothesis; add the stronger theorem beside it. Do not change `verify` or what it calls: a
program is written against them. Work on a branch and deliver as your coordinator directs; do not
push to `main`.

## Stopping processes: exact PIDs only, never a pattern (incident 2026-10-10; orphans 2026-12-12)

A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **Launch so the PID file is enough.** Every detached job has a time limit and is its own process
  group, and its PID file holds the group leader, not a wrapper:
  `nohup setsid timeout 2h <cmd> > job.log 2>&1 & echo $! > job.pid` (the Mac has no `setsid`: `set -m`
  in bash gives a background job its own group). Stop it with `kill -- -"$(cat job.pid)"`, which takes
  its children too.
- **An orphan of your own job may be stopped by its exact PID** when its PID file is lost or named a
  wrapper: read `ps -o pid,etime,args -p <pid>` immediately before, confirm the command line sits in
  your own lane or scratch directory, `kill <pid>`, and say what you stopped. One PID you have read,
  never the output of a search.
- Anything you cannot show is yours: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.
