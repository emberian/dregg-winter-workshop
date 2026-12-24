-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.KeyFile
import Dsig.Verifier.FlatCHidEnd

/-!
# What a hiding proof of a guest's run establishes

`registered_received` takes the soundness of the proof check as one hypothesis, `proved`. For a hiding proof
the check is the sequence `Dsig.Verifier.FlatC.verify` with the hiding ending, run by
`dsig_slab::flat_lean::verify_hiding` over values it carries as linear forms in a bank of masks the prover
committed. `hiding_received` puts `Dsig.Verifier.FlatCHidEnd.accepts_clear` in place of the part of that
hypothesis that is about hiding: what is left, `clear`, speaks of a run with no masks.

The hypotheses, and who discharges each:

* `hs`: Rust's operations met their per-call clauses (`FlatCHidEnd.OpsSound`); `hok`: the evaluation did not
  fail. This is the trust in `dsig-slab`'s arena and glue, named clause by clause. The clauses are about the
  compiled sequence; the verifiers run the same sequence written in Rust (`crate::native`), which tests hold
  equal to it, so for them that equality is part of the trust.
* `hb`: the bank fold's one query is zero under the bank `b`. The opening proves it of the bank committed
  before the first challenge.
* `clear`: when the clear run accepts (`FlatCHidEnd.ClearEnded`: every receiver, the claim batch, and the reduced
  claim Rust handed the opening), some key of digest `id` has a witness with the public words `io`, or `Bad`.
  It is the hypothesis a transparent proof with the batched ending leaves as well: the opening of the reduced
  claim, the receivers' counts of challenges (`Dsig.Verifier.FlatCSound`) and the plan's correctness.

The conclusion has two more alternatives than the transparent one, each a drawn challenge equal to one of a few
values fixed before it was drawn: `FoldMiss` (`λ`, at most the number of queries less one values) and
`ProductMiss` (some run's `e`, one value for each product). That the public words are absorbed before any challenge is
`Dsig.Verifier.FlatCStmt.hiding_absorbs_pub`.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig
open Dsig.Compiler.SlabKey (Rels Key Recomputed)
open Dsig.Verifier.FlatCHidModel (HFlatEnv)
open Dsig.Verifier.FlatCHidEnd (HFArena OpsSound ClearEnded FoldMiss ProductMiss accepts_clear)

set_option autoImplicit false

/-- **What a hiding proof checked against a guest's registered digest establishes**: on some private input the
guest halts with code `0` having written `io`'s bytes; or the key digest collided, or `Bad`, or one of the two
events of the drawn challenges. The module documentation says who discharges each hypothesis. -/
theorem hiding_received {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) {F : Dsig.BinField.ChallengeField}
    {node : Nat → F.E} (hn : Nodes F node) (hM : ∀ e, MemAccepted F node R e)
    {Hk : Key → Digest50} {g : Guest} {id : Digest50} (hreg : Recomputed (rvCanon hR hC hn hM) Hk g id)
    {cx : UInt64} {E : HFlatEnv F.E} {A : HFArena F.E} (hs : OpsSound cx E A) (hok : A.ok = true)
    (b : Nat → F.E) (hb : A.fold.Holds b)
    {Bad : Prop} {io : List Word} {k : Key}
    (clear : ClearEnded E A b → Bad ∨ (Hk k = id ∧ k.proves R io)) :
    (Bad ∨ Dsig.CollisionIn Hk (k :: g.key.toList) ∨ g.Halts io) ∨ FoldMiss E A b ∨ ProductMiss E b :=
  (accepts_clear hs hok b hb).imp_left fun h => registered_received hR hC hn hM hreg (clear h)

#assert_std_axioms hiding_received

end RvLift.Arx
