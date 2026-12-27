-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.Modality
import PanZk.Zkvm.SignsOnce

/-!
# A member of a cohort that writes down what it signs

`Modality.one_honest_member_excludes_forks` asks of one member of a cohort that it signs at most one successor of each commitment (`SignsOnce`). That is the rule that `PanZk.Zkvm.SignsOnce` has a program for: before the member signs that a receipt takes the commitment `n` to `c`, it writes
`c` down under `n`, and where another is written it signs nothing. `cosigner_signs_once` is the rule of a member that runs it, whoever asks for what and wherever its machine stops.

What stays with the operator is `Kept`, that no older record is put back and no second machine runs with the key. `tooth_a_record_put_back_signs_twice` has why no program can give that.

No crate of this repository signs a cohort's receipts yet. Whoever writes one has the program here.
-/

namespace PanZk.Bushel

open PanZk.Layerless
open PanZk.Zkvm.SignsOnce (Record One Ev Kept run)

set_option autoImplicit false

/-- What a member signs of a receipt: the commitment it takes, and the one it leaves. -/
def Cosigned.step (a : Cosigned) : Digest50 × Digest50 := (a.receipt.nullifier, a.receipt.commitment)

/-- **A member that writes a successor down before it signs it signs one successor of each commitment.** `es` is all that happened to it since it had the record `r`; `left` says that the receipts of the pool with its signature are among those it signed: none is forged. -/
theorem cosigner_signs_once {m : PrincipalId} {pool : List Cosigned} {r : Record Digest50 (Digest50 × Digest50)} {es : List (Ev Digest50 (Digest50 × Digest50))} (o : One r) (k : Kept es)
    (left : ∀ a ∈ pool, m ∈ a.signers → a.step ∈ (run Prod.fst r es).2) : SignsOnce m pool := fun a ha b hb sa sb same =>
  congrArg Prod.snd (PanZk.Zkvm.SignsOnce.signs_once Prod.fst o k (left a ha sa) (left b hb sb) same)

/-- Run the bonded leg's nonempty unanimity test on the signers of this receipt. -/
def Cosigned.unanimous (a : Cosigned) (cohort : List PrincipalId) : Bool :=
  (CohortWitness.mk cohort a.signers).unanimous

theorem Cosigned.by_of_unanimous {a : Cosigned} {cohort : List PrincipalId}
    (ok : a.unanimous cohort = true) : a.By cohort :=
  (CohortWitness.unanimous_mem (w := ⟨cohort, a.signers⟩) ok).2

/-- **So no two receipts that its whole cohort signed fork.** -/
theorem a_cosigners_cohort_has_no_fork {m : PrincipalId} {cohort : List PrincipalId} {pool : List Cosigned} {r : Record Digest50 (Digest50 × Digest50)}
    {es : List (Ev Digest50 (Digest50 × Digest50))} (o : One r) (k : Kept es) (left : ∀ a ∈ pool, m ∈ a.signers → a.step ∈ (run Prod.fst r es).2) (hm : m ∈ cohort) {a b : Cosigned}
    (ha : a ∈ pool) (hb : b ∈ pool) (ca : a.unanimous cohort = true) (cb : b.unanimous cohort = true) : ¬ Forks a b :=
  one_honest_member_excludes_forks cohort pool m hm (cosigner_signs_once o k left) a b ha hb
    (Cosigned.by_of_unanimous ca) (Cosigned.by_of_unanimous cb)

/-- **It signs, and refuses.** The member is stopped while it signs that `n` goes to `c`, and then asked for another successor of `n`, for the first one again, and for one of `c`. It signs the second time it is asked for the first, and the last: a chain of two receipts that a cohort of two
signed. The other member signed the fork as well, and is off the rule. -/
theorem a_cohort_goes_on (n c c' d : Digest50) (h₁ : c ≠ c') (h₂ : n ≠ c) :
    let receipt : Digest50 → Digest50 → Receipt := fun x y => ⟨x, y, [], .localPeer⟩
    let es : List (Ev Digest50 (Digest50 × Digest50)) := [.cut (n, c), .ask (n, c'), .ask (n, c), .ask (c, d)]
    let pool : List Cosigned := [⟨receipt n c, [1#64, 2#64]⟩, ⟨receipt n c', [2#64]⟩, ⟨receipt c d, [1#64, 2#64]⟩]
    (run Prod.fst [] es).2 = [(n, c), (c, d)] ∧ SignsOnce 1#64 pool ∧ ¬ SignsOnce 2#64 pool := by
  intro receipt es pool
  have out : (run Prod.fst [] es).2 = [(n, c), (c, d)] := by
    simp [es, run, PanZk.Zkvm.SignsOnce.step, PanZk.Zkvm.SignsOnce.write, PanZk.Zkvm.SignsOnce.said, h₁, h₂]
  refine ⟨out, fun a ha b hb sa sb same => ?_, fun two => ?_⟩
  · simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd (show (1#64 : PrincipalId) ∈ [2#64] from sa) (by decide)
        | exact absurd (show (1#64 : PrincipalId) ∈ [2#64] from sb) (by decide)
        | exact absurd same h₂
        | exact absurd same.symm h₂
  · exact h₁ (two ⟨receipt n c, [1#64, 2#64]⟩ (by simp [pool]) ⟨receipt n c', [2#64]⟩ (by simp [pool]) (show (2#64 : PrincipalId) ∈ [1#64, 2#64] by decide) (show (2#64 : PrincipalId) ∈ [2#64] by decide) rfl)

#assert_std_axioms cosigner_signs_once a_cosigners_cohort_has_no_fork a_cohort_goes_on

end PanZk.Bushel
