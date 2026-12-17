module
/-
# Qsag.Tests.CapabilityTeeth: audits for the `PORS+FP` leaf and volatile coupons

Each audited statement is restated here and proved by the library theorem of the same name,
so the audit commands read the statement and a body of this module. An inhabitedness witness
gives concrete values for all premises of its theorem at once. A tooth is a concrete run on
which a verifier with one check removed accepts and the real verifier refuses, or a concrete
instance on which the conclusion fails once a hypothesis is dropped.

The concrete facts of the `PORS+FP` leaf are proved in its library module, where the
definitions unfold. The last part holds the negative witnesses of
`Qsag.Custody.VolatileCoupon`.
-/

public import Qsag.Protocol.Signing.PorsFpSecurity
public import Qsag.Custody.VolatileCoupon
import Qsag.Tactic.AssuranceKit

public section
namespace Qsag.CapabilityTeeth
set_option autoImplicit false

section PorsFp
open PorsFpSecurity
variable {S D : Type}

theorem porsFpRoot_some_shape_audited (p : Params) (suite : HashSuite S D) (idx : List Nat)
    (secrets : List S) (auth : List D) (r : D)
    (h : porsFpRoot p suite idx secrets auth = some r) :
    p.wellFormed = true ∧ Admissible p idx ∧ secrets.length = p.reveal ∧
      auth.length = (octopusFrom p.treeHeight 0 idx).length :=
  porsFpRoot_some_shape p suite idx secrets auth r h

theorem inhabited_opening :
    ∃ (p : Params) (suite : HashSuite Nat DemoNode) (idx : List Nat) (secrets : List Nat)
      (auth : List DemoNode) (r : DemoNode), porsFpRoot p suite idx secrets auth = some r :=
  ⟨demoParams, demoSuite, demoIdx, demoIdx.map demoSecret,
    honestAuth demoSuite demoSecret demoParams.treeHeight demoIdx, demoRoot,
    demo_honest_opening_accepted⟩

/-- **Unsorted subset.** A root function without the order test that reads the first top node
accepts the index list `[2, 0]`, where only leaf 2 is opened honestly; the real one refuses. -/
theorem tooth_unsorted_subset_accepted_by_lax_root :
    ∃ (idx secrets : List Nat) (auth : List DemoNode),
      porsFpRootLax demoParams demoSuite idx secrets auth = some demoRoot ∧
        porsFpRoot demoParams demoSuite idx secrets auth = none :=
  ⟨demoUnsortedIdx, demoUnsortedSecrets, demoUnsortedAuth, demo_unsorted_accepted_by_lax,
    demo_unsorted_rejected⟩

#verify_inhabited porsFpRoot_some_shape_audited inhabited_opening
#tooth_pair porsFpRoot_some_shape_audited vs tooth_unsorted_subset_accepted_by_lax_root

theorem porsFpRoot_complete_audited (p : Params) (suite : HashSuite S D) (sec : Nat → S)
    (idx : List Nat) (hw : p.wellFormed = true) (hadm : Admissible p idx) :
    porsFpRoot p suite idx (idx.map sec) (honestAuth suite sec p.treeHeight idx) =
      some (honestTree suite sec p.treeHeight 0) :=
  porsFpRoot_complete p suite sec idx hw hadm

theorem inhabited_admissible :
    ∃ (_suite : HashSuite Nat DemoNode) (p : Params) (idx : List Nat),
      p.wellFormed = true ∧ Admissible p idx :=
  ⟨demoSuite, demoParams, demoIdx, demo_wellFormed, demo_admissible⟩

/-- Outside the pruning bound the honest opening is refused. -/
theorem tooth_pruned_opening_rejected :
    porsFpRoot ⟨2, 2, 1⟩ demoSuite demoIdx (demoIdx.map demoSecret)
      (honestAuth demoSuite demoSecret 2 demoIdx) = none :=
  demo_pruned_opening_rejected

#verify_inhabited porsFpRoot_complete_audited inhabited_admissible
#tooth_pair porsFpRoot_complete_audited vs tooth_pruned_opening_rejected

theorem porsFpRoot_binding_audited [DecidableEq S] [DecidableEq D] (p : Params)
    (suite : HashSuite S D) (idx : List Nat) (secs secs' : List S) (auth auth' : List D) (r : D)
    (h : porsFpRoot p suite idx secs auth = some r)
    (h' : porsFpRoot p suite idx secs' auth' = some r) :
    (secs = secs' ∧ auth = auth') ∨ LeafCollision suite ∨ NodeCollision suite :=
  porsFpRoot_binding p suite idx secs secs' auth auth' r h h'

/-- The collision alternative is needed: under a constant hash two different secret lists
open the same index set to the same root. -/
theorem tooth_colliding_hash_opens_twice :
    ∃ secs secs' : List Nat, secs ≠ secs' ∧
      porsFpRoot demoParams demoCollidingSuite demoIdx secs [0, 0] = some 0 ∧
      porsFpRoot demoParams demoCollidingSuite demoIdx secs' [0, 0] = some 0 :=
  ⟨[1, 2], [3, 4], by decide, demo_colliding_opening_a, demo_colliding_opening_b⟩

#verify_inhabited porsFpRoot_binding_audited inhabited_opening
#tooth_pair porsFpRoot_binding_audited vs tooth_colliding_hash_opens_twice

theorem forgery_fraction_bound_audited (p : Params) (acc : List Nat → Bool)
    (sigs : List (List Nat)) (r e : Nat) (hk : ∀ s ∈ sigs, s.length = p.reveal)
    (hsigs : sigs.length ≤ r)
    (hb : AtLeastBits e (ffTop (r * p.reveal) p.reveal) (ffTop p.leaves p.reveal))
    (hpos : 0 < ffTop (r * p.reveal) p.reveal) :
    AtLeastBits e (coverWins p acc (revealedBy sigs)).length (subsets p).length :=
  forgery_fraction_bound p acc sigs r e hk hsigs hb hpos

theorem inhabited_cover_bound :
    ∃ (p : Params) (sigs : List (List Nat)) (r e : Nat),
      (∀ s ∈ sigs, s.length = p.reveal) ∧ sigs.length ≤ r ∧
        AtLeastBits e (ffTop (r * p.reveal) p.reveal) (ffTop p.leaves p.reveal) ∧
        0 < ffTop (r * p.reveal) p.reveal :=
  ⟨sha3_128f, demoSigs, 1, 209, demo_sigs_uniform, demo_sigs_count, sha3_128f_ff_bits_one,
    sha3_128f_ff_pos_one⟩

theorem sha3_128f_forgery_bound_audited (acc : List Nat → Bool) (sigs : List (List Nat))
    (r : Nat) (hk : ∀ s ∈ sigs, s.length = sha3_128f.reveal) (hsigs : sigs.length ≤ r)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    AtLeastBits (sha3Bits r) (coverWins sha3_128f acc (revealedBy sigs)).length
      (subsets sha3_128f).length :=
  sha3_128f_forgery_bound acc sigs r hk hsigs hr1 hr4

theorem inhabited_sha3_bound :
    ∃ (sigs : List (List Nat)) (r : Nat),
      (∀ s ∈ sigs, s.length = sha3_128f.reveal) ∧ sigs.length ≤ r ∧ 1 ≤ r ∧ r ≤ 4 :=
  ⟨demoSigs, 1, demo_sigs_uniform, demo_sigs_count, Nat.le_refl 1, by decide⟩

/-- Without distinct indices the 209-bit bound is false at one signature. -/
theorem tooth_bound_fails_without_distinctness : ¬ AtLeastBits 209 (28 ^ 28) (2048 ^ 28) :=
  sha3_128f_bound_fails_without_distinctness

#verify_inhabited forgery_fraction_bound_audited inhabited_cover_bound
#verify_inhabited sha3_128f_forgery_bound_audited inhabited_sha3_bound
#tooth_pair forgery_fraction_bound_audited vs tooth_bound_fails_without_distinctness
#tooth_pair sha3_128f_forgery_bound_audited vs tooth_bound_fails_without_distinctness

end PorsFp

end Qsag.CapabilityTeeth

/-! ## `Qsag.Custody.VolatileCoupon` -/

namespace Qsag.VolatileCoupon
set_option autoImplicit false

theorem tooth_q_le_n_is_insufficient :
    3 + (2 - 1) < 2 * 3 ∧ 3 ≤ 3 ∧ ¬ (3 * 2 - 2 ≤ (3 : Nat)) := by decide

theorem tooth_reused_vinegar_reveals_nonzero_oil :
    ((true ^^ true) ^^ (true ^^ false)) = true := by decide

/- One leaked column does not determine a two-column matrix. -/
theorem tooth_one_difference_not_full_key_recovery :
    let O₀ := fun p : Bool × Bool => p.1
    let O₁ := fun p : Bool × Bool => p.1 ^^ p.2
    O₀ (true, false) = O₁ (true, false) ∧ O₀ (false, true) ≠ O₁ (false, true) := by
  decide

/- Equal-sum, base-four codewords: collusion opens a third codeword neither branch opens.
The witness describes codeword exposure; finding a message for it still costs grinding. -/
theorem tooth_compact_fanout_strips_codeword_restriction :
    let a := [0, 2, 1]; let b := [2, 0, 1]; let c := [1, 1, 1]
    a.foldl (· + ·) 0 = 3 ∧ b.foldl (· + ·) 0 = 3 ∧
    c.foldl (· + ·) 0 = 3 ∧ ¬ Reachable a c ∧ ¬ Reachable b c ∧
    Reachable [0, 0, 1] c := by
  dsimp
  rw [Reachable.public_eqs, Reachable.public_eqs, Reachable.public_eqs]
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · intro h; have h1 := h.2 1; simp at h1
  · intro h; have h0 := h.2 0; simp at h0
  · intro j
    cases j with
    | zero => decide
    | succ j => cases j with
      | zero => decide
      | succ j => cases j <;> simp

/- Without an index in the leaf hash, a leaf can be relabeled across a bundle. -/
theorem tooth_unindexed_leaf_relabel :
    let H := fun (_index : Nat) (pk : Nat) => pk + 1
    H 0 7 = H 1 7 ∧ (0 : Nat) ≠ 1 := by decide

/- Dropping the child-root from authentication admits two conflicting cache entries. -/
theorem tooth_unauthenticated_waistband :
    let omittedRootMac := fun (pk : Nat) (_childRoot : Nat) => pk
    omittedRootMac 7 0 = omittedRootMac 7 1 ∧ (0 : Nat) ≠ 1 := by decide

/- A threshold-shared coupon across the full committee is unsafe: corrupt member 0
can join honest 1 and honest 2 in separate 2-of-3 completions. -/
theorem tooth_threshold_coupon_partition :
    let a := [0, 1]; let b := [0, 2]
    a.length = 2 ∧ b.length = 2 ∧
    (∀ p : Nat, p ∈ a → p ∈ b → p = 0) := by
  simp

theorem tooth_live_ram_clone_releases_twice :
    (consume true true 0).2 = some 0 ∧ (consume true true 1).2 = some 1 := by
  simp only [consume.public_eqs]; decide

theorem tooth_no_request_authentication_depletes_pool :
    (consume true true 0).1 = false ∧ (consume true false 0).1 = true := by
  simp only [consume.public_eqs]; decide

theorem tooth_public_coin_adaptive_grinding_bias :
    ([false, true].filter (fun coin => coinWins (!coin) coin)).length = 2 := by
  simp only [coinWins.public_eqs]; decide

/-! ### Request authentication -/

theorem authenticated_request_binding_audited {D Tag : Type} [DecidableEq D]
    (commit : Request → D) (mac : D → Tag) (committed received : Request)
    (ha : RequestAuthenticated commit mac committed received) :
    received = committed ∨ Collides commit ∨ Collides mac :=
  authenticated_request_binding commit mac committed received ha

def demoCommitted : Request := ⟨[], [1], [0, 1], [], 0, 9⟩
def demoReceived : Request := ⟨[], [1], [0, 1], [], 1, 9⟩

/-- A tag function that ignores its input accepts a request with another counter. -/
theorem inhabited_request_binding :
    ∃ (commit : Request → Nat) (mac : Nat → Nat) (committed received : Request),
      RequestAuthenticated commit mac committed received ∧ Collides mac :=
  ⟨fun r => r.counter, fun _ : Nat => 0, demoCommitted, demoReceived,
    ⟨rfl⟩, by rw [Collides.public_eqs]; exact ⟨0, 1, by decide, rfl⟩⟩

/-- Without the equal-tag premise nothing is bound: with injective commitment and tag functions
two different requests satisfy none of the three alternatives. -/
theorem tooth_unequal_tags_bind_nothing :
    ∃ committed received : Request,
      ¬ (received = committed ∨ Collides (fun r : Request => r) ∨
        Collides (fun r : Request => r)) :=
  ⟨demoCommitted, demoReceived, fun h =>
    h.elim (fun he => absurd (congrArg Request.counter he) (by decide))
      (fun h => h.elim (fun hc => by rw [Collides.public_eqs] at hc; exact hc.elim fun _ ⟨_, hne, he⟩ => hne he)
        (fun hc => by rw [Collides.public_eqs] at hc; exact hc.elim fun _ ⟨_, hne, he⟩ => hne he))⟩

#verify_inhabited authenticated_request_binding_audited inhabited_request_binding
#tooth_pair authenticated_request_binding_audited vs tooth_unequal_tags_bind_nothing

end Qsag.VolatileCoupon
