-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.ClosingValue
import SolanaLift.LastProof.OpenWeight

/-!
# An independent check of the weight at the last multiplication

Split the point and the transcript challenges into the coordinates of
the word, place, row and optional columns. Compute the linear combination
from the closed forms of the reads, then incorporate the decoded batches.
The check compares this with the weight operand alone. It never looks at
the polynomial, the target claim or the outcome of the comparison.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open Dsig.LastProof (CoinsH combine)
open Sections (weightAddr claimState)

set_option autoImplicit false

private def splitCoins (k : Nat) (c : CoinsH Ext) (hs : c.s.length = k + 5)
    (hz : c.zh.length = 11 + k) (hk : c.kappa.length = 14) : Weigh.Split k c where
  sl := c.s.take 5
  sh := c.s.drop 5
  zc := c.zh.take k
  zw := (c.zh.drop k).take 5
  zp := (c.zh.drop k).drop 5
  ki := c.kappa.take 6
  ku := (c.kappa.drop 6).take 6
  ke := (c.kappa.drop 6).drop 6
  s := (List.take_append_drop 5 c.s).symm
  hsl := by rw [List.length_take, hs]; omega
  zh := by rw [List.take_append_drop, List.take_append_drop]
  hzc := by rw [List.length_take, hz]; omega
  hzw := by rw [List.length_take, List.length_drop, hz]; omega
  hzp := by rw [List.length_drop, List.length_drop, hz]; omega
  kappa := by rw [List.take_append_drop, List.take_append_drop]
  hki := by rw [List.length_take, hk]; decide
  hku := by rw [List.length_take, List.length_drop, hk]; decide
  hke := by rw [List.length_drop, List.length_drop, hk]

private def parts (p : Plan) (name : List UInt64) (I : Bytes) :
    Weigh.Split p.k (Front.coins p name I) :=
  splitCoins _ _ (by simp only [Front.coins, coinsS, List.length_map, List.length_range])
    (by simp only [Front.coins, coinsZh, Plan.n, List.length_map, List.length_range])
    (by simp only [Front.coins, coinsKappa, List.length_map, List.length_range])

private def point (x : List Ext) : Weigh.Pt Ext :=
  ⟨x.take 5, (x.drop 5).take 6, (x.drop 5).drop 6⟩

def baseWeight (p : Plan) (name : List UInt64) (I : Bytes) (x : List Ext) : Ext :=
  let c := Front.coins p name I
  combine c.gamma (Weigh.closedH p.k p.nch p.cols c (point x) (parts p name I))

private theorem base_eq {p : Plan} (hp : p ∈ plans) (name : List UInt64) (I : Bytes)
    {x : List Ext} (hx : x.length = p.n) :
    mle (OracleView.weight p name I) x = baseWeight p name I x := by
  have cols : p.cols = none := by
    simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fit := Front.fits p (supported_layout p hp) name I (by simp [cols])
  have xi : (Front.coins p name I).xi.length = 4 := by
    simp only [Front.coins, coinsXi, List.length_map, List.length_range]
  have he : (point x).all = x := by
    simp only [point, Weigh.Pt.all, List.take_append_drop]
  unfold Plan.n at hx
  have hw : (point x).w.length = 5 := by simp only [point, List.length_take, hx]; omega
  have hq : (point x).p.length = 6 := by
    simp only [point, List.length_take, List.length_drop, hx]; omega
  have hr : (point x).r.length = p.k := by simp only [point, List.length_drop, hx]; omega
  exact (congrArg (mle (OracleView.weight p name I)) he.symm).trans
    (Weigh.weight_closed fit (point x) hw hq hr (parts p name I) xi (by simp [cols]))

def referenceWeight (p : Plan) (name : List UInt64) (I : Bytes) (u : Opening.VSt Ext) : Ext :=
  u.batches.foldl (fun w bt => CommRingOps.add w
    (Opening.batchTerm bt.1 (bt.2.2.1.map fun y => Opening.eqPow y (u.alpha.drop bt.2.2.2))
      (Opening.eqPow bt.2.1 (u.alpha.drop bt.2.2.2)))) (baseWeight p name I u.alpha)

theorem reference_eq {p : Plan} (hp : p ∈ plans) (name : List UInt64) (I : Bytes)
    {u : Opening.VSt Ext} (len : u.alpha.length = p.n) :
    referenceWeight p name I u = totalWeight (OracleView.weight p name I) u := by
  unfold referenceWeight totalWeight
  rw [base_eq hp name I len]

/-- The weight depends on the points and batching coins. The authenticated
row contents can change the claim and the success flag without changing
these coordinates. -/
private def samePoints (s t : Opening.VSt Ext) : Prop :=
  s.alpha = t.alpha ∧ s.zeta = t.zeta ∧ s.pts = t.pts ∧ s.batches = t.batches

private def advance (p : Plan) (I : Bytes) (W : OracleView.Words) (d : Block)
    (s : Opening.VSt Ext) (ph : Opening.Phase) : Opening.VSt Ext :=
  let read := (OracleView.read p I W d ph).1
  Opening.vstep p OracleView.roots s ph read.1 read.2

private theorem same_step (p : Plan) (I : Bytes) (W U : OracleView.Words) (d : Block)
    {s t : Opening.VSt Ext} (h : samePoints s t) (ph : Opening.Phase) :
    (OracleView.read p I W d ph).2 = (OracleView.read p I U d ph).2 ∧
    samePoints (advance p I W d s ph) (advance p I U d t ph) := by
  obtain ⟨a, z, q, b⟩ := h
  cases ph with
  | query i =>
    cases next : p.rounds[i + 1]? <;> by_cases last : i + 1 = p.rounds.length <;>
      simp [samePoints, advance, OracleView.read, OracleView.draw, Opening.vstep, next, last, a, z, q, b]
  | _ => simp [samePoints, advance, OracleView.read, OracleView.foldMsg, Opening.vstep, a, z, q, b]

private theorem same_play (p : Plan) (I : Bytes) (W U : OracleView.Words) (d : Block)
    {s t : Opening.VSt Ext} (h : samePoints s t) (ps : List Opening.Phase) :
    samePoints (play p I W ps d s) (play p I U ps d t) := by
  induction ps generalizing d s t with
  | nil => exact h
  | cons ph rest ih =>
    obtain ⟨dig, step⟩ := same_step p I W U d h ph
    change samePoints (play p I W rest (OracleView.read p I W d ph).2 (advance p I W d s ph))
      (play p I U rest (OracleView.read p I U d ph).2 (advance p I U d t ph))
    rw [dig]
    exact ih _ step

/-- Recompute the weight from public coins and proof bytes alone. No
oracle needs to be constructed to compute the reference. -/
def inputWeight (p : Plan) (name : List UInt64) (I : Bytes) : Ext :=
  let W : OracleView.Words := fun _ _ => []
  referenceWeight p name I (play p I W (Opening.phases p) (Sections.publicDigest p name I)
    (start W CommRingOps.zero))

theorem inputWeight_eq (p : Plan) (name : List UInt64) (I : Bytes) (W : OracleView.Words) (v : Ext) :
    inputWeight p name I =
      referenceWeight p name I (play p I W (Opening.phases p) (Sections.publicDigest p name I) (start W v)) := by
  let U : OracleView.Words := fun _ _ => []
  have agree : samePoints (start U CommRingOps.zero) (start W v) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨alpha, _, _, batches⟩ := same_play p I U W (Sections.publicDigest p name I) agree (Opening.phases p)
  change referenceWeight p name I (play p I U (Opening.phases p) _ (start U CommRingOps.zero)) = _
  unfold referenceWeight
  rw [alpha, batches]

/-- This is a separate check on the state before the last three steps. -/
def checkWeight (p : Plan) (cap : ByteArray) (I : Bytes) (s : VSt) : Bool :=
  decide (s.elts (weightAddr p cap) = some (inputWeight p (circuitName p cap) I))

attribute [local irreducible] runV mainSteps claimState weightAddr beforeClose

theorem weight_checked {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨
      (checkWeight p cap I (beforeClose p cap I) = true ↔
       (beforeClose p cap I).elts (weightAddr p cap) = some
         (totalWeight (OracleView.weight p (circuitName p cap) I) (ending p cap I))) := by
  obtain ⟨good, facts, claim, dig⟩ := opening_checked (supported_layout p hp) ok hf
  rcases checked_phases (L := layoutOf p) (E := envOf p cap false) (claim := Front.claim)
      (I := I) (σ := claimState p cap I) hp rfl good facts (claim_separated p) loaded.roots
      ((claimState p cap I).val Front.claim) with clash | h
  · exact .inl clash
  rw [dig, VSt.val_of _ claim] at h
  have len : (ending p cap I).alpha.length = p.n := h.2
  right
  have eq : inputWeight p (circuitName p cap) I = referenceWeight p (circuitName p cap) I (ending p cap I) :=
    inputWeight_eq p (circuitName p cap) I (oracle p I) (OracleView.value p (circuitName p cap) I)
  simp only [checkWeight, decide_eq_true_eq, eq, reference_eq hp (circuitName p cap) I len]

/-- An altered weight is detected even when the polynomial is zero. -/
#tooth changed_weight : ∀ {p : Plan} {cap : ByteArray} {I : Bytes} {s t : VSt},
    checkWeight p cap I s = true → s.elts (weightAddr p cap) ≠ t.elts (weightAddr p cap) →
    checkWeight p cap I t = false := by
  intro p cap I s t h ne
  simp only [checkWeight, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  exact fun eq => ne (h.trans eq.symm)

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.reference_eq SolanaLift.LastProof.OpeningRun.inputWeight_eq
  SolanaLift.LastProof.OpeningRun.weight_checked SolanaLift.LastProof.OpeningRun.changed_weight
