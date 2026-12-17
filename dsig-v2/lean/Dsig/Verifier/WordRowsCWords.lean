import Dsig.Verifier.WordRowsCSound
import Dsig.Verifier.WiringCWords

/-! # The statement's words as a `WordSys`, and the placement walk

`Dsig.Verifier.WordRowsC` reads a word system from the words of its statement (`Ops.word`, laid
out as its module doc says). `decode` is the `WordRowsSpec.WordSys` those words hold, and
`WordsOk` is what makes the code's `UInt64` index arithmetic over them exact: every count and
offset below `2 ^ 40`, every term range ordered, every term's shift index inside the shift list,
every reference kind `0` or `1`. The compiled `WordRowsC.wordsOk` decides it (`wordsOk_iff`); the
Rust evaluator refuses words it rejects.

Over the model instance (`WordRowsCSound.instModel`):

* `itemVars_toNat`: the code's item variables are those of `itemAt (decode w)`, `items_eq` says
  `WordSys.items` is `itemAt` with the absent items left out;
* `rowVarsOf_eq`: when the code places the items (`rowVarsOf < 64`, which the Rust evaluator
  checks), its row variables are `WordSys.rowVars`;
* `walk_eq` and `visits_plan`: `walk` pushes the sum of the values its item function pushes, over
  `WordSys.placed` in order, each at its base. -/

namespace Dsig.Verifier.WordRowsCWords

open Dsig.Verifier.WordRowsC hiding zero one
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WiringCSound (Env vec u_add u_sub u_ofNat u_shr vec_length)
open Dsig.Verifier.WordRowsCSound
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2)
open Dsig.Piop CommRingOps
open Dsig.Compiler.SlabCircuit (BlockRef)
open Dsig.Verifier.WiringCWords (ite_eq_left_of ite_eq_right_of_not visits LevelInv mem_visits
  visits_pairwise VisitLt succ_toNat unot)

set_option autoImplicit false

/-! ## The words read as numbers -/

/-- Word `i` as a number. -/
def wd (w : UInt64 → UInt64) (i : Nat) : Nat := (w (UInt64.ofNat i)).toNat

/-- The terms of side `s` of row `i` of the row table at `a`: each a word (or code) and the
packed shift its index names in the shift list. -/
def termsAt (w : UInt64 → UInt64) (a i s : Nat) : List (Nat × Nat) :=
  let lo := wd w (wd w (a + 2) + 3 * i + s)
  (List.range (wd w (wd w (a + 2) + 3 * i + s + 1) - lo)).map fun k =>
    (wd w (wd w (a + 3) + 2 * (lo + k)), wd w (wd w 4 + wd w (wd w (a + 3) + 2 * (lo + k) + 1)))

def sideAt (w : UInt64 → UInt64) (a i s : Nat) : Side := ⟨wd w (wd w (a + 1) + 3 * i + s), termsAt w a i s⟩

def rowAt (w : UInt64 → UInt64) (a i : Nat) : Row := ⟨sideAt w a i 0, sideAt w a i 1, sideAt w a i 2⟩

/-- The first `n` rows of the table at `a`. -/
def tableAt (w : UInt64 → UInt64) (a n : Nat) : List Row := (List.range n).map (rowAt w a)

/-- Reference `c` of the list at `o`: kind `0` is `.affine off stride`, any other `.index`. -/
def refAt (w : UInt64 → UInt64) (o c : Nat) : BlockRef :=
  if wd w (o + 3 * c) = 0 then .affine (wd w (o + 3 * c + 1)) (wd w (o + 3 * c + 2)) else .index

/-- Block `b`, from its record at `w[6] + 5 b`. -/
def blockAt (w : UInt64 → UInt64) (b : Nat) : Block :=
  let r := wd w 6 + 5 * b
  ⟨wd w r, wd w (r + 1), (List.range (wd w (r + 2))).map (refAt w (wd w (r + 3))),
    tableAt w (wd w (r + 4)) (wd w (wd w (r + 4)))⟩

/-- The word system the words hold: the flat rows are the first `w[2]` rows of the table at `w[5]`
(the code reads their count from word `2`), a block's template the rows its table's header
counts. -/
def decode (w : UInt64 → UInt64) : WordSys :=
  ⟨wd w 0, tableAt w (wd w 5) (wd w 2), (List.range (wd w 3)).map (blockAt w)⟩

/-! ## What the receiver checks -/

/-- The first `n` rows of the row table at `a` are in bounds: its header, each side's term range
ordered and below `2 ^ 40`, and each term's shift index below `nOps`. -/
def TableOk (w : UInt64 → UInt64) (nOps a n : Nat) : Prop :=
  a < 2 ^ 40 ∧ n < 2 ^ 40 ∧ wd w (a + 1) < 2 ^ 40 ∧ wd w (a + 2) < 2 ^ 40 ∧ wd w (a + 3) < 2 ^ 40 ∧
  ∀ i < n, ∀ s < 3,
    wd w (wd w (a + 2) + 3 * i + s) ≤ wd w (wd w (a + 2) + 3 * i + s + 1) ∧
    wd w (wd w (a + 2) + 3 * i + s + 1) < 2 ^ 40 ∧
    ∀ k < wd w (wd w (a + 2) + 3 * i + s + 1) - wd w (wd w (a + 2) + 3 * i + s),
      wd w (wd w (a + 3) + 2 * (wd w (wd w (a + 2) + 3 * i + s) + k) + 1) < nOps

instance (w : UInt64 → UInt64) (nOps a n : Nat) : Decidable (TableOk w nOps a n) := by
  unfold TableOk; infer_instance

/-- What makes the code's index arithmetic exact. -/
def WordsOk (w : UInt64 → UInt64) : Prop :=
  wd w 1 < 2 ^ 40 ∧ wd w 3 < 2 ^ 40 ∧ wd w 4 < 2 ^ 40 ∧ wd w 6 < 2 ^ 40 ∧
  TableOk w (wd w 1) (wd w 5) (wd w 2) ∧
  ∀ b < wd w 3,
    wd w (wd w 6 + 5 * b) < 2 ^ 40 ∧ wd w (wd w 6 + 5 * b + 2) < 2 ^ 40 ∧
    wd w (wd w 6 + 5 * b + 3) < 2 ^ 40 ∧ wd w (wd w 6 + 5 * b + 4) < 2 ^ 40 ∧
    TableOk w (wd w 1) (wd w (wd w 6 + 5 * b + 4)) (wd w (wd w (wd w 6 + 5 * b + 4))) ∧
    ∀ c < wd w (wd w 6 + 5 * b + 2), wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c) ≤ 1

instance (w : UInt64 → UInt64) : Decidable (WordsOk w) := by unfold WordsOk; infer_instance

/-! ## Reading words in the model -/

section read

variable {F : Type} [LawfulCommRing F] {env : Env F}

theorem wd_lt (w : UInt64 → UInt64) (i : Nat) : wd w i < 2 ^ 64 := (w _).toNat_lt

theorem rd_toNat (i : UInt64) (n : Nat) (h : i.toNat = n) : (rd (Model env) i).toNat = wd env.w n := by
  show (env.w i).toNat = _
  unfold wd; rw [← h, UInt64.ofNat_toNat]

/-- An index expression's value when it stays below `2 ^ 64`. -/
theorem lin (a b : UInt64) (an bn : Nat) (ha : a.toNat = an) (hb : b.toNat = bn) (h : an + bn < 2 ^ 64) :
    (a + b).toNat = an + bn := by rw [u_add (by omega), ha, hb]

theorem linMul (k : Nat) (b : UInt64) (bn : Nat) (hb : b.toNat = bn) (h : k * bn < 2 ^ 64) (hk : k < 2 ^ 64) :
    (UInt64.ofNat k * b).toNat = k * bn := by
  rw [WiringCSound.u_mul (by rw [u_ofNat hk, hb]; exact h), u_ofNat hk, hb]

end read

/-! ## The placement items -/

/-- Item `j` as the code numbers them: `0` the flat rows, `1 + b` block `b`; `none` when absent. -/
def itemAt (S : WordSys) (j : Nat) : Option Item :=
  if j = 0 then (if S.flat.isEmpty then none else some ⟨.flat, ceilLog2 S.flat.length, 0⟩)
  else match S.blocks[j - 1]? with
    | some B => if B.count = 0 ∨ B.rows = [] then none
      else some ⟨.block (j - 1), ceilLog2 B.rows.length, ceilLog2 B.count⟩
    | none => none

theorem items_eq (S : WordSys) : S.items = (List.range (1 + S.blocks.length)).filterMap (itemAt S) := by
  rw [Nat.add_comm, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  unfold WordSys.items
  have h0 : itemAt S 0 = if S.flat.isEmpty then none else some ⟨.flat, ceilLog2 S.flat.length, 0⟩ := by
    simp [itemAt]
  rw [h0]
  have hs : (List.range S.blocks.length).filterMap (itemAt S ∘ Nat.succ) =
      (List.range S.blocks.length).filterMap fun i => match S.blocks[i]? with
        | some B => if B.count = 0 ∨ B.rows = [] then none
          else some ⟨.block i, ceilLog2 B.rows.length, ceilLog2 B.count⟩
        | none => none := by
    congr 1
  rw [hs]
  split <;> rfl

/-- The kind's index in the code's numbering. -/
def kindIdx : Kind → Nat
  | .flat => 0
  | .block i => i + 1

theorem itemAt_kind (S : WordSys) (j : Nat) (it : Item) (h : itemAt S j = some it) : kindIdx it.kind = j := by
  unfold itemAt at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · cases h; subst j; rfl
  · split at h
    · split at h
      · exact absurd h (by simp)
      · cases h; simp only [kindIdx]; omega
    · exact absurd h (by simp)

theorem plan_order (S : WordSys) :
    S.plan.Pairwise (fun a b => b.vars < a.vars ∨ (b.vars = a.vars ∧ kindIdx a.kind < kindIdx b.kind)) := by
  unfold WordSys.plan
  refine WiringSpec.mergeSort_tiebreak S.items Item.vars (fun a b => kindIdx a.kind < kindIdx b.kind) ?_
    (fun a h => Nat.lt_irrefl _ h)
  rw [items_eq, List.pairwise_filterMap]
  refine (List.pairwise_lt_range (n := 1 + S.blocks.length)).imp_of_mem (fun {a b} _ _ hab => ?_)
  intro A hA B hB
  rw [itemAt_kind S a A hA, itemAt_kind S b B hB]; exact hab

/-! ## The code's item variables and row variables -/

theorem clog_same (x : UInt64) : WordRowsC.clog x = WiringC.clog x := rfl

theorem clog_toNat (x : UInt64) : (WordRowsC.clog x).toNat = ceilLog2 x.toNat := WiringCWords.clog_toNat x

theorem ceilLog2_le (n k : Nat) (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := WiringCWords.ceilLog2_le n k h

theorem ceilLog2_lt40 (n : Nat) (h : n < 2 ^ 40) : ceilLog2 n ≤ 40 := ceilLog2_le n 40 (by omega)

theorem decode_flat_length {w : UInt64 → UInt64} : (decode w).flat.length = wd w 2 := by
  simp [decode, tableAt]

theorem decode_blocks_length {w : UInt64 → UInt64} : (decode w).blocks.length = wd w 3 := by simp [decode]

theorem decode_block {w : UInt64 → UInt64} (b : Nat) (hb : b < wd w 3) :
    (decode w).blocks[b]? = some (blockAt w b) := by
  simp [decode, hb]

section items

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
include hw


/-- The record of block `j - 1` sits at `w[6] + 5 (j - 1)`. -/
theorem rec_toNat (j : UInt64) (hj0 : j ≠ 0) (hj : j.toNat < 1 + wd env.w 3) :
    (rd (Model env) 6 + 5 * (j - 1)).toNat = wd env.w 6 + 5 * (j.toNat - 1) := by
  have h0 : j.toNat ≠ 0 := fun e => hj0 (UInt64.toNat_inj.mp (by simpa using e))
  have h6 := rd_toNat (env := env) 6 6 rfl
  have hsub : (j - 1).toNat = j.toNat - 1 := u_sub (by simp; omega)
  have hm : ((5 : UInt64) * (j - 1)).toNat = 5 * (j.toNat - 1) := by
    rw [WiringCSound.u_mul (by rw [hsub]; simp; have := hw.2.1; omega), hsub]; rfl
  rw [u_add (by rw [h6, hm]; have := hw.2.2.2.1; have := hw.2.1; omega), h6, hm]

/-- **The code's item variables are `itemAt`'s**, 255 for an absent item. -/
theorem itemVars_toNat (j : UInt64) (hj : j.toNat < 1 + wd env.w 3) :
    (itemVars (Model env) j).toNat =
      match itemAt (decode env.w) j.toNat with
      | some it => it.vars
      | none => 255 := by
  unfold itemVars itemAt
  by_cases h0 : j = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, UInt64.toNat_zero, List.isEmpty_iff, ← List.length_eq_zero_iff,
      decode_flat_length (w := env.w)]
    have h2 := rd_toNat (env := env) 2 2 rfl
    by_cases hf : wd env.w 2 = 0
    · have h' : (rd (Model env) 2 == 0) = true := by
        rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [h2, hf]; rfl
      rw [ite_eq_left_of h', ite_eq_left_of hf]; rfl
    · have h' : ¬ (rd (Model env) 2 == 0) = true := by
        rw [beq_iff_eq]; intro e; apply hf; rw [← h2, e]; rfl
      rw [ite_eq_right_of_not h', ite_eq_right_of_not hf, clog_toNat, h2]
      simp [Item.vars]
  · have hj0 : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    rw [ite_eq_right_of_not (by simpa using h0), ite_eq_right_of_not hj0]
    dsimp only
    have hb : j.toNat - 1 < wd env.w 3 := by omega
    rw [decode_block (w := env.w) _ hb]
    dsimp only
    have hr := rec_toNat hw j h0 hj
    have hB := hw.2.2.2.2.2 (j.toNat - 1) hb
    have hc := rd_toNat (env := env) _ _ hr
    have ha := rd_toNat (env := env) _ _ (lin _ 4 _ 4 hr rfl (by have := hw.2.1; have := hw.2.2.2.1; omega))
    have hn := rd_toNat (env := env) _ _ ha
    simp only [blockAt, tableAt, List.length_map, List.length_range]
    by_cases he : wd env.w (wd env.w 6 + 5 * (j.toNat - 1)) = 0 ∨
        wd env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4)) = 0
    · have hne : ¬ ((rd (Model env) (rd (Model env) 6 + 5 * (j - 1)) != 0 &&
          rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * (j - 1) + 4)) != 0) = true) := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not]
        intro h1
        apply UInt64.toNat_inj.mp
        rcases he with e | e
        · exact absurd (UInt64.toNat_inj.mp (by rw [hc, e]; rfl)) h1
        · rw [hn, e]; rfl
      rw [ite_eq_right_of_not hne, ite_eq_left_of (by
        rcases he with e | e
        · exact Or.inl e
        · exact Or.inr (List.length_eq_zero_iff.mp (by simpa using e)))]
      rfl
    · have he' : ¬ (wd env.w (wd env.w 6 + 5 * (j.toNat - 1)) = 0 ∨
          (List.range (wd env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4)))).map
            (rowAt env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4))) = []) := by
        simpa using he
      have hyes : (rd (Model env) (rd (Model env) 6 + 5 * (j - 1)) != 0 &&
          rd (Model env) (rd (Model env) (rd (Model env) 6 + 5 * (j - 1) + 4)) != 0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨fun e => he (Or.inl (by rw [← hc, e]; rfl)), fun e => he (Or.inr (by rw [← hn, e]; rfl))⟩
      rw [ite_eq_left_of hyes, ite_eq_right_of_not he']
      have hcl : ceilLog2 (wd env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4))) ≤ 40 :=
        ceilLog2_lt40 _ hB.2.2.2.2.1.2.1
      have hcc : ceilLog2 (wd env.w (wd env.w 6 + 5 * (j.toNat - 1))) ≤ 40 := ceilLog2_lt40 _ hB.1
      rw [u_add (by rw [clog_toNat, clog_toNat, hn, hc]; omega), clog_toNat, clog_toNat, hn, hc]
      simp [Item.vars]

end items

/-! ## The row variables -/

section size

variable {H T : Type} [Ops H T]

/-- The space the items from `j` on take. -/
def sizeRest (H : Type) {T : Type} [Ops H T] (nI j : UInt64) : Nat :=
  ((List.range' j.toNat (nI.toNat - j.toNat)).map fun k =>
    if itemVars H (UInt64.ofNat k) = 255 then 0 else 2 ^ (itemVars H (UInt64.ofNat k)).toNat).sum

theorem sizeRest_step (nI j : UInt64) (h : j < nI) :
    sizeRest H nI j = (if itemVars H j = 255 then 0 else 2 ^ (itemVars H j).toNat) + sizeRest H nI (j + 1) := by
  have hj := UInt64.lt_iff_toNat_lt.1 h
  unfold sizeRest
  rw [succ_toNat h, show nI.toNat - j.toNat = (nI.toNat - (j.toNat + 1)) + 1 by omega, List.range'_succ,
    List.map_cons, List.sum_cons, UInt64.ofNat_toNat]

theorem sizeRest_end (nI j : UInt64) (h : ¬ j < nI) : sizeRest H nI j = 0 := by
  unfold sizeRest; rw [show nI.toNat - j.toNat = 0 by have := unot h; omega]; rfl

theorem sizeFrom_max (nI j : UInt64) : sizeFrom H nI j 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by
  by_cases h : j < nI
  · rw [sizeFrom, dite_eq_left h]; dsimp only
    have e : (if itemVars H j == 255 then (0xFFFFFFFFFFFFFFFF : UInt64)
        else if ((0xFFFFFFFFFFFFFFFF : UInt64) == 0xFFFFFFFFFFFFFFFF || itemVars H j > 56 ||
          (0xFFFFFFFFFFFFFFFF : UInt64) + pow2 (itemVars H j) > pow2 56) = true then 0xFFFFFFFFFFFFFFFF
        else 0xFFFFFFFFFFFFFFFF + pow2 (itemVars H j)) = 0xFFFFFFFFFFFFFFFF := by
      split
      · rfl
      · rw [ite_eq_left_of (by simp)]
    rw [e]; exact sizeFrom_max nI (j + 1)
  · rw [sizeFrom, dite_eq_right h]
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- **A total the code did not refuse is exact**: every item from `j` on has at most 56 variables,
and the total is `acc` plus their sizes, at most `2 ^ 56`. -/
theorem sizeFrom_ok (nI j acc : UInt64) (hacc : acc.toNat ≤ 2 ^ 56)
    (hne : sizeFrom H nI j acc ≠ 0xFFFFFFFFFFFFFFFF) :
    (∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVars H k ≠ 255 → (itemVars H k).toNat ≤ 56) ∧
      (sizeFrom H nI j acc).toNat = acc.toNat + sizeRest H nI j ∧ acc.toNat + sizeRest H nI j ≤ 2 ^ 56 := by
  by_cases h : j < nI
  · have hj := UInt64.lt_iff_toNat_lt.1 h
    have hs := succ_toNat h
    rw [sizeRest_step nI j h]
    rw [sizeFrom, dite_eq_left h] at hne ⊢; dsimp only at hne ⊢
    by_cases hv : itemVars H j = 255
    · rw [ite_eq_left_of (by simp [hv])] at hne ⊢
      obtain ⟨a1, a2, a3⟩ := sizeFrom_ok nI (j + 1) acc hacc hne
      refine ⟨fun k hk1 hk2 hk3 => ?_, by rw [a2]; simp [hv], by simp [hv]; omega⟩
      by_cases hkj : k = j
      · subst hkj; exact absurd hv hk3
      · have : k.toNat ≠ j.toNat := fun e => hkj (UInt64.toNat_inj.mp e)
        exact a1 k (by omega) hk2 hk3
    · rw [ite_eq_right_of_not (by simp [hv])] at hne ⊢
      by_cases hr : (acc == 0xFFFFFFFFFFFFFFFF || itemVars H j > 56 || acc + pow2 (itemVars H j) > pow2 56) = true
      · rw [ite_eq_left_of hr, sizeFrom_max] at hne; exact absurd rfl hne
      · rw [ite_eq_right_of_not hr] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hr
        obtain ⟨⟨_, hv56⟩, hsum⟩ := hr
        have hv56' : (itemVars H j).toNat ≤ 56 := by
          have := mt UInt64.lt_iff_toNat_lt.2 hv56; simp only [UInt64.reduceToNat] at this; omega
        have hp : (pow2 (itemVars H j)).toNat = 2 ^ (itemVars H j).toNat := pow2_toNat _ (by omega)
        have hp56 : (pow2 56).toNat = 2 ^ 56 := pow2_toNat 56 (by decide)
        have hle : acc.toNat + 2 ^ (itemVars H j).toNat < 2 ^ 64 := by
          have : 2 ^ (itemVars H j).toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hv56'
          omega
        have hadd : (acc + pow2 (itemVars H j)).toNat = acc.toNat + 2 ^ (itemVars H j).toNat := by
          rw [u_add (by rw [hp]; exact hle), hp]
        have hle56 : acc.toNat + 2 ^ (itemVars H j).toNat ≤ 2 ^ 56 := by
          have := mt UInt64.lt_iff_toNat_lt.2 hsum; rw [hadd, hp56] at this; omega
        obtain ⟨a1, a2, a3⟩ := sizeFrom_ok nI (j + 1) _ (by rw [hadd]; exact hle56) hne
        rw [hadd] at a2 a3
        refine ⟨fun k hk1 hk2 hk3 => ?_, by rw [a2]; simp [hv]; omega, by simp [hv]; omega⟩
        by_cases hkj : k = j
        · subst hkj; exact hv56'
        · have : k.toNat ≠ j.toNat := fun e => hkj (UInt64.toNat_inj.mp e)
          exact a1 k (by omega) hk2 hk3
  · rw [sizeRest_end nI j h, sizeFrom, dite_eq_right h]
    refine ⟨fun k hk1 hk2 _ => absurd hk2 (by have := unot h; omega), by simp, by omega⟩
termination_by (nI - j).toNat
decreasing_by all_goals exact sub_succ_lt h

end size

theorem sizeSum_filterMap {α : Type} (f : α → Option Item) (l : List α) :
    sizeSum (l.filterMap f) = (l.map fun a => match f a with | some it => 2 ^ it.vars | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp only [List.filterMap_cons, h, sizeSum, List.map_cons, List.sum_cons, ih] <;> omega

theorem sizeSum_perm {l l' : List Item} (h : l.Perm l') : sizeSum l = sizeSum l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sizeSum, ih]
  | swap x y l => simp only [sizeSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every item has at most 80 variables (each count below `2 ^ 40`). -/
theorem itemAt_vars_le {w : UInt64 → UInt64} (hw : WordsOk w) (k : Nat) (it : Item)
    (h : itemAt (decode w) k = some it) : it.vars ≤ 80 := by
  unfold itemAt at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · cases h
      simp only [Item.vars, decode_flat_length (w := w)]
      have := ceilLog2_lt40 _ hw.2.2.2.2.1.2.1; omega
  · split at h
    · rename_i B hB
      split at h
      · exact absurd h (by simp)
      · cases h
        have hb : k - 1 < wd w 3 := by
          have := List.getElem?_eq_some_iff.mp hB; simp [decode] at this; omega
        rw [decode_block _ hb] at hB
        cases hB
        have hO := hw.2.2.2.2.2 (k - 1) hb
        simp only [Item.vars, blockAt, tableAt, List.length_map, List.length_range]
        have := ceilLog2_lt40 _ hO.1; have := ceilLog2_lt40 _ hO.2.2.2.2.1.2.1; omega
    · exact absurd h (by simp)

section rowvars

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
include hw

theorem nI_toNat : (1 + rd (Model env) 3).toNat = 1 + wd env.w 3 := by
  rw [u_add (by rw [rd_toNat 3 3 rfl]; have := hw.2.1; simp; omega), rd_toNat 3 3 rfl]; rfl

theorem sizeRest_eq :
    sizeRest (Model env) (1 + rd (Model env) 3) 0 = sizeSum (decode env.w).plan := by
  rw [show sizeSum (decode env.w).plan = sizeSum (decode env.w).items from
    sizeSum_perm (List.mergeSort_perm _ _), items_eq, sizeSum_filterMap, decode_blocks_length]
  unfold sizeRest
  rw [nI_toNat hw, UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range']
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have hx : (UInt64.ofNat k).toNat = k := u_ofNat (by have := hw.2.1; omega)
  have hv := itemVars_toNat hw (UInt64.ofNat k) (by rw [hx]; exact hk')
  rw [hx] at hv
  cases hi : itemAt (decode env.w) k with
  | none =>
    rw [hi] at hv
    have : itemVars (Model env) (UInt64.ofNat k) = 255 := UInt64.toNat_inj.mp (by rw [hv]; rfl)
    simp [this]
  | some it =>
    rw [hi] at hv
    have : itemVars (Model env) (UInt64.ofNat k) ≠ 255 := fun e => by
      rw [e] at hv
      have := itemAt_vars_le hw k it hi
      simp only [UInt64.reduceToNat] at hv
      omega
    simp [this, hv]

omit hw in
/-- An item of the plan is `itemAt k` for some `k` the code walks. -/
theorem plan_mem (it : Item) (h : it ∈ (decode env.w).plan) :
    ∃ k, k < 1 + wd env.w 3 ∧ itemAt (decode env.w) k = some it := by
  have h' := (List.mergeSort_perm _ _).mem_iff.mp h
  rw [items_eq, List.mem_filterMap, decode_blocks_length] at h'
  obtain ⟨k, hk, e⟩ := h'
  exact ⟨k, List.mem_range.mp hk, e⟩

/-- **When the code places the items, its row variables are `WordSys.rowVars`**, the items take
at most `2 ^ 56` rows and each has at most 56 variables. `hrv` is the Rust evaluator's own check
(`WordRowsEval::new` refuses `rv ≥ 64`). -/
theorem rowVarsOf_eq (hrv : (rowVarsOf (Model env)).toNat < 64) :
    (rowVarsOf (Model env)).toNat = (decode env.w).rowVars ∧ sizeSum (decode env.w).plan ≤ 2 ^ 56 ∧
      ∀ it ∈ (decode env.w).plan, it.vars ≤ 56 := by
  unfold rowVarsOf at hrv ⊢
  dsimp only at hrv ⊢
  by_cases hm : sizeFrom (Model env) (1 + rd (Model env) 3) 0 0 = 0xFFFFFFFFFFFFFFFF
  · rw [ite_eq_left_of (by simp [hm])] at hrv; exact absurd hrv (by decide)
  rw [ite_eq_right_of_not (by simpa using hm)]
  obtain ⟨a1, a2, a3⟩ := sizeFrom_ok (H := Model env) _ 0 0 (by simp) hm
  rw [sizeRest_eq hw, UInt64.toNat_zero, Nat.zero_add] at a2 a3
  refine ⟨by rw [clog_toNat, a2]; rfl, a3, fun it hit => ?_⟩
  obtain ⟨k, hk, hi⟩ := plan_mem it hit
  have hx : (UInt64.ofNat k).toNat = k := u_ofNat (by have := hw.2.1; omega)
  have hv := itemVars_toNat hw (UInt64.ofNat k) (by rw [hx]; exact hk)
  rw [hx, hi] at hv
  have hne : itemVars (Model env) (UInt64.ofNat k) ≠ 255 := fun e => by
    rw [e] at hv; have := itemAt_vars_le hw k it hi; simp only [UInt64.reduceToNat] at hv; omega
  have := a1 (UInt64.ofNat k) (by simp) (by rw [hx, nI_toNat hw]; exact hk) hne
  simp only at hv
  omega

end rowvars

end Dsig.Verifier.WordRowsCWords
