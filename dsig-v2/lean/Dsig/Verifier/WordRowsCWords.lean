import Dsig.Verifier.WordRowsCSound
import Dsig.Verifier.WiringCWords

/-! # The statement's words as a `WordSys`, and the placement walk

`Dsig.Verifier.WordRowsC` reads a word system from the words of its statement (`Ops.word`, laid
out as its module doc says). `decode` is the `WordRowsSpec.WordSys` those words hold, and
`WordsOk` is what makes the code's `UInt64` index arithmetic over them exact: every count and
offset below `2 ^ 40`, every term range ordered, every term's shift index inside the shift list,
every template entry inside its template's rows and sides, every reference kind `0` or `1`. A
template's terms are stored code by code (`groupAt`), and `decode` reads side `s` of its row `t` as
that row and side's entries in code order (`templSideAt`). The compiled `WordRowsC.wordsOk` decides it (`wordsOk_iff`); the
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
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr vec_length)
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

/-- The address of entry `k` of code `c` in the template at `a`. -/
def entryAt (w : UInt64 → UInt64) (a c k : Nat) : Nat := wd w (a + 3) + 3 * (wd w (wd w (a + 2) + c) + k)

/-- The entries of code `c` in the template at `a`, each its row, its side and the packed shift its
index names in the shift list. -/
def groupAt (w : UInt64 → UInt64) (a c : Nat) : List (Nat × Nat × Nat) :=
  (List.range (wd w (wd w (a + 2) + c + 1) - wd w (wd w (a + 2) + c))).map fun k =>
    (wd w (entryAt w a c k), wd w (entryAt w a c k + 1), wd w (wd w 4 + wd w (entryAt w a c k + 2)))

/-- The entries of the first `N` codes of the template at `a`, code by code, each as its code, row,
side and packed shift. -/
def templEntries (w : UInt64 → UInt64) (a N : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range N).flatMap fun c => (groupAt w a c).map fun e => (c, e)

/-- The term an entry gives side `s` of row `t`: its code and shift, when it is of that row and
side. -/
def selAt (t s : Nat) (x : Nat × Nat × Nat × Nat) : Option (Nat × Nat) :=
  if x.2.1 = t ∧ x.2.2.1 = s then some (x.1, x.2.2.2) else none

/-- Side `s` of row `i` of the template at `a` of `N` codes: its constant, and the entries of that
row and side, code by code. -/
def templSideAt (w : UInt64 → UInt64) (a N i s : Nat) : Side :=
  ⟨wd w (wd w (a + 1) + 3 * i + s), (templEntries w a N).filterMap (selAt i s)⟩

def templRowAt (w : UInt64 → UInt64) (a N i : Nat) : Row :=
  ⟨templSideAt w a N i 0, templSideAt w a N i 1, templSideAt w a N i 2⟩

/-- The first `n` rows of the template at `a` of `N` codes. -/
def templAt (w : UInt64 → UInt64) (a n N : Nat) : List Row := (List.range n).map (templRowAt w a N)

/-- Block `b`, from its record at `w[6] + 5 b`. -/
def blockAt (w : UInt64 → UInt64) (b : Nat) : Block :=
  let r := wd w 6 + 5 * b
  ⟨wd w r, wd w (r + 1), (List.range (wd w (r + 2))).map (refAt w (wd w (r + 3))),
    templAt w (wd w (r + 4)) (wd w (wd w (r + 4))) (wd w (r + 2))⟩

/-- The word system the words hold: the flat rows are the first `w[2]` rows of the table at `w[5]`
(the code reads their count from word `2`), a block's template the rows its header counts, each
side's terms its entries code by code. -/
def decode (w : UInt64 → UInt64) : WordSys :=
  ⟨wd w 0, tableAt w (wd w 5) (wd w 2), (List.range (wd w 3)).map (blockAt w)⟩

/-! ## What the receiver checks -/

/-- The first `n` rows of the row table at `a` are in bounds: its header, each side's term range
ordered and below `2 ^ 40`, and each term's shift index below `nOps` and its word (in a template,
its code) below `nW`. -/
def TableOk (w : UInt64 → UInt64) (nOps nW a n : Nat) : Prop :=
  a < 2 ^ 40 ∧ n < 2 ^ 40 ∧ wd w (a + 1) < 2 ^ 40 ∧ wd w (a + 2) < 2 ^ 40 ∧ wd w (a + 3) < 2 ^ 40 ∧
  ∀ i < n, ∀ s < 3,
    wd w (wd w (a + 2) + 3 * i + s) ≤ wd w (wd w (a + 2) + 3 * i + s + 1) ∧
    wd w (wd w (a + 2) + 3 * i + s + 1) < 2 ^ 40 ∧
    ∀ k < wd w (wd w (a + 2) + 3 * i + s + 1) - wd w (wd w (a + 2) + 3 * i + s),
      wd w (wd w (a + 3) + 2 * (wd w (wd w (a + 2) + 3 * i + s) + k) + 1) < nOps ∧
      wd w (wd w (a + 3) + 2 * (wd w (wd w (a + 2) + 3 * i + s) + k)) < nW

instance (w : UInt64 → UInt64) (nOps nW a n : Nat) : Decidable (TableOk w nOps nW a n) := by
  unfold TableOk; infer_instance

/-- The template at `a` of `n` rows and `N` codes is in bounds: its header below `2 ^ 40`, each
code's entry range ordered and below `2 ^ 40`, each entry's row below `n`, its side below `3` and its
shift index below `nOps`. -/
def TemplOk (w : UInt64 → UInt64) (nOps N a n : Nat) : Prop :=
  a < 2 ^ 40 ∧ n < 2 ^ 40 ∧ wd w (a + 1) < 2 ^ 40 ∧ wd w (a + 2) < 2 ^ 40 ∧ wd w (a + 3) < 2 ^ 40 ∧
  ∀ c < N,
    wd w (wd w (a + 2) + c) ≤ wd w (wd w (a + 2) + c + 1) ∧ wd w (wd w (a + 2) + c + 1) < 2 ^ 40 ∧
    ∀ k < wd w (wd w (a + 2) + c + 1) - wd w (wd w (a + 2) + c),
      wd w (entryAt w a c k) < n ∧ wd w (entryAt w a c k + 1) < 3 ∧ wd w (entryAt w a c k + 2) < nOps

instance (w : UInt64 → UInt64) (nOps N a n : Nat) : Decidable (TemplOk w nOps N a n) := by
  unfold TemplOk; infer_instance

/-- What makes the code's index arithmetic exact, and the word and code bounds of
`WordSystem::validate`: flat terms read words below `wordCount` (word `0`), template entries lie in
their template's rows and sides (a template's codes are its references by construction), and an `.affine off stride` reference of a block with instances reads
words below `wordCount` in its last instance. `WordsOk.ok` turns it into `WordSys.ok`. A block's
reference kinds do not increase (its `.index` references come first), so a scan of the `.index`
codes stops at the first affine one (`WordRowsC.indexWAt`, `WordsOk.kind_le`). -/
def WordsOk (w : UInt64 → UInt64) : Prop :=
  wd w 1 < 2 ^ 40 ∧ wd w 3 < 2 ^ 40 ∧ wd w 4 < 2 ^ 40 ∧ wd w 6 < 2 ^ 40 ∧
  TableOk w (wd w 1) (wd w 0) (wd w 5) (wd w 2) ∧
  ∀ b < wd w 3,
    wd w (wd w 6 + 5 * b) < 2 ^ 40 ∧ wd w (wd w 6 + 5 * b + 2) < 2 ^ 40 ∧
    wd w (wd w 6 + 5 * b + 3) < 2 ^ 40 ∧ wd w (wd w 6 + 5 * b + 4) < 2 ^ 40 ∧
    TemplOk w (wd w 1) (wd w (wd w 6 + 5 * b + 2)) (wd w (wd w 6 + 5 * b + 4))
      (wd w (wd w (wd w 6 + 5 * b + 4))) ∧
    ∀ c < wd w (wd w 6 + 5 * b + 2), wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c) ≤ 1 ∧
      (wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c) = 0 → wd w (wd w 6 + 5 * b) = 0 ∨
        wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c + 1) +
          (wd w (wd w 6 + 5 * b) - 1) * wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c + 2) < wd w 0) ∧
      (c + 1 < wd w (wd w 6 + 5 * b + 2) →
        wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c + 3) ≤ wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c))

instance (w : UInt64 → UInt64) : Decidable (WordsOk w) := by unfold WordsOk; infer_instance

/-- The rows of a table that `TableOk` admits read words (in a template, codes) below its bound. -/
theorem tableAt_termsBelow {w : UInt64 → UInt64} {nOps nW a n : Nat} (h : TableOk w nOps nW a n) :
    ∀ R ∈ tableAt w a n, R.termsBelow nW := by
  intro R hR s hs t ht
  simp only [tableAt, List.mem_map, List.mem_range] at hR
  obtain ⟨i, hi, rfl⟩ := hR
  have hside : (rowAt w a i).side s = sideAt w a i s := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hside] at ht
  simp only [sideAt, termsAt, List.mem_map, List.mem_range] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  exact ((h.2.2.2.2.2 i hi s hs).2.2 k hk).2

/-- A template's rows name only its codes. -/
theorem templAt_termsBelow (w : UInt64 → UInt64) (a n N : Nat) : ∀ R ∈ templAt w a n N, R.termsBelow N := by
  intro R hR s hs t ht
  simp only [templAt, List.mem_map, List.mem_range] at hR
  obtain ⟨i, hi, rfl⟩ := hR
  have hside : (templRowAt w a N i).side s = templSideAt w a N i s := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hside] at ht
  simp only [templSideAt, List.mem_filterMap] at ht
  obtain ⟨x, hx, hsel⟩ := ht
  simp only [templEntries, List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨c, hc, e, -, rfl⟩ := hx
  unfold selAt at hsel
  split at hsel
  · cases hsel; exact hc
  · cases hsel

/-- **Words that `WordsOk` admits hold a system that `WordSys.ok` admits**, so the spec's
multilinear-extension theorems (`WordSys.weight_eq_mle`) need nothing beyond the compiled
`wordsOk` (`wordsOk_sound`). -/
theorem WordsOk.ok {w : UInt64 → UInt64} (hw : WordsOk w) : (decode w).ok := by
  refine ⟨tableAt_termsBelow hw.2.2.2.2.1, fun B hB => ?_⟩
  simp only [decode, List.mem_map, List.mem_range] at hB
  obtain ⟨b, hb, rfl⟩ := hB
  have hB := hw.2.2.2.2.2 b hb
  refine ⟨?_, ?_⟩
  · simpa [blockAt] using templAt_termsBelow w _ _ _
  · by_cases h0 : wd w (wd w 6 + 5 * b) = 0
    · exact Or.inl h0
    · refine Or.inr fun ref href => ?_
      simp only [blockAt, List.mem_map, List.mem_range] at href
      obtain ⟨c, hc, rfl⟩ := href
      unfold refAt
      split
      · rename_i hz
        rcases (hB.2.2.2.2.2 c hc).2.1 hz with h | h
        · exact absurd h h0
        · exact h
      · trivial

/-- A block's reference kinds do not increase: from code `c` to a later code `c'`. -/
theorem WordsOk.kind_le {w : UInt64 → UInt64} (hw : WordsOk w) {b : Nat} (hb : b < wd w 3) {c c' : Nat}
    (hc : c ≤ c') (hc' : c' < wd w (wd w 6 + 5 * b + 2)) :
    wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c') ≤ wd w (wd w (wd w 6 + 5 * b + 3) + 3 * c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  induction d with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have h := ((hw.2.2.2.2.2 b hb).2.2.2.2.2 (c + m) (by omega)).2.2 (by omega)
    rw [show wd w (wd w 6 + 5 * b + 3) + 3 * (c + (m + 1)) = wd w (wd w 6 + 5 * b + 3) + 3 * (c + m) + 3 by
      omega]
    exact Nat.le_trans h (ih (by omega) (by omega))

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

/-- **The code's word variables are `WordSys.wordVars`.** -/
theorem wordVarsOf_toNat {F : Type} [LawfulCommRing F] {env : Env F} :
    (wordVarsOf (Model env)).toNat = (decode env.w).wordVars := by
  unfold wordVarsOf WordSys.wordVars
  rw [clog_toNat, rd_toNat 0 0 rfl]; rfl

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
    simp only [blockAt, templAt, List.length_map, List.length_range]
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
            (templRowAt env.w (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 4))
              (wd env.w (wd env.w 6 + 5 * (j.toNat - 1) + 2))) = []) := by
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
        simp only [Item.vars, blockAt, templAt, List.length_map, List.length_range]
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

/-! ## The walk -/

theorem nextLevel_same : WordRowsC.nextLevel = WiringC.nextLevel := rfl

section walkModel

variable {F : Type} [LawfulCommRing F] {env : Env F}

theorem top_append (t : List F) (v : F) (h : t.length + 1 < 2 ^ 64) :
    (top (H := Model env) (t ++ [v]) : F) = v := by
  simp only [top, get_def, len_def, List.length_append, List.length_singleton]
  have h1 : (UInt64.ofNat (t.length + 1) - 1).toNat = t.length := by
    rw [u_sub (by rw [u_ofNat h]; simp), u_ofNat h]; simp
  rw [h1]
  simp [List.getD_eq_getElem?_getD]

/-- The values of the visited items, each at its cursor. -/
def sumVis (vars : UInt64 → UInt64) (val : UInt64 → UInt64 → F) : UInt64 → List UInt64 → F
  | _, [] => zero
  | c, j :: js => add (val j c) (sumVis vars val (c + pow2 (vars j)) js)

/-- **`walk` pushes the sum of the items it visits.** For an item function that, on any scratch
list extending `t0`, appends at most `M` entries and, when the list it leaves has fewer than `L`
entries, pushes `val j c` at item `j` and base `c`, `walk` appends at most `M` per visited item
plus one, and when the list it leaves has fewer than `L` entries its last entry is `acc` plus the
visited items' values, placed from cursor `c`. -/
theorem walk_eq (nI : UInt64) (item : List F → UInt64 → UInt64 → List F) (t0 : List F)
    (val : UInt64 → UInt64 → F) (M L : Nat) (hL : L ≤ 2 ^ 64)
    (hB : ∀ (pre : List F) (j c : UInt64), j.toNat < nI.toNat → itemVars (Model env) j ≠ 255 →
      ∃ tl : List F, item (t0 ++ pre) j c = t0 ++ pre ++ tl ∧ tl.length ≤ M ∧
        ((t0 ++ pre ++ tl).length < L → (top (H := Model env) (t0 ++ pre ++ tl) : F) = val j c))
    (v j nxt c : UInt64) (acc : F) (pre : List F) (hv : v.toNat < 255) :
    ∃ tl : List F, walk (H := Model env) nI item (t0 ++ pre) v j nxt c acc = t0 ++ pre ++ tl ∧
      tl.length ≤ (visits (itemVars (Model env)) nI v j nxt).length * M + 1 ∧
      ((t0 ++ pre ++ tl).length < L → (top (H := Model env) (t0 ++ pre ++ tl) : F) =
        add acc (sumVis (itemVars (Model env)) val c (visits (itemVars (Model env)) nI v j nxt))) := by
  by_cases h : j < nI
  · by_cases hvj : itemVars (Model env) j == v
    · have hvis : visits (itemVars (Model env)) nI v j nxt = j :: visits (itemVars (Model env)) nI v (j + 1) nxt := by
        rw [visits, dite_eq_left h, ite_eq_left_of hvj]
      rw [hvis, List.length_cons]
      rw [walk, dite_eq_left h]
      dsimp only
      rw [ite_eq_left_of hvj]
      have hv255 : itemVars (Model env) j ≠ 255 := by
        rw [beq_iff_eq] at hvj; rw [hvj]; intro e; rw [e] at hv; exact absurd hv (by decide)
      obtain ⟨tl1, e1, l1, v1⟩ := hB pre j c (UInt64.lt_iff_toNat_lt.1 h) hv255
      have ea : t0 ++ pre ++ tl1 = t0 ++ (pre ++ tl1) := by simp
      rw [ea] at e1 v1
      rw [e1]
      obtain ⟨tl2, e2, l2, v2⟩ := walk_eq nI item t0 val M L hL hB v (j + 1) nxt
        (c + pow2 v) (Ops.add (acc : Model env) (top (H := Model env) (t0 ++ (pre ++ tl1))) : Model env)
        (pre ++ tl1) hv
      rw [e2]
      refine ⟨tl1 ++ tl2, by simp, ?_, fun hlt => ?_⟩
      · simp only [List.length_append]; rw [Nat.add_mul]; omega
      · rw [show t0 ++ pre ++ (tl1 ++ tl2) = t0 ++ (pre ++ tl1) ++ tl2 by simp] at hlt ⊢
        have h1 : (t0 ++ (pre ++ tl1)).length < L := by simp only [List.length_append] at hlt ⊢; omega
        rw [v2 hlt, add_def, v1 h1]
        rw [beq_iff_eq] at hvj
        simp only [sumVis, hvj, LawfulCommRing.add_assoc]
    · have hvis : visits (itemVars (Model env)) nI v j nxt =
          visits (itemVars (Model env)) nI v (j + 1) (WiringC.nextLevel v (itemVars (Model env) j) nxt) := by
        rw [visits, dite_eq_left h, ite_eq_right_of_not hvj]
      rw [hvis]
      rw [walk, dite_eq_left h]
      dsimp only
      rw [ite_eq_right_of_not hvj, nextLevel_same]
      exact walk_eq nI item t0 val M L hL hB v (j + 1) _ c acc pre hv
  · by_cases hlv : nxt < v
    · have hvis : visits (itemVars (Model env)) nI v j nxt = visits (itemVars (Model env)) nI nxt 0 nxt := by
        rw [visits, dite_eq_right h, dite_eq_left hlv]
      rw [hvis]
      rw [walk, dite_eq_right h, dite_eq_left hlv]
      exact walk_eq nI item t0 val M L hL hB nxt 0 nxt c acc pre
        (by have := UInt64.lt_iff_toNat_lt.1 hlv; omega)
    · have hvis : visits (itemVars (Model env)) nI v j nxt = [] := by
        rw [visits, dite_eq_right h, dite_eq_right hlv]
      rw [hvis]
      rw [walk, dite_eq_right h, dite_eq_right hlv, push_def]
      refine ⟨[acc], rfl, by simp, fun hlt => ?_⟩
      rw [top_append _ _ (by simp only [List.length_append, List.length_singleton] at hlt ⊢; omega)]
      simp only [sumVis, LawfulCommRing.add_zero]
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 hlv)

end walkModel

/-! ## The walk visits the plan -/

section levels

variable {H T : Type} [Ops H T]

theorem maxFrom_ge (nI j acc : UInt64) :
    acc.toNat ≤ (maxFrom H nI j acc).toNat ∧
      ∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVars H k ≠ 255 →
        (itemVars H k).toNat ≤ (maxFrom H nI j acc).toNat := by
  by_cases h : j < nI
  · rw [maxFrom, dite_eq_left h]; dsimp only
    obtain ⟨a1, a2⟩ := WiringCWords.maxStep (itemVars H j) acc
    generalize (if (itemVars H j != 255 && decide (itemVars H j > acc)) = true then itemVars H j else acc) = A at a1 a2 ⊢
    obtain ⟨ih1, ih2⟩ := maxFrom_ge nI (j + 1) A
    have hs := succ_toNat h
    refine ⟨by omega, fun k hk1 hk2 hk3 => ?_⟩
    by_cases hkj : k = j
    · subst hkj; have := a2 hk3; omega
    · have : k.toNat ≠ j.toNat := fun e => hkj (UInt64.toNat_inj.mp e)
      exact ih2 k (by omega) hk2 hk3
  · rw [maxFrom, dite_eq_right h]
    refine ⟨Nat.le_refl _, fun k hk1 hk2 _ => ?_⟩
    have := unot h; omega
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

theorem maxFrom_le (nI j acc : UInt64) (B : Nat) (hacc : acc.toNat ≤ B)
    (hB : ∀ k : UInt64, j.toNat ≤ k.toNat → k.toNat < nI.toNat → itemVars H k ≠ 255 →
      (itemVars H k).toNat ≤ B) : (maxFrom H nI j acc).toNat ≤ B := by
  by_cases h : j < nI
  · rw [maxFrom, dite_eq_left h]; dsimp only
    have hs := succ_toNat h
    apply maxFrom_le nI (j + 1) _ B
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        exact hB j (Nat.le_refl _) (UInt64.lt_iff_toNat_lt.1 h) hc.1
      · exact hacc
    · intro k hk1 hk2 hk3; exact hB k (by omega) hk2 hk3
  · rw [maxFrom, dite_eq_right h]; exact hacc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

end levels

/-- The level `walkAll` starts at. -/
def maxLevel (H : Type) {T : Type} [Ops H T] : UInt64 := maxFrom H (1 + rd H 3) 0 0

section plan

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
  (hrv : (rowVarsOf (Model env)).toNat < 64)
include hw hrv

theorem vars_of_some (k : UInt64) (hk : k.toNat < 1 + wd env.w 3) (it : Item)
    (h : itemAt (decode env.w) k.toNat = some it) :
    (itemVars (Model env) k).toNat = it.vars ∧ it.vars ≤ 56 := by
  refine ⟨by rw [itemVars_toNat hw k hk, h], (rowVarsOf_eq hw hrv).2.2 it ?_⟩
  refine (List.mergeSort_perm _ _).mem_iff.mpr ?_
  rw [items_eq, List.mem_filterMap, decode_blocks_length]
  exact ⟨k.toNat, List.mem_range.mpr hk, h⟩

omit hrv in
theorem vars_of_none (k : UInt64) (hk : k.toNat < 1 + wd env.w 3)
    (h : itemAt (decode env.w) k.toNat = none) : itemVars (Model env) k = 255 := by
  apply UInt64.toNat_inj.mp; rw [itemVars_toNat hw k hk, h]; rfl

theorem maxLevel_le : (maxLevel (Model env)).toNat ≤ 56 := by
  have hN := nI_toNat hw
  refine maxFrom_le _ 0 0 56 (by decide) (fun k _ hk hv => ?_)
  rw [hN] at hk
  cases h : itemAt (decode env.w) k.toNat with
  | none => exact absurd (vars_of_none hw k hk h) hv
  | some it => have := vars_of_some hw hrv k hk it h; omega

/-- **The items `walk` visits, in its order, are the plan.** -/
theorem visits_plan :
    (visits (itemVars (Model env)) (1 + rd (Model env) 3) (maxLevel (Model env)) 0 (maxLevel (Model env))).filterMap
      (fun x => itemAt (decode env.w) x.toNat) = (decode env.w).plan := by
  have hN := nI_toNat hw
  have hv1 := vars_of_some hw hrv
  have hv0 := vars_of_none (env := env) hw
  have hmax : ∀ k : UInt64, k.toNat < (1 + rd (Model env) 3).toNat → itemVars (Model env) k ≠ 255 →
      (itemVars (Model env) k).toNat ≤ (maxLevel (Model env)).toNat :=
    fun k hk hv => (maxFrom_ge (H := Model env) (1 + rd (Model env) 3) 0 0).2 k (Nat.zero_le _) hk hv
  have hmle := maxLevel_le hw hrv
  rw [← decode_blocks_length (w := env.w)] at hN hv1 hv0
  generalize decode env.w = W at hN hv1 hv0 ⊢
  generalize maxLevel (Model env) = maxv at hmax hmle ⊢
  generalize 1 + rd (Model env) 3 = nI at hN hmax ⊢
  generalize itemVars (Model env) = vars at hv1 hv0 hmax ⊢
  have hI : LevelInv vars maxv 0 maxv := ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  have hmem : ∀ a : Nat, a ∈ (visits vars nI maxv 0 maxv).map UInt64.toNat ↔
      a ∈ (List.range (1 + W.blocks.length)).filter fun a => (itemAt W a).isSome := by
    intro a
    simp only [List.mem_map, List.mem_filter, List.mem_range, mem_visits vars nI maxv 0 maxv _ hI,
      UInt64.toNat_zero, Nat.zero_le, and_true]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      cases h : itemAt W x.toNat with
      | none =>
        have := hv0 x (by omega) h; rw [this] at hx2
        simp only [UInt64.reduceToNat] at hx2
        omega
      | some it => rfl
    · rintro ⟨ha, hs⟩
      have hx : (UInt64.ofNat a).toNat = a := u_ofNat (by have := nI.toNat_lt; omega)
      refine ⟨UInt64.ofNat a, ⟨by omega, ?_⟩, hx⟩
      obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hs
      rw [← hx] at hit
      obtain ⟨e1, e2⟩ := hv1 _ (by omega) it hit
      have hne : vars (UInt64.ofNat a) ≠ 255 := fun e => by rw [e] at e1; simp only [UInt64.reduceToNat] at e1; omega
      have := hmax (UInt64.ofNat a) (by omega) hne
      omega
  have hnd1 : ((visits vars nI maxv 0 maxv).map UInt64.toNat).Nodup := by
    refine (visits_pairwise vars nI maxv 0 maxv hI).map _ (fun a b hab e => ?_)
    have := UInt64.toNat_inj.mp e; subst this; unfold VisitLt at hab; omega
  have hnd2 : ((List.range (1 + W.blocks.length)).filter fun a => (itemAt W a).isSome).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
  have hperm2 : ((visits vars nI maxv 0 maxv).filterMap fun x => itemAt W x.toNat).Perm W.plan := by
    unfold WordSys.plan
    refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
    rw [items_eq, ← WiringCWords.filterMap_filter_isSome (itemAt W) (List.range (1 + W.blocks.length)),
      show ((visits vars nI maxv 0 maxv).filterMap fun x => itemAt W x.toNat) =
        ((visits vars nI maxv 0 maxv).map UInt64.toNat).filterMap (itemAt W) by
          rw [List.filterMap_map]; rfl]
    exact hperm.filterMap _
  have hpw : ((visits vars nI maxv 0 maxv).filterMap fun x => itemAt W x.toNat).Pairwise
      (fun a b => b.vars < a.vars ∨ (b.vars = a.vars ∧ kindIdx a.kind < kindIdx b.kind)) := by
    rw [List.pairwise_filterMap]
    refine (visits_pairwise vars nI maxv 0 maxv hI).imp_of_mem (fun {a b} ha hb hab => ?_)
    intro A hA B hB
    rw [mem_visits vars nI maxv 0 maxv _ hI] at ha hb
    obtain ⟨ea, -⟩ := hv1 a (by omega) A (Option.mem_def.mp hA)
    obtain ⟨eb, -⟩ := hv1 b (by omega) B (Option.mem_def.mp hB)
    unfold VisitLt at hab
    rcases hab with h | ⟨h1, h2⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      rw [itemAt_kind W _ A (Option.mem_def.mp hA), itemAt_kind W _ B (Option.mem_def.mp hB)]; exact h2
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => ?_) hpw (plan_order W) hperm2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega

end plan

/-! ## `walkAll` sums over `WordSys.placed` -/

section walkAll

variable {F : Type} [LawfulCommRing F] {env : Env F} (hw : WordsOk env.w)
  (hrv : (rowVarsOf (Model env)).toNat < 64)
include hw hrv

/-- An item function's value read off the placed item. -/
def valOf (valP : Placed → F) (j c : UInt64) : F :=
  match itemAt (decode env.w) j.toNat with
  | some it => valP ⟨it.kind, it.tv, it.iv, c.toNat⟩
  | none => zero

theorem sumVis_layout (valP : Placed → F) : ∀ (l : List UInt64) (c : UInt64),
    (∀ x ∈ l, x.toNat < 1 + wd env.w 3 ∧ (itemAt (decode env.w) x.toNat).isSome) →
    c.toNat + sizeSum (l.filterMap fun x => itemAt (decode env.w) x.toNat) ≤ 2 ^ 56 →
    sumVis (itemVars (Model env)) (valOf (env := env) valP) c l =
      WiringSpec.sumList ((layoutFrom c.toNat (l.filterMap fun x => itemAt (decode env.w) x.toNat)).map valP)
  | [], _, _, _ => rfl
  | x :: l, c, hl, hc => by
    obtain ⟨hx, hs⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hv, hv56⟩ := vars_of_some hw hrv x hx it hit
    rw [List.filterMap_cons, hit] at hc ⊢
    simp only [sizeSum] at hc
    have hp : (pow2 (itemVars (Model env) x)).toNat = 2 ^ it.vars := by
      rw [pow2_toNat _ (by omega), hv]
    have hc' : (c + pow2 (itemVars (Model env) x)).toNat = c.toNat + 2 ^ it.vars := by
      have : (2 : Nat) ^ 56 < 2 ^ 64 := by decide
      rw [u_add (by rw [hp]; omega), hp]
    simp only [sumVis, layoutFrom, List.map_cons, WiringSpec.sumList]
    rw [sumVis_layout valP l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by rw [hc']; omega), hc']
    simp only [valOf, hit]

/-- **`walkAll` pushes the sum over `WordSys.placed` of the item values**: for an item function
that, on any scratch list extending `t0`, appends at most `M` entries and, when the list it leaves
has fewer than `L` entries, pushes `valP` of the item placed at the cursor, `walkAll` extends `t0`
by at most `(1 + nB) M + 1` entries, and when the list it leaves has fewer than `L` entries its
last entry is `Σ_{P ∈ placed} valP P`. Who discharges the hypotheses: `hw` and `hrv` the receiver
(the compiled `wordsOk` and `WordRowsEval::new`); `hB` the item function's own lemma. -/
theorem walkAll_eq (t0 : List F) (item : List F → UInt64 → UInt64 → List F) (valP : Placed → F)
    (M L : Nat) (hL : L ≤ 2 ^ 64)
    (hB : ∀ (pre : List F) (j c : UInt64) (it : Item),
      j.toNat < 1 + wd env.w 3 → itemAt (decode env.w) j.toNat = some it →
      ∃ tl : List F, item (t0 ++ pre) j c = t0 ++ pre ++ tl ∧ tl.length ≤ M ∧
        ((t0 ++ pre ++ tl).length < L →
          (top (H := Model env) (t0 ++ pre ++ tl) : F) = valP ⟨it.kind, it.tv, it.iv, c.toNat⟩)) :
    ∃ tl : List F, walkAll (Model env) t0 item = t0 ++ tl ∧ tl.length ≤ (1 + wd env.w 3) * M + 1 ∧
      ((t0 ++ tl).length < L →
        (top (H := Model env) (t0 ++ tl) : F) = WiringSpec.sumList ((decode env.w).placed.map valP)) := by
  have hN := nI_toNat hw
  have hmle := maxLevel_le hw hrv
  have hI : LevelInv (itemVars (Model env)) (maxLevel (Model env)) 0 (maxLevel (Model env)) :=
    ⟨Nat.le_refl _, fun i hi => absurd hi (by simp)⟩
  have hvl := WiringCWords.visits_length (itemVars (Model env)) (1 + rd (Model env) 3) (maxLevel (Model env)) 0
    (maxLevel (Model env)) hI
  rw [hN] at hvl
  have hB' : ∀ (pre : List F) (j c : UInt64),
      j.toNat < (1 + rd (Model env) 3).toNat → itemVars (Model env) j ≠ 255 →
      ∃ tl : List F, item (t0 ++ pre) j c = t0 ++ pre ++ tl ∧ tl.length ≤ M ∧
        ((t0 ++ pre ++ tl).length < L → (top (H := Model env) (t0 ++ pre ++ tl) : F) = valOf (env := env) valP j c) := by
    intro pre j c hj hv
    rw [hN] at hj
    cases hit : itemAt (decode env.w) j.toNat with
    | none => exact absurd (vars_of_none hw j hj hit) hv
    | some it =>
      obtain ⟨tl, e1, e2, e3⟩ := hB pre j c it hj hit
      exact ⟨tl, e1, e2, fun hlt => by rw [e3 hlt]; simp only [valOf, hit]⟩
  obtain ⟨tl, e1, l1, e3⟩ := walk_eq (1 + rd (Model env) 3) item t0 (valOf (env := env) valP) M L hL
    hB' (maxLevel (Model env)) 0 (maxLevel (Model env)) 0 zero [] (by omega)
  simp only [List.append_nil] at e1 e3
  refine ⟨tl, e1, Nat.le_trans l1 (by have := Nat.mul_le_mul_right M hvl; omega), fun hlt => ?_⟩
  rw [e3 hlt, LawfulCommRing.zero_add]
  have hall : ∀ x ∈ visits (itemVars (Model env)) (1 + rd (Model env) 3) (maxLevel (Model env)) 0
      (maxLevel (Model env)), x.toNat < 1 + wd env.w 3 ∧ (itemAt (decode env.w) x.toNat).isSome := by
    intro x hx
    rw [mem_visits _ _ _ _ _ x hI, hN] at hx
    refine ⟨hx.1, ?_⟩
    cases hit : itemAt (decode env.w) x.toNat with
    | none =>
      have := vars_of_none hw x hx.1 hit
      rw [this] at hx; simp only [UInt64.reduceToNat] at hx; omega
    | some _ => rfl
  rw [sumVis_layout hw hrv valP _ 0 hall (by rw [visits_plan hw hrv, UInt64.toNat_zero, Nat.zero_add]; exact (rowVarsOf_eq hw hrv).2.1),
    visits_plan hw hrv]
  rfl

end walkAll

/-! ## The compiled check decides `WordsOk` -/

section check

variable {F : Type} [LawfulCommRing F] {env : Env F}

theorem allBelow_true (n : UInt64) (p : UInt64 → Bool) (h : allBelow n p = true) :
    ∀ k < n.toNat, p (UInt64.ofNat k) = true := by
  unfold allBelow at h
  rw [loop_eq] at h
  have key : ∀ (l : List Nat) (acc : Bool), l.foldl (fun a k => a && p (UInt64.ofNat k)) acc = true →
      acc = true ∧ ∀ k ∈ l, p (UInt64.ofNat k) = true := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, by simp⟩
    | cons x l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      obtain ⟨h1, h2⟩ := ih _ h
      simp only [Bool.and_eq_true] at h1
      exact ⟨h1.1, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h1.2, h2⟩⟩
  intro k hk
  exact (key _ _ h).2 k (List.mem_range.mpr hk)

theorem big_toNat : big.toNat = 2 ^ 40 := rfl

theorem rdw (i : UInt64) : (rd (Model env) i).toNat = wd env.w i.toNat := rd_toNat i _ rfl

theorem bigw (i : UInt64) (h : decide (rd (Model env) i < big) = true) : wd env.w i.toNat < 2 ^ 40 := by
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, big_toNat, rdw] at h; exact h

/-- **The compiled `tableOk` decides `TableOk`.** -/
theorem tableOk_sound (nOps nW a n : UInt64) (h : tableOk (Model env) nOps nW a n = true) :
    TableOk env.w nOps.toNat nW.toNat a.toNat n.toNat := by
  unfold tableOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hn⟩, h1⟩, h2⟩, h3⟩, hall⟩ := h
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, big_toNat] at ha hn
  have e1 : (a + 1).toNat = a.toNat + 1 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have e2 : (a + 2).toNat = a.toNat + 2 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have e3 : (a + 3).toNat = a.toNat + 3 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have b1 := bigw _ h1; have b2 := bigw _ h2; have b3 := bigw _ h3
  rw [e1] at b1; rw [e2] at b2; rw [e3] at b3
  refine ⟨ha, hn, b1, b2, b3, fun i hi s hs => ?_⟩
  have hside := allBelow_true _ _ (allBelow_true _ _ hall i hi) s hs
  unfold sideOk at hside
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨hle, hhi⟩, hks⟩ := hside
  have xi : (UInt64.ofNat i).toNat = i := u_ofNat (by omega)
  have xs : (UInt64.ofNat s).toNat = s := u_ofNat (by omega)
  have eo : (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s).toNat =
      wd env.w (a.toNat + 2) + 3 * i + s := by
    have := rdw (env := env) (a + 2); rw [e2] at this
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, this, xi, xs]; omega
  have eo1 : (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s + 1).toNat =
      wd env.w (a.toNat + 2) + 3 * i + s + 1 := by
    rw [UInt64.toNat_add, eo]; simp only [UInt64.reduceToNat]; omega
  rw [UInt64.le_iff_toNat_le, rdw, rdw, eo, eo1] at hle
  rw [UInt64.lt_iff_toNat_lt, big_toNat, rdw, eo1] at hhi
  refine ⟨hle, hhi, fun k hk => ?_⟩
  have hsub : (rd (Model env) (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s + 1) -
      rd (Model env) (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s)).toNat =
      wd env.w (wd env.w (a.toNat + 2) + 3 * i + s + 1) - wd env.w (wd env.w (a.toNat + 2) + 3 * i + s) := by
    rw [u_sub (by rw [rdw, rdw, eo, eo1]; exact hle), rdw, rdw, eo, eo1]
  have hk' := allBelow_true _ _ hks k (by rw [hsub]; exact hk)
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨hk1, hk2⟩ := hk'
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, rdw] at hk1 hk2
  have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
  have h3' := rdw (env := env) (a + 3); rw [e3] at h3'
  have hl := rdw (env := env) (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s); rw [eo] at hl
  have et : (rd (Model env) (a + 3) + 2 * (rd (Model env) (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s) +
      UInt64.ofNat k) + 1).toNat =
      wd env.w (a.toNat + 3) + 2 * (wd env.w (wd env.w (a.toNat + 2) + 3 * i + s) + k) + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3', hl, xk]; omega
  have et0 : (rd (Model env) (a + 3) + 2 * (rd (Model env) (rd (Model env) (a + 2) + 3 * UInt64.ofNat i + UInt64.ofNat s) +
      UInt64.ofNat k)).toNat =
      wd env.w (a.toNat + 3) + 2 * (wd env.w (wd env.w (a.toNat + 2) + 3 * i + s) + k) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3', hl, xk]; omega
  rw [et] at hk1
  rw [et0] at hk2
  exact ⟨hk1, hk2⟩

/-- **The compiled `templOk` decides `TemplOk`.** -/
theorem templOk_sound (nOps N a n : UInt64) (hN : N.toNat < 2 ^ 40) (h : templOk (Model env) nOps N a n = true) :
    TemplOk env.w nOps.toNat N.toNat a.toNat n.toNat := by
  unfold templOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hn⟩, h1⟩, h2⟩, h3⟩, hall⟩ := h
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, big_toNat] at ha hn
  have e1 : (a + 1).toNat = a.toNat + 1 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have e2 : (a + 2).toNat = a.toNat + 2 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have e3 : (a + 3).toNat = a.toNat + 3 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have b1 := bigw _ h1; have b2 := bigw _ h2; have b3 := bigw _ h3
  rw [e1] at b1; rw [e2] at b2; rw [e3] at b3
  refine ⟨ha, hn, b1, b2, b3, fun c hc => ?_⟩
  have hcode := allBelow_true _ _ hall c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
  obtain ⟨⟨hle, hhi⟩, hks⟩ := hcode
  have xc : (UInt64.ofNat c).toNat = c := u_ofNat (by omega)
  have h2' := rdw (env := env) (a + 2); rw [e2] at h2'
  have eo : (rd (Model env) (a + 2) + UInt64.ofNat c).toNat = wd env.w (a.toNat + 2) + c := by
    simp only [UInt64.toNat_add, h2', xc]; omega
  have eo1 : (rd (Model env) (a + 2) + UInt64.ofNat c + 1).toNat = wd env.w (a.toNat + 2) + c + 1 := by
    rw [UInt64.toNat_add, eo]; simp only [UInt64.reduceToNat]; omega
  rw [UInt64.le_iff_toNat_le, rdw, rdw, eo, eo1] at hle
  rw [UInt64.lt_iff_toNat_lt, big_toNat, rdw, eo1] at hhi
  refine ⟨hle, hhi, fun k hk => ?_⟩
  have hsub : (rd (Model env) (rd (Model env) (a + 2) + UInt64.ofNat c + 1) -
      rd (Model env) (rd (Model env) (a + 2) + UInt64.ofNat c)).toNat =
      wd env.w (wd env.w (a.toNat + 2) + c + 1) - wd env.w (wd env.w (a.toNat + 2) + c) := by
    rw [u_sub (by rw [rdw, rdw, eo, eo1]; exact hle), rdw, rdw, eo, eo1]
  have hk' := allBelow_true _ _ hks k (by rw [hsub]; exact hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨hk0, hk1⟩, hk2⟩ := hk'
  rw [UInt64.lt_iff_toNat_lt, rdw] at hk0 hk1 hk2
  have xk : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
  have h3' := rdw (env := env) (a + 3); rw [e3] at h3'
  have hl := rdw (env := env) (rd (Model env) (a + 2) + UInt64.ofNat c); rw [eo] at hl
  have et0 : (rd (Model env) (a + 3) + 3 * (rd (Model env) (rd (Model env) (a + 2) + UInt64.ofNat c) +
      UInt64.ofNat k)).toNat = entryAt env.w a.toNat c k := by
    unfold entryAt
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3', hl, xk]; omega
  have et1 : (rd (Model env) (a + 3) + 3 * (rd (Model env) (rd (Model env) (a + 2) + UInt64.ofNat c) +
      UInt64.ofNat k) + 1).toNat = entryAt env.w a.toNat c k + 1 := by
    rw [UInt64.toNat_add, et0]; unfold entryAt; simp only [UInt64.reduceToNat]; omega
  have et2 : (rd (Model env) (a + 3) + 3 * (rd (Model env) (rd (Model env) (a + 2) + UInt64.ofNat c) +
      UInt64.ofNat k) + 2).toNat = entryAt env.w a.toNat c k + 2 := by
    rw [UInt64.toNat_add, et0]; unfold entryAt; simp only [UInt64.reduceToNat]; omega
  rw [et0] at hk0
  rw [et1] at hk1
  rw [et2] at hk2
  exact ⟨hk0, hk1, hk2⟩

omit [LawfulCommRing F] in
/-- **The compiled `affineOk` decides the last instance's word bound** `off + (count - 1) · stride
< wc`. -/
theorem affineOk_sound (off stride count wc : UInt64) (h : affineOk off stride count wc = true) :
    off.toNat + (count.toNat - 1) * stride.toNat < wc.toNat := by
  unfold affineOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨ho, hc⟩ := h
  have ho' := UInt64.lt_iff_toNat_lt.1 ho
  rcases hc with hc | hs
  · have := UInt64.le_iff_toNat_le.1 hc
    simp only [UInt64.reduceToNat] at this
    rw [show count.toNat - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]; exact ho'
  · by_cases h1 : count.toNat ≤ 1
    · rw [show count.toNat - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]; exact ho'
    have hs' := UInt64.le_iff_toNat_le.1 hs
    have e1 : (wc - 1 - off).toNat = wc.toNat - 1 - off.toNat := by
      rw [u_sub (by rw [u_sub (by simp; omega)]; simp; omega), u_sub (by simp; omega)]; simp
    have e2 : (count - 1).toNat = count.toNat - 1 := by rw [u_sub (by simp; omega)]; simp
    rw [UInt64.toNat_div, e1, e2] at hs'
    have := (Nat.le_div_iff_mul_le (by omega)).1 hs'
    rw [Nat.mul_comm] at this
    omega

/-- **The compiled `wordsOk` decides `WordsOk`**: the Rust evaluator's refusal of words it rejects
discharges `WordsOk` in `WordRowsCEval`'s theorems. -/
theorem wordsOk_sound (h : wordsOk (Model env) = true) : WordsOk env.w := by
  unfold wordsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h6⟩, ht⟩, hb⟩ := h
  have b1 := bigw _ h1; have b3 := bigw _ h3; have b4 := bigw _ h4; have b6 := bigw _ h6
  simp only [UInt64.reduceToNat] at b1 b3 b4 b6
  have ht' := tableOk_sound _ _ _ _ ht
  rw [rdw, rdw, rdw, rdw] at ht'
  simp only [UInt64.reduceToNat] at ht'
  refine ⟨b1, b3, b4, b6, ht', fun b hb' => ?_⟩
  have hB := allBelow_true _ _ hb b (by rw [rdw]; exact hb')
  simp only [Bool.and_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨c0, c2⟩, c3⟩, c4⟩, ctab⟩, crefs⟩ := hB
  have xb : (UInt64.ofNat b).toNat = b := u_ofNat (by omega)
  have h6' := rdw (env := env) 6; simp only [UInt64.reduceToNat] at h6'
  have er : ∀ m : UInt64, m.toNat < 5 →
      (rd (Model env) 6 + 5 * UInt64.ofNat b + m).toNat = wd env.w 6 + 5 * b + m.toNat :=
    fun m hm => by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h6', xb]; omega
  have er0 : (rd (Model env) 6 + 5 * UInt64.ofNat b).toNat = wd env.w 6 + 5 * b := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h6', xb]; omega
  have b0 := bigw _ c0; rw [er0] at b0
  have b2 := bigw _ c2; rw [er 2 (by decide)] at b2; simp only [UInt64.reduceToNat] at b2
  have b3' := bigw _ c3; rw [er 3 (by decide)] at b3'; simp only [UInt64.reduceToNat] at b3'
  have b4' := bigw _ c4; rw [er 4 (by decide)] at b4'; simp only [UInt64.reduceToNat] at b4'
  have ctab' := templOk_sound _ _ _ _ (by rw [rdw, er 2 (by decide)]; exact b2) ctab
  rw [rdw, rdw, rdw, rdw, rdw, er 2 (by decide), er 4 (by decide)] at ctab'
  simp only [UInt64.reduceToNat] at ctab'
  refine ⟨b0, b2, b3', b4', ctab', fun c hc => ?_⟩
  have hc' := allBelow_true _ _ crefs c (by rw [rdw, er 2 (by decide)]; exact hc)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc'
  obtain ⟨⟨hk, hrest⟩, hord⟩ := hc'
  rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, rdw] at hk
  have xc : (UInt64.ofNat c).toNat = c := u_ofNat (by omega)
  have h3'' := rdw (env := env) (rd (Model env) 6 + 5 * UInt64.ofNat b + 3); rw [er 3 (by decide)] at h3''; simp only [UInt64.reduceToNat] at h3''
  have ec : ∀ m : UInt64, m.toNat < 4 →
      (rd (Model env) (rd (Model env) 6 + 5 * UInt64.ofNat b + 3) + 3 * UInt64.ofNat c + m).toNat =
        wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c + m.toNat :=
    fun m hm => by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3'', xc]; omega
  have ec0 : (rd (Model env) (rd (Model env) 6 + 5 * UInt64.ofNat b + 3) + 3 * UInt64.ofNat c).toNat =
      wd env.w (wd env.w 6 + 5 * b + 3) + 3 * c := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h3'', xc]; omega
  rw [ec0] at hk
  simp only [UInt64.reduceToNat] at hk
  refine ⟨hk, fun hz => ?_, fun hc1 => ?_⟩
  rotate_left
  · rcases hord with hle | hle
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, rdw, er 2 (by decide),
        u_add (by simp only [UInt64.reduceToNat]; omega), xc] at hle
      simp only [UInt64.reduceToNat] at hle
      omega
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, rdw, rdw, ec0, ec 3 (by decide)] at hle
      simpa only [UInt64.reduceToNat] using hle
  rcases hrest with (hone | hzero) | haff
  · have := congrArg UInt64.toNat hone
    rw [rdw, ec0] at this
    simp only [UInt64.reduceToNat] at this
    omega
  · have := congrArg UInt64.toNat hzero
    rw [rdw, er0] at this
    exact Or.inl this
  · have := affineOk_sound _ _ _ _ haff
    rw [rdw, rdw, rdw, rdw, ec 1 (by decide), ec 2 (by decide), er0] at this
    simp only [UInt64.reduceToNat] at this
    exact Or.inr this

end check

end Dsig.Verifier.WordRowsCWords
