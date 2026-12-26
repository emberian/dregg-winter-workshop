-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabEval

/-!
# The word system that a key's bytes describe

`keySys` reads a key's sections in the call data as a system of `Dsig.Verifier.WordRowsSpec`, the specification of a word-row
key's evaluation: its rows, with constants and terms, once per copy, as one uniform block. `keySys_entries` and
`keySys_constSum` say that its entries and constants are those of `KeccakSlabEval`; `weight_mle` that its weight is the
multilinear extension of its sparse constraint matrix at the two points.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero rep_inj slotWord)
open Dreggference.Evm.KeccakSlab.Binding (Fin fin_halt)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec sumTo_comm_local)
open Dsig.Verifier.WiringSpec (sumList ceilLog2 le_pow_ceilLog2)
open Dsig.Verifier.WordRowsSpec
set_option autoImplicit false

section

/-! ## A key's bytes as a word system -/

/-- Where a key's sections are in the call data, and its sizes: `N` rows and `W` words in each of `2^k` copies, whose rows
start `2^n` and whose words `2^cv` apart. -/
structure Sections where
  consts : Nat
  offs : Nat
  terms : Nat
  N : Nat
  M : Nat
  W : Nat
  n : Nat
  cv : Nat
  k : Nat

variable (data : Bytes) (K : Sections)

def Sections.ents : List Ent := keyEnts data K.offs K.terms K.N

/-- Row `i` of a copy: each side's constant, and its terms with their shifts packed. -/
def Sections.side (i σ : Nat) : Side := ⟨constAt data K.consts i σ, (sideEnts data K.offs K.terms i σ).map fun e => (e.word, packOp (opOf e.tag e.arg))⟩
def Sections.row (i : Nat) : Row := ⟨K.side data i 0, K.side data i 1, K.side data i 2⟩

/-- The copies as one block: word `w` of copy `c` is `w + c 2^cv`. -/
def Sections.block : Dsig.Verifier.WordRowsSpec.Block := ⟨2 ^ K.k, 0, (List.range K.W).map fun w => .affine w (2 ^ K.cv), (List.range K.N).map (K.row data)⟩

/-- **The word system of a key.** -/
def keySys : WordSys := ⟨(2 ^ K.k - 1) * 2 ^ K.cv + K.W, [], [K.block data]⟩

/-- The sizes agree: a copy's rows and words fit, and with more than one copy they lie as close as aligned copies can. -/
structure Sections.Ok : Prop where
  rows : 0 < K.N ∧ K.N ≤ 2 ^ K.n
  words : K.W ≤ 2 ^ K.cv
  tight : K.k = 0 ∨ K.n = ceilLog2 K.N

variable {data K}

theorem placed_eq (h : K.Ok) : (keySys data K).placed = [⟨.block 0, ceilLog2 K.N, ceilLog2 (2 ^ K.k), 0⟩] := by
  have hN := h.rows.1
  have i : (keySys data K).items = [⟨.block 0, ceilLog2 K.N, ceilLog2 (2 ^ K.k)⟩] := by
    have c : ¬ ((K.block data).count = 0 ∨ (K.block data).rows = []) := by
      rintro (h | h)
      · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos _))
      · have := congrArg List.length h; simp [Sections.block] at this; omega
    have l : (K.block data).rows.length = K.N := by simp [Sections.block]
    unfold WordSys.items
    show [] ++ (List.range 1).filterMap _ = _
    rw [List.nil_append, show List.range 1 = [0] from rfl]
    refine (List.filterMap_cons_some (b := ⟨.block 0, ceilLog2 (K.block data).rows.length, ceilLog2 (K.block data).count⟩) ?_).trans (by rw [l]; rfl)
    show (if (K.block data).count = 0 ∨ (K.block data).rows = [] then none else some _) = _
    rw [ite_eq_right c]
  unfold WordSys.placed WordSys.plan
  rw [i, List.mergeSort_singleton]; rfl

/-- The position of row `i` of copy `c`. -/
theorem pos_eq (h : K.Ok) {c i : Nat} (hc : c < 2 ^ K.k) : 0 + (i + 2 ^ ceilLog2 K.N * c) = 2 ^ K.n * c + i := by
  rcases h.tight with e | e
  · obtain rfl : c = 0 := by rw [e] at hc; simpa using hc
    simp
  · rw [← e]; omega

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem row_side (i σ : Nat) (hσ : σ < 3) : (K.row data i).side σ = K.side data i σ := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with rfl | rfl | rfl <;> rfl

theorem row_getD {i : Nat} (hi : i < K.N) : (K.block data).rows.getD i {} = K.row data i := by
  simp [Sections.block, List.getD_eq_getElem?_getD, hi]

theorem ref_word {w : Nat} (hw : w < K.W) : (K.block data).refs[w]? = some (.affine w (2 ^ K.cv)) := by simp [Sections.block, hw]

/-- **The entries of the system are the copies' terms.** -/
theorem keySys_entries (h : K.Ok) (he : ∀ e ∈ K.ents data, e.Ok K.W) : (keySys data K).entries = copies K.n K.cv K.k (K.ents data) := by
  unfold WordSys.entries
  rw [placed_eq h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  show ((List.range (2 ^ K.k)).flatMap fun c => (List.range (K.block data).rows.length).flatMap fun t =>
    (K.block data).rowEntries c (0 + (t + 2 ^ ceilLog2 K.N * c)) ((K.block data).rows.getD t {})) = _
  rw [show (K.block data).rows.length = K.N by simp [Sections.block]]
  refine flatMap_congr' fun c hc => ?_
  have hc := List.mem_range.1 hc
  show _ = ((List.range K.N).flatMap (rowEnts data K.offs K.terms)).map _
  rw [List.map_flatMap]
  refine flatMap_congr' fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [pos_eq h hc, row_getD hi']
  unfold Block.rowEntries rowEnts
  rw [List.map_flatMap]
  refine flatMap_congr' fun σ hσ => ?_
  rw [row_side i σ (List.mem_range.1 hσ)]
  show ((sideEnts data K.offs K.terms i σ).map _).flatMap _ = _
  rw [List.flatMap_map, ← List.flatMap_singleton' ((sideEnts data K.offs K.terms i σ).map (entryOf K.n K.cv c)), List.flatMap_map]
  refine flatMap_congr' fun e hm => ?_
  have ok := he e (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨σ, hσ, hm⟩⟩)
  obtain ⟨h1, h2⟩ := sideEnts_mem hm
  unfold Block.termEntries
  simp only [ref_word ok.word]
  show [_] = [entryOf K.n K.cv c e]
  unfold entryOf
  rw [h1, h2, Nat.mul_comm c, Nat.add_comm e.word]

theorem opBits_zero (l : List F) : opBits 0 0 l = zero := sumTo_eq_zero 64 fun dst _ => by
  cases Dsig.Sheetpan.srcBit 0 dst <;> simp

theorem side_consts (sides rJ rI : List F) (row s : Nat) (S : Side) : sumList ((S.consts row s).map (ConstEntry.weight sides rJ rI)) = ConstEntry.weight sides rJ rI ⟨row, s, 0, S.const⟩ := by
  unfold Side.consts
  split
  · next h => rw [h]; show zero = mul _ (opBits 0 0 rJ); rw [opBits_zero, LawfulCommRing.mul_zero]
  · exact LawfulCommRing.add_zero _

/-- **The constants of the system are the copies' constants.** -/
theorem keySys_constSum (h : K.Ok) (he : ∀ e ∈ K.ents data, e.Ok K.W) (sides r : List F) :
    (keySys data K).constSum sides r = constOf (constEnts data K.consts K.n K.k K.N) sides r := by
  unfold WordSys.constSum WordSys.consts
  rw [placed_eq h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  show constOf ((List.range (2 ^ K.k)).flatMap fun c => (List.range (K.block data).rows.length).flatMap fun t =>
    (K.block data).rowConsts c (0 + (t + 2 ^ ceilLog2 K.N * c)) ((K.block data).rows.getD t {})) sides r = _
  rw [show (K.block data).rows.length = K.N by simp [Sections.block]]
  unfold constOf constEnts
  rw [sumList_flatMap, sumList_flatMap, sumList_range, sumList_range]
  refine sumTo_congr _ fun c hc => ?_
  rw [sumList_flatMap, sumList_flatMap, sumList_range, sumList_range]
  have l : ∀ i, i < K.N → sumList (((K.block data).rowConsts c (0 + (i + 2 ^ ceilLog2 K.N * c)) ((K.block data).rows.getD i {})).map (ConstEntry.weight sides (r.take 6) (r.drop 6))) =
      sumTo (fun σ => ConstEntry.weight sides (r.take 6) (r.drop 6) ⟨2 ^ K.n * c + i, σ, 0, constAt data K.consts i σ⟩) 3 := fun i hi => by
    rw [pos_eq h hc, row_getD hi]
    unfold Block.rowConsts
    rw [sumList_flatMap, sumList_range]
    refine sumTo_congr 3 fun σ hσ => ?_
    rw [row_side i σ hσ]
    have none' : (K.side data i σ).terms.flatMap ((K.block data).termConsts c (2 ^ K.n * c + i) σ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro t ht
      obtain ⟨e, hm, rfl⟩ := List.mem_map.1 ht
      have ok := he e (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨σ, List.mem_range.2 hσ, hm⟩⟩)
      unfold Block.termConsts
      simp only [ref_word ok.word]
    rw [none', List.append_nil, side_consts]; rfl
  rw [sumTo_congr _ l, sumTo_comm_local]
  refine sumTo_congr 3 fun σ _ => ?_
  rw [List.map_map, sumList_range]; rfl

/-! ## The points -/

/-- The challenges and points: `r` and `ρ` over the bits, `rI` and `ρW` over rows and words. -/
structure Challenges where
  γ : F
  γ2 : F
  scale : F
  r : Nat → F
  ρ : Nat → F
  rI : Nat → F
  ρW : Nat → F

/-- `eq(ρ_w, ·)` over one copy's words; the `m` variables above every copy's are bound to zero. -/
def wordTab (K : Sections) (P : Challenges) (m : Nat) (x : Nat) : F := mul (eqN (fun j => P.ρW (K.cv + K.k + j)) m 0) (eqN P.ρW K.cv x)

/-! ### The tables of `fWeights` -/

theorem eqN_congr {z z' : Nat → F} (x : Nat) : ∀ n, (∀ j, j < n → z j = z' j) → eqN z n x = eqN z' n x
  | 0, _ => rfl
  | n + 1, h => by simp only [eqN]; rw [eqN_congr x n fun j hj => h j (by omega), h n (by omega)]

/-- The coordinates `u 0 .. u (b - 1)`, then those of `v`. -/
def joinPt (b : Nat) (u v : Nat → F) (j : Nat) : F := if j < b then u j else v (j - b)

/-- **The tables that the row weights are read from.** With `a` low row variables and `b` low word variables of a copy (`lowR`, `lowW`): `eq` over
the high row variables, `eq` over the high word variables with the variables above every copy's bound to zero, and the
joint table over the low ones, the word's below the row's. -/
def tabs (K : Sections) (P : Challenges) (m : Nat) : Tab where
  a := lowR K.n
  b := lowW K.cv
  EH := eqN (fun j => P.rI (lowR K.n + j)) (K.n - lowR K.n)
  FH := fun x => mul (eqN (fun j => P.ρW (K.cv + K.k + j)) m 0) (eqN (fun j => P.ρW (lowW K.cv + j)) (K.cv - lowW K.cv) x)
  G := eqN (joinPt (lowW K.cv) P.ρW P.rI) (lowW K.cv + lowR K.n)

theorem lowR_le (n : Nat) : lowR n ≤ n := by unfold lowR; omega
theorem lowW_le (cv : Nat) : lowW cv ≤ cv := by unfold lowW; split <;> omega

/-- `eq` over `n` variables, at the low `a` and the others. -/
theorem eqN_parts (z : Nat → F) {a n : Nat} (h : a ≤ n) (x : Nat) : eqN z n x = mul (eqN z a (x % 2 ^ a)) (eqN (fun j => z (a + j)) (n - a) (x / 2 ^ a)) := by
  have s := eqN_split z a (Nat.mod_lt x (Nat.two_pow_pos a)) (x / 2 ^ a) (n - a)
  rwa [Nat.div_add_mod, Nat.add_sub_cancel' h] at s

/-- **A term's weight from the tables** is `eq(r_i, row) · eq(ρ_w, word)`. -/
theorem tabs_wt (K : Sections) (P : Challenges) (m : Nat) (e : Ent) : (tabs K P m).wt e = mul (eqN P.rI K.n e.row) (wordTab K P m e.word) := by
  have g : (tabs K P m).g e = mul (eqN P.ρW (lowW K.cv) (e.word % 2 ^ lowW K.cv)) (eqN P.rI (lowR K.n) (e.row % 2 ^ lowR K.n)) := by
    show eqN (joinPt (lowW K.cv) P.ρW P.rI) (lowW K.cv + lowR K.n) (2 ^ lowW K.cv * (e.row % 2 ^ lowR K.n) + e.word % 2 ^ lowW K.cv) = _
    rw [eqN_split _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    exact congr (congrArg mul (eqN_congr _ _ fun j hj => ite_eq_left hj))
      (eqN_congr _ _ fun j _ => (ite_eq_right (by omega)).trans (congrArg P.rI (Nat.add_sub_cancel_left ..)))
  unfold Tab.wt wordTab
  rw [g, eqN_parts P.rI (lowR_le K.n), eqN_parts P.ρW (lowW_le K.cv)]
  show mul (mul _ _) (mul (eqN _ _ _) (mul _ (eqN _ _ _))) = _
  haveI : Std.Associative (mul : F → F → F) := ⟨LawfulCommRing.mul_assoc⟩
  haveI : Std.Commutative (mul : F → F → F) := ⟨LawfulCommRing.mul_comm⟩
  simp only [tabs]
  ac_rfl

/-- The outer point, and the inner one. -/
def outerPt (K : Sections) (P : Challenges) : List F := pt P.r P.rI (K.n + K.k)
def innerPt (K : Sections) (P : Challenges) (m : Nat) : List F := pt P.ρ P.ρW (K.cv + K.k + m)

/-! ## The matrix -/

theorem pt_length (b z : Nat → F) (m : Nat) : (pt b z m).length = 6 + m := by simp [pt]

/-- **The weight is the constraint matrix at the two points**: the multilinear extension of `matrix`, which has the side's
factor where a term of the row takes a bit of its word to a bit of the row. -/
theorem weight_mle {P : Challenges} {m : Nat} (h : K.Ok) (he : ∀ e ∈ K.ents data, e.Ok K.W) (sides : List F) :
    (keySys data K).weight sides (outerPt K P) (innerPt K P m) =
      mle (fun y => mle (matrix (keySys data K).entries sides y) (innerPt K P m)) (outerPt K P) := by
  have b : ∀ e ∈ (keySys data K).entries, e.row < 2 ^ (K.n + K.k) ∧ e.word < 2 ^ (K.cv + K.k + m) := by
    rw [keySys_entries h he]
    intro e hm
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have hc := List.mem_range.1 hc
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hx
    have r1 : x.row < 2 ^ K.n := by rw [(rowEnts_mem hr).1]; exact Nat.lt_of_lt_of_le (List.mem_range.1 hi) h.rows.2
    have r2 : x.word < 2 ^ K.cv := Nat.lt_of_lt_of_le (he x hx).word h.words
    have fit : ∀ {a y : Nat}, y < 2 ^ a → 2 ^ a * c + y < 2 ^ (a + K.k) := fun {a y} hy => by
      have := Nat.mul_le_mul_left (2 ^ a) (show c + 1 ≤ 2 ^ K.k from hc)
      rw [Nat.pow_add]; rw [Nat.mul_add] at this; omega
    exact ⟨fit r1, Nat.lt_of_lt_of_le (fit r2) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact weightOf_eq_mle2 (two one) _ sides _ _ _ _ (pt_length _ _ _) (pt_length _ _ _) (fun e hm => (b e hm).1) fun e hm => (b e hm).2

end

#assert_std_axioms tabs_wt keySys_entries keySys_constSum weight_mle

end Dreggference.Evm.KeccakSlab.Run
