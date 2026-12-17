import Dsig.Sheetpan.Blocks
import Dsig.Sheetpan.WorkSound

/-!
# `Dsig.Sheetpan.BlocksSound`: what a table satisfying the blocks template holds

`rows_hold`: on every table whose word rows satisfy `Blocks.template` at
`Blocks.Reg.params r`, every row of every block holds on every instance of
the block in every application, read on the instance's slot of `2 ^ k`
words of its application's lane. The forms are evaluated as the program
rows of `Dsig.Sheetpan.WorkSound` are (`WorkSound.RowSat`), and the reading
of shift codes `ops` is arbitrary.
-/

namespace Dsig.Sheetpan.BlocksSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Blocks
open Dsig.Sheetpan.Work (hd len el)
open Dsig.Sheetpan.WorkSound (getD_left getD_right encode_hd encode_dir encode_el getD_flatMap sum_const
  formEval RowSat noRow word_mem mem_range mem_one)

set_option autoImplicit false

/-! ## The lists of `Reg.lists` -/

/-- Element `j` of the concatenation of the lists `f x`, at the position
    where list `i` starts plus `j`. -/
theorem flatMap_getD {α β : Type} (f : β → List α) (d : α) (db : β) :
    ∀ (xs : List β) (i j : Nat), i < xs.length → j < (f (xs.getD i db)).length →
      ((xs.take i).map fun x => (f x).length).sum + j < (xs.flatMap f).length ∧
      (xs.flatMap f).getD (((xs.take i).map fun x => (f x).length).sum + j) d = (f (xs.getD i db)).getD j d
  | [], _, _, h, _ => by simp at h
  | x :: xs, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
      List.length_append, List.getD_cons_zero]
    exact ⟨by omega, getD_left d hj⟩
  | x :: xs, i + 1, j, h, hj => by
    have ih := flatMap_getD f d db xs i j (by simpa using h) (by simpa using hj)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      List.getD_cons_succ]
    refine ⟨by omega, ?_⟩
    rw [Nat.add_assoc, getD_right d (by omega), Nat.add_sub_cancel_left]
    exact ih.2

theorem row_lists_length (x : Work.Row) : (Blocks.Row.lists x).length = 7 := by
  simp [Blocks.Row.lists, Work.Form.lists]

theorem row_lists_terms (x : Work.Row) (side : Nat) (hs : side < 3) :
    (Blocks.Row.lists x).getD (2 * side) [] = (x.side side).terms.map (·.1) ∧
    (Blocks.Row.lists x).getD (2 * side + 1) [] = (x.side side).terms.map (·.2) := by
  match side, hs with
  | 0, _ => simp [Blocks.Row.lists, Work.Row.side, Work.Form.lists]
  | 1, _ => simp [Blocks.Row.lists, Work.Row.side, Work.Form.lists]
  | 2, _ => simp [Blocks.Row.lists, Work.Row.side, Work.Form.lists]

theorem row_lists_const (x : Work.Row) (side : Nat) (hs : side < 3) :
    (Blocks.Row.lists x).getD 6 [] = [x.a.const, x.b.const, x.c.const] ∧
    [x.a.const, x.b.const, x.c.const].getD side 0 = (x.side side).const := by
  refine ⟨by simp [Blocks.Row.lists, Work.Form.lists], ?_⟩
  match side, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

section lists
variable (r : Reg)

theorem lists_length : r.lists.length = r.blocks.length + 7 * r.rows.length := by
  simp [Reg.lists, List.length_flatMap, row_lists_length, sum_const]

theorem lists_meta (i : Nat) (hi : i < r.blocks.length) : r.lists.getD i [] = r.meta i := by
  simp only [Reg.lists]
  rw [getD_left [] (by simpa using hi)]
  simp [List.getD, hi]

theorem lists_row (g t : Nat) (hg : g < r.rows.length) (ht : t < 7) :
    r.lists.getD (r.blocks.length + (7 * g + t)) [] = (Blocks.Row.lists (r.rows.getD g noRow)).getD t [] := by
  simp only [Reg.lists]
  rw [getD_right [] (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  exact getD_flatMap Blocks.Row.lists 7 row_lists_length [] noRow _ g t hg ht

/-- Row `j` of block `i` is row `first i + j` of all blocks' rows. -/
theorem rows_get (i j : Nat) (hi : i < r.blocks.length) (hj : j < (r.blocks.getD i Block.none).rows.length) :
    r.first i + j < r.rows.length ∧
    r.rows.getD (r.first i + j) noRow = (r.blocks.getD i Block.none).rows.getD j noRow :=
  flatMap_getD (fun b : Block => b.rows) noRow Block.none r.blocks i j hi hj

end lists

/-! ## Parameter expressions at `Reg.params` -/

section reads
variable (r : Reg) (env : List Nat)

theorem hd_eval (i : Nat) (h : i < 4) : (hd i).eval r.params env = r.header.getD i 0 := by
  simp only [hd, Ex.eval]
  exact encode_hd r.header r.lists i (by simp [Reg.header]; omega)

@[simp] theorem copies_eval : copies.eval r.params env = r.copies := hd_eval r env 0 (by decide)
@[simp] theorem wordVars_eval : wordVars.eval r.params env = r.wordVars := hd_eval r env 1 (by decide)
@[simp] theorem laneVars_eval : laneVars.eval r.params env = r.laneVars := hd_eval r env 2 (by decide)
@[simp] theorem blocks_eval : blocks.eval r.params env = r.blocks.length := hd_eval r env 3 (by decide)

theorem len_eval (i : Ex) (hi : i.eval r.params env < r.lists.length) :
    (len H i).eval r.params env = (r.lists.getD (i.eval r.params env) []).length := by
  have := (encode_dir r.header r.lists _ hi).2
  simp only [Reg.header, List.length_cons, List.length_nil] at this
  simp only [len, H, Ex.eval, Reg.params]
  exact this

theorem el_eval (i j : Ex) (hi : i.eval r.params env < r.lists.length)
    (hj : j.eval r.params env < (r.lists.getD (i.eval r.params env) []).length) :
    (el H i j).eval r.params env = (r.lists.getD (i.eval r.params env) []).getD (j.eval r.params env) 0 := by
  have := encode_el r.header r.lists _ _ hi hj
  simp only [Reg.header, List.length_cons, List.length_nil] at this
  simp only [el, H, Ex.eval, Reg.params]
  exact this

/-- Field `f` of the block a variable names. -/
theorem field_eval (n i f : Nat) (hn : env.getD n 0 = i) (hi : i < r.blocks.length) (hf : f < 5) :
    (field (.var n) f).eval r.params env = (r.meta i).getD f 0 := by
  have hl : i < r.lists.length := by rw [lists_length]; omega
  simp only [field]
  rw [el_eval r env _ _ (by simp only [Ex.eval, hn]; exact hl)
    (by simp only [Ex.eval, hn]; rw [lists_meta r i hi]; simp [Reg.meta]; omega)]
  simp only [Ex.eval, hn, lists_meta r i hi]

end reads

/-! ## One row of one block -/

section row
variable (r : Reg) (i c j : Nat) (hi : i < r.blocks.length)
  (hj : j < (r.blocks.getD i Block.none).rows.length)
include hi hj

omit hj in
/-- The first list of row `j` of block `i`, in the environment of its terms
    (`n = 3`) or of its row (`n = 2`). -/
theorem rowList_eval (env : List Nat) (n m : Nat) (hn : env.getD n 0 = i) (hm : env.getD m 0 = j) :
    (rowList (.var n) (.var m)).eval r.params env = r.blocks.length + 7 * (r.first i + j) := by
  simp only [rowList, eval_add, eval_mul, eval_ofNat, blocks_eval, field_eval r env n i 4 hn hi (by decide)]
  simp only [Ex.eval, hm]
  simp [Reg.meta]

theorem form_terms (side : Nat) (hs : side < 3) :
    ((form side).inst r.params [j, c, i]).terms =
      (((r.blocks.getD i Block.none).rows.getD j noRow).side side).terms.map
        fun t => ({ word := t.1, op := t.2 } : WTerm) := by
  obtain ⟨hg, hrow⟩ := rows_get r i j hi hj
  have hl : r.blocks.length + 7 * (r.first i + j) + 2 * side < r.lists.length := by
    rw [lists_length]; omega
  have hl1 : r.blocks.length + 7 * (r.first i + j) + 2 * side + 1 < r.lists.length := by
    rw [lists_length]; omega
  have rw0 : r.lists.getD (r.blocks.length + 7 * (r.first i + j) + 2 * side) [] =
      (((r.blocks.getD i Block.none).rows.getD j noRow).side side).terms.map (·.1) := by
    rw [Nat.add_assoc, lists_row r _ (2 * side) hg (by omega), hrow]
    exact (row_lists_terms _ side hs).1
  have rw1 : r.lists.getD (r.blocks.length + 7 * (r.first i + j) + 2 * side + 1) [] =
      (((r.blocks.getD i Block.none).rows.getD j noRow).side side).terms.map (·.2) := by
    rw [Nat.add_assoc, Nat.add_assoc, lists_row r _ (2 * side + 1) hg (by omega), hrow]
    exact (row_lists_terms _ side hs).2
  have e0 : (rowList (.var 2) (.var 0) + .lit (2 * side)).eval r.params [j, c, i] =
      r.blocks.length + 7 * (r.first i + j) + 2 * side := by
    rw [eval_add, rowList_eval r i j hi _ 2 0 rfl rfl]; rfl
  simp only [form, TWLin.inst]
  rw [eval_range_one, len_eval r _ _ (by rw [e0]; exact hl), e0, rw0, List.length_map]
  generalize hF : ((r.blocks.getD i Block.none).rows.getD j noRow).side side = F at rw0 rw1 ⊢
  rw [← WorkSound.map_range_getD (fun t : Nat × Nat => ({ word := t.1, op := t.2 } : WTerm)) (0, 0)]
  apply List.map_congr_left
  intro t ht
  have ht' : t < F.terms.length := by simpa using ht
  have e1 : (rowList (.var 3) (.var 1) + .lit (2 * side)).eval r.params [t, j, c, i] =
      r.blocks.length + 7 * (r.first i + j) + 2 * side := by
    rw [eval_add, rowList_eval r i j hi _ 3 1 rfl rfl]; rfl
  have e2 : (rowList (.var 3) (.var 1) + .lit (2 * side + 1)).eval r.params [t, j, c, i] =
      r.blocks.length + 7 * (r.first i + j) + 2 * side + 1 := by
    rw [eval_add, rowList_eval r i j hi _ 3 1 rfl rfl]; simp only [Ex.eval]; omega
  have ev : (Ex.var 0).eval r.params [t, j, c, i] = t := rfl
  simp only [TWTerm.inst, TLane.inst]
  rw [el_eval r _ _ _ (by rw [e1]; exact hl) (by rw [e1, rw0, ev]; simpa using ht'),
    el_eval r _ _ _ (by rw [e2]; exact hl1) (by rw [e2, rw1, ev]; simpa using ht')]
  simp only [e1, e2, rw0, rw1, ev]
  simp [List.getD, List.getElem?_eq_getElem ht']

theorem form_const (side : Nat) (hs : side < 3) :
    ((form side).inst r.params [j, c, i]).const =
      (((r.blocks.getD i Block.none).rows.getD j noRow).side side).const := by
  obtain ⟨hg, hrow⟩ := rows_get r i j hi hj
  have hl : r.blocks.length + 7 * (r.first i + j) + 6 < r.lists.length := by
    rw [lists_length]; omega
  have rw6 : r.lists.getD (r.blocks.length + 7 * (r.first i + j) + 6) [] =
      [((r.blocks.getD i Block.none).rows.getD j noRow).a.const,
        ((r.blocks.getD i Block.none).rows.getD j noRow).b.const,
        ((r.blocks.getD i Block.none).rows.getD j noRow).c.const] := by
    rw [Nat.add_assoc, lists_row r _ 6 hg (by omega), hrow]
    exact (row_lists_const _ side hs).1
  have e6 : (rowList (.var 2) (.var 0) + 6).eval r.params [j, c, i] =
      r.blocks.length + 7 * (r.first i + j) + 6 := by
    rw [eval_add, rowList_eval r i j hi _ 2 0 rfl rfl]; rfl
  simp only [form, TWLin.inst]
  rw [el_eval r _ _ _ (by rw [e6]; exact hl) (by rw [e6, rw6]; simp [Ex.eval]; omega), e6, rw6]
  exact (row_lists_const _ side hs).2

theorem form_eval (ops : Nat → UInt64 → UInt64) (kv : Nat) (w : Seg) (l side : Nat) (hs : side < 3) :
    ((form side).inst r.params [j, c, i]).eval ops kv w l =
      formEval ops (WorkSound.lane kv w l) (((r.blocks.getD i Block.none).rows.getD j noRow).side side) := by
  simp only [WLin.eval, formEval, form_terms r i c j hi hj side hs, form_const r i c j hi hj side hs,
    List.foldl_map, WorkSound.lane, LaneRef.resolve]

end row

/-! ## Every block row on every instance -/

theorem lane_word (c wv kv s j : Nat) (hk : kv ≤ wv) :
    (c * 2 ^ (wv - kv) + s) * 2 ^ kv + j = c * 2 ^ wv + s * 2 ^ kv + j := by
  have : 2 ^ (wv - kv) * 2 ^ kv = 2 ^ wv := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [Nat.add_mul, Nat.mul_assoc, this]

/-- **Block rows.** On a table satisfying the word rows of `Blocks.template`
    at `r.params`, for every block `b`, every application `c < copies`,
    every instance `i < b.count` and every row of `b`, the row holds on the
    `2 ^ b.k` words from word `c * 2 ^ wordVars + (b.slot + i) * 2 ^ b.k` of
    the work segment. Who discharges `hk`: the registration
    (`work.rs` refuses a block wider than an application). -/
theorem rows_hold (r : Reg) (hk : ∀ b ∈ r.blocks, b.k ≤ r.wordVars) (ops : Nat → UInt64 → UInt64)
    (seg : Nat → Seg) (hW : (template.piece r.params).WordsHold ops seg) :
    ∀ b ∈ r.blocks, ∀ c, c < r.copies → ∀ i, i < b.count → ∀ x ∈ b.rows,
      RowSat ops (fun j => seg 0 (c * 2 ^ r.wordVars + (b.slot + i) * 2 ^ b.k + j)) x := by
  intro b hb c hc i hi x hx
  obtain ⟨bi, hbi, hbe⟩ := List.getElem_of_mem hb
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hx
  have hkb := hk b hb
  have hget : r.blocks.getD bi Block.none = b := by simp [List.getD, hbi, hbe]
  have hrowget : (r.blocks.getD bi Block.none).rows.getD j noRow = x := by
    rw [hget]; simp [List.getD, hj, hje]
  have hj' : j < (r.blocks.getD bi Block.none).rows.length := by rw [hget]; exact hj
  have fe (n f : Nat) (env : List Nat) (hn : env.getD n 0 = bi) (hf : f < 5) :=
    field_eval r env n bi f hn hbi hf
  have hmem : region.inst r.params [c, bi] ∈ (template.piece r.params).words := by
    apply word_mem
    exact mem_range _ _ _ _ _ bi (by simpa using hbi)
      (mem_range _ _ _ _ _ c (by simpa using hc) (mem_one TItem.inst r.params [c, bi] (.word region)))
  have hrm : TWRow.inst r.params [j, c, bi] row ∈ (region.inst r.params [c, bi]).rows := by
    simp only [region, TWRegion.inst]
    refine mem_range _ _ _ _ _ j ?_ (mem_one _ _ _ _)
    simp only [rowCount, fe 1 3 [c, bi] rfl (by decide), Reg.meta, hget]
    simpa using hj
  have h := hW _ hmem _ hrm
  have ek : (k (.var 1)).eval r.params [c, bi] = b.k := by
    simp only [k, fe 1 1 [c, bi] rfl (by decide), Reg.meta, hget]; rfl
  have ek2 : (k (.var 2)).eval r.params [j, c, bi] = b.k := by
    simp only [k, fe 2 1 [j, c, bi] rfl (by decide), Reg.meta, hget]; rfl
  have es : (slot (.var 2)).eval r.params [j, c, bi] = b.slot := by
    simp only [slot, fe 2 0 [j, c, bi] rfl (by decide), Reg.meta, hget]; rfl
  have ec : (count (.var 2)).eval r.params [j, c, bi] = b.count := by
    simp only [count, fe 2 2 [j, c, bi] rfl (by decide), Reg.meta, hget]; rfl
  simp only [region, TWRegion.inst, ek] at h
  have hl := h (c * 2 ^ (r.wordVars - b.k) + b.slot + i)
    (by simp [row, TWRow.inst, Ex.eval, ek2, es])
    (by simp [row, TWRow.inst, Ex.eval, ek2, es, ec]; omega)
  simp only [row, TWRow.inst, WRow.crossVal, Option.map, UInt64.xor_zero] at hl
  rw [form_eval r bi c j hbi hj' ops _ _ _ 0 (by decide), form_eval r bi c j hbi hj' ops _ _ _ 1 (by decide),
    form_eval r bi c j hbi hj' ops _ _ _ 2 (by decide), hrowget] at hl
  have hw : WorkSound.lane b.k (seg (Ex.eval r.params [c, bi] 0)) (c * 2 ^ (r.wordVars - b.k) + b.slot + i) =
      fun j => seg 0 (c * 2 ^ r.wordVars + (b.slot + i) * 2 ^ b.k + j) := by
    funext x
    simp only [WorkSound.lane, eval_ofNat, Nat.add_assoc]
    rw [lane_word c r.wordVars b.k (b.slot + i) x hkb, Nat.add_assoc]
  rw [hw] at hl
  exact hl

end Dsig.Sheetpan.BlocksSound

#assert_std_axioms Dsig.Sheetpan.BlocksSound.rows_hold
