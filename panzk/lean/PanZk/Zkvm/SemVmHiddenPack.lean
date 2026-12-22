-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenHonestTable

/-! The logical placement in dsig-slab's Layout::tiled_parts. After validation,
Layout::build runs pack on segment widths. Its second pack, on covers of
live parts, determines the compressed commitment, not the addresses of W.
Work in words (all bit widths have the common low six variables). -/

namespace PanZk.Zkvm.HiddenPack

open Dsig.Piop.PointerLink
open HiddenHonestTable HiddenLayoutWf

set_option autoImplicit false

/-- Widths are word logarithms. The table has at least 13 bit variables.
The one-bit floor in entryVarsOf is subsumed by the seven-word-bit floor. -/
def nv (ws : List Nat) := 6 + max 7 (entryVarsOf ws)

/-- Stable descending size sort and aligned prefix sums, shared with
the pointer target placement. -/
def pack (ws : List Nat) := placeAlong ws (rustOrder ws) 0

def offset (ws : List Nat) (k : Nat) : Nat :=
  ((pack ws).find? fun p => p.1 == k).getD (0,0) |>.2

theorem pack_mem (ws : List Nat) (k : Nat) (hk : k < ws.length) : (k, offset ws k) ∈ pack ws := by
  have aux : ∀ ks : List Nat, ∀ n, k ∈ ks → ∃ x, (k,x) ∈ placeAlong ws ks n := by
    intro ks
    induction ks with
    | nil => simp
    | cons j js ih =>
      intro n hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨n, List.mem_cons_self⟩
      obtain ⟨x,hx⟩ := ih (n + 2 ^ ws.getD j 0) hm
      exact ⟨x, List.mem_cons_of_mem _ hx⟩
  obtain ⟨x,hx⟩ := aux _ 0 ((rust_order_mem ws k).mpr hk)
  unfold offset
  cases he : (pack ws).find? (fun p => p.1 == k) with
  | none => exact absurd (by simp : (k,x).1 == k) (List.find?_eq_none.mp he _ hx)
  | some p =>
    have v := List.find?_some he
    have eq : p.1 = k := beq_iff_eq.mp v
    change (k, p.2) ∈ pack ws
    rw [← eq]
    exact List.mem_of_find?_eq_some he

/-- The selector is the high part of the aligned starting word. -/
def sel (ws : List Nat) (k : Nat) := offset ws k / 2 ^ ws.getD k 0

def interval (n s w : Nat) : Nat × Nat :=
  (2 ^ w * (s % 2 ^ (n - (6 + w))), 2 ^ w)

def Separate (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

theorem decode (ws : List Nat) (k : Nat) (hk : k < ws.length) :
    interval (nv ws) (sel ws k) (ws.getD k 0) = (offset ws k, 2 ^ ws.getD k 0) ∧
    offset ws k + 2 ^ ws.getD k 0 ≤ 2 ^ (nv ws - 6) := by
  have h := pack_mem ws k hk
  have ha := (rust_placement_sound ws).1 _ _ h
  have hb := (rust_placement_sound ws).2.2 _ _ h
  have hw := le_entryVarsOf ws k hk
  have fit : offset ws k + 2 ^ ws.getD k 0 ≤ 2 ^ (nv ws - 6) :=
    Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (by unfold nv; omega))
  have hs : sel ws k < 2 ^ (nv ws - (6 + ws.getD k 0)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show nv ws - (6 + ws.getD k 0) + ws.getD k 0 = nv ws - 6 by unfold nv; omega]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) fit
  exact ⟨Prod.ext (by simp only [interval, Nat.mod_eq_of_lt hs]; exact Nat.mul_div_cancel' ha) rfl, fit⟩

variable {K : Type} [DecidableEq K]

abbrev Specs (K : Type) := List (K × Nat)

def widths (l : Specs K) (extra : List Nat) := l.map Prod.snd ++ extra
def selector (l : Specs K) (extra : List Nat) (key : K) :=
  sel (widths l extra) ((l.map Prod.fst).idxOf key)

def footprint (n : Nat) (s : K → Nat) (p : K × Nat) := interval n (s p.1) p.2

def Distinct (l : Specs K) : Prop := l.Pairwise (fun a b => a.1 ≠ b.1)

/-- Restoring input order and naming segments by key preserves disjointness.
Extra widths are later segments (for example the integer multiplier). -/
theorem pack_apart (l : Specs K) (extra : List Nat) (h : Distinct l) :
    (l.map (footprint (nv (widths l extra)) (selector l extra))).Pairwise Separate := by
  have hn : (l.map Prod.fst).Nodup := List.pairwise_map.mpr h
  let ws := widths l extra
  have valid (i : Nat) (hi : i < l.length) : i < ws.length := by simp [ws, widths]; omega
  have read (i : Nat) (hi : i < l.length) :
      footprint (nv ws) (selector l extra) l[i] = (offset ws i, 2 ^ ws.getD i 0) := by
    have hidx := hn.idxOf_getElem i (by simpa using hi)
    rw [List.getElem_map] at hidx
    have hv : ws.getD i 0 = l[i].2 := by
      simp [List.getD_eq_getElem?_getD, ws, widths, List.getElem?_append_left, hi]
    unfold footprint selector
    rw [hidx, ← hv]
    exact (decode ws i (valid i hi)).1
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [read i hi, read j hj]
  exact (rust_placement_sound ws).2.1 i _ j _ (pack_mem _ _ (valid i hi)) (pack_mem _ _ (valid j hj)) (Nat.ne_of_lt hij)

/-- Two consecutive 128-word segments need fourteen bit variables. Reducing
the table by one bit truncates the high selector and aliases the first word. -/
#tooth tooth_short_table :
    interval 14 0 7 ≠ interval 14 1 7 ∧ ¬ Separate (interval 13 0 7) (interval 13 1 7) := by
  simp [interval, Separate]

#assert_std_axioms pack_mem decode pack_apart tooth_short_table

end PanZk.Zkvm.HiddenPack
