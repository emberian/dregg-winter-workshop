import Dsig.Compiler.RegionDescriptor.Compile

/-! # `Dsig.Compiler.RegionDescriptor.WordFixed` — the columns of `r` the row index fixes

Table `r` of the word descriptor commits sixteen bit columns `b0..b15` and their byte `and` `an`
(`rDataCols`). In the honest witness they are functions of the row index alone (`rCell`): `b_k`
is bit `k` of the row and `an` is the `and` of its low and high bytes. `rFixedColumns` lists them
with those functions, so a witness file can leave them out and a loader can rebuild them from the
row index.

* `rFixedColumns_bit`, `rFixedColumns_an`: the functions are bit `k` of the row and the `and` of
  its two bytes;
* `regionWitnessColumns_fixed`: in `regionWitnessColumns r ins` the first column of `r` named
  after a fixed column is that column's function on `List.range 65536`;
* `regionWitness_fixed`: the honest witness holds those values on every row of `r`, and `0` past
  its last row.

The gates of `r` force only that each row holds sixteen bits and the `and` of their two bytes
(`rRow_and`); nothing ties the bits to the row index `v`, so these columns are fixed by the honest
witness, not by `Sat`. A loader that rebuilds them builds the honest witness's columns; that is
the property it needs (the prover's columns are its own choice, and soundness quantifies over
every satisfying assignment). -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The columns of `r` that the honest witness fills from the row index alone, each with its value
on row `j`. -/
def rFixedColumns : List (String × (Nat → Nat)) :=
  rDataCols.map fun col => (col, fun j => rCell j col)

theorem rFixedColumns_names : rFixedColumns.map (·.1) = rDataCols := by
  simp [rFixedColumns, Function.comp_def]

/-- `b_k` is bit `k` of the row. -/
theorem rFixedColumns_bit (k : Nat) (hk : k < 16) :
    rFixedColumns.lookup ("b" ++ toString k) = some (fun j => j / 2 ^ k % 2) := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, h => omega

/-- `an` is the `and` of the row's low and high bytes. -/
theorem rFixedColumns_an : rFixedColumns.lookup "an" = some (fun j => j % 256 &&& j / 256) := rfl

theorem lookup_map_pair (g : String → Nat → Nat) (col : String) :
    ∀ l : List String, (l.map fun c => (c, g c)).lookup col = if col ∈ l then some (g col) else none
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases hx : col = x
    · subst hx; simp
    · rw [show (col == x) = false from beq_eq_false_iff_ne.mpr hx, lookup_map_pair g col xs]
      simp [hx]

theorem rFixedColumns_lookup (col : String) :
    rFixedColumns.lookup col = if col ∈ rDataCols then some (fun j => rCell j col) else none :=
  lookup_map_pair (fun c j => rCell j c) col rDataCols

/-- No column other than `b0..b15` and `an` is fixed. -/
theorem rFixedColumns_lookup_none (col : String) (h : col ∉ rDataCols) :
    rFixedColumns.lookup col = none := by
  rw [rFixedColumns_lookup]; simp only [h, ↓reduceIte]

theorem rFixedColumns_lookup_some {col : String} {f : Nat → Nat}
    (h : rFixedColumns.lookup col = some f) : col ∈ rDataCols ∧ f = fun j => rCell j col := by
  rw [rFixedColumns_lookup] at h
  by_cases hc : col ∈ rDataCols
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hc, h.symm⟩
  · simp only [hc, ↓reduceIte] at h; cases h

theorem rCol_eq (col : String) : rCol col = (List.range 65536).map fun j => rCell j col := by
  unfold rCol; rfl

/-- The first column of `r` named `col` in a word witness's column list, for a data column `col`
of `r`, is `rCol col`. -/
theorem wColumnsOf_find_r (c : WCircuit) (cells : Nat → String → Nat) {col : String}
    (hcol : col ∈ rDataCols) :
    (wColumnsOf c cells).find? (fun e => e.1 == "r" && e.2.1 == col) = some ("r", col, rCol col) := by
  unfold wColumnsOf
  rw [List.find?_append, List.find?_append, List.find?_append, List.find?_map, List.find?_map]
  have h1 : wDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
      fun col => ("w", col, cellCol c cells col)) = none := by
    rw [List.find?_eq_none]
    intro x _
    simp
  have h2 : rDataCols.find? ((fun e : String × String × List Nat => e.1 == "r" && e.2.1 == col) ∘
      fun col => ("r", col, rCol col)) = some col := by
    rw [← find?_beq_self hcol]
    congr 1
  rw [h1, h2]
  rfl

/-- In the honest witness's column list, the first column of `r` named after a fixed column is
that column's function on the rows `0..65535`. -/
theorem regionWitnessColumns_fixed {a b : Nat} (r : Region a b) (ins : Fin a → Nat) :
    ∀ p ∈ rFixedColumns, (regionWitnessColumns r ins).find? (fun e => e.1 == "r" && e.2.1 == p.1) =
      some ("r", p.1, (List.range 65536).map p.2) := by
  intro p hp
  obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hp
  rw [← rCol_eq]
  exact wColumnsOf_find_r _ _ hcol

/-- The honest witness holds each fixed column's function on every row of `r`, and `0` past it. -/
theorem regionWitness_fixed {a b : Nat} (r : Region a b) (ins : Fin a → Nat) {col : String}
    {f : Nat → Nat} (h : rFixedColumns.lookup col = some f) (j : Nat) :
    regionWitness r ins "r" col j = Fp61.ofNat (if j < 65536 then f j else 0) := by
  obtain ⟨hcol, rfl⟩ := rFixedColumns_lookup_some h
  show witnessOfCols (wColumnsOf _ _) "r" col j = _
  unfold witnessOfCols
  rw [wColumnsOf_find_r _ _ hcol]
  show Fp61.ofNat ((rCol col).getD j 0) = _
  congr 1
  by_cases hj : j < 65536
  · rw [rCol_getD col j hj]
    simp only [hj, ↓reduceIte]
  · have hlen : (rCol col).length = 65536 := by rw [rCol_eq, List.length_map, List.length_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp only [hj, ↓reduceIte, Option.getD_none]

/-- Bit `k` of row `j` in the honest witness. -/
theorem regionWitness_bit {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (k : Nat) (hk : k < 16)
    (j : Nat) (hj : j < 65536) :
    regionWitness r ins "r" ("b" ++ toString k) j = Fp61.ofNat (j / 2 ^ k % 2) := by
  rw [regionWitness_fixed r ins (rFixedColumns_bit k hk) j]; simp only [hj, ↓reduceIte]

/-- The `and` of the two bytes of row `j` in the honest witness. -/
theorem regionWitness_an {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (j : Nat) (hj : j < 65536) :
    regionWitness r ins "r" "an" j = Fp61.ofNat (j % 256 &&& j / 256) := by
  rw [regionWitness_fixed r ins rFixedColumns_an j]; simp only [hj, ↓reduceIte]

end Dsig.Compiler.RegionDescriptor
