-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Program
import SolanaLift.Asm.Machine

/-!
# The products of the program in the file

`build_is`: what `build` writes is the program `codes`, and in a machine that has its read-only data the tables are those that a product needs. `product_is`: the function of the product in it leaves the
product in `GF(2^192)`.
-/

namespace SolanaLift.Crank
open Trjitt Trjitt.Sbpf SolanaLift.Asm Dsig.BinField Dsig.Piop

set_option autoImplicit false

theorem at_fn {i : Nat} {f : Fn} (h : functions[i]? = some f) : codes[i]? = some (f.code i) := by
  unfold codes; rw [List.getElem?_mapIdx, h]; rfl

/-- The functions of the check are after the entry and those of the vault. -/
theorem at_part {j : Nat} {x : Nat × Fn} (h : parts[j]? = some x) : functions[fCook + j]? = some x.2 := by
  have n : ((main :: before).map Fn.stm).length = fCook := rfl
  have l : j < (parts.map (·.2)).length := by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 h).1
  unfold functions
  rw [List.append_assoc, List.getElem?_append_right (by omega), n, Nat.add_sub_cancel_left, List.getElem?_append_left l, List.getElem?_map, h]; rfl

theorem at_cook : codes[fCook]? = some Tower.cook := at_fn (f := .asm cookF) (at_part (j := 0) rfl)
theorem at_mul : codes[fMul]? = some Tower.mul := at_fn (f := .asm mulF) (at_part (j := 1) rfl)
theorem at_prod : codes[fProd]? = some (Tower.prod fCook fMul) := at_fn (f := .asm prodF) (at_part (j := 2) rfl)

/-- The bytes of the first of three. -/
theorem first_of (x y z : ByteArray) {a : Nat} (h : a < x.size) : (x ++ y ++ z).get! a = x.get! a := by
  have e : (x ++ y ++ z).data = x.data ++ (y.data ++ z.data) := by simp only [ByteArray.data_append, Array.append_assoc]
  have s : a < x.data.size := h
  show (x ++ y ++ z).data[a]! = x.data[a]!
  rw [e, Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left s]

/-- What `assemble` read back. -/
theorem assembled {fs : List Code} {ro : ByteArray} {out : Assembled} (h : assemble fs ro = .ok out) : out.prog.insns = (text fs).toArray ∧ out.image.rodata.data = ro.data := by
  unfold assemble at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hc
        injection h with h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1.1.1.1, hc.2⟩
      · cases h

/-- Tables that pass the test, with anything after them, are those that a product needs. -/
theorem tables_ok {x y z : ByteArray} (tc : Tower.tablesCheck x = true) {g : GuestMem} (F : Flat g) (e : g.rodata.data = x ++ y ++ z) : Tower.TablesOk (memOf g).byte := by
  have sz : x.size = 401376 := by
    have := tc
    simp only [Tower.tablesCheck, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1.1.1.1
  refine Tower.tablesCheck_sound tc fun a ha => ?_
  rw [Tower.memOf_ro F a (by rw [e]; simp only [ByteArray.size_append]; omega), e, first_of x y z (by omega)]

/-- **What is written.** The file's text is that of the functions, and in a machine that has its read-only data the tables are those that a product needs. -/
theorem build_is {out : Assembled} (h : build = .ok out) :
    out.prog.insns = (text codes).toArray ∧ out.image.rodata.data = tables.data ∧ ∀ g : GuestMem, Flat g → g.rodata.data = tables → Tower.TablesOk (memOf g).byte := by
  unfold build at h
  split at h
  · rename_i t
    have tc : Tower.tablesCheck Tower.tables = true := by
      unfold tested at t
      exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1).1
    exact ⟨(assembled h).1, (assembled h).2, fun g F e => tables_ok tc F e⟩
  · cases h

/-- **A product of the check**: the function `fProd` of the program leaves at `r3` the product in `GF(2^192)` of the values at `r1` and `r2`, in at most 787 units, and changes only its frames and those three
words. -/
theorem product_is (d : Nat) (s : St) (P : Tower.ProdPre s) : ∃ c n t, codes[fProd]? = some c ∧ Exec codes (d + 1) c s n t ∧ n ≤ 787 ∧
    val3 (get64 t.mem.byte (s.reg r3)) (get64 t.mem.byte (s.reg r3 + 8)) (get64 t.mem.byte (s.reg r3 + 16)) =
      CommRingOps.mul (val3 (get64 s.mem.byte (s.reg r1)) (get64 s.mem.byte (s.reg r1 + 8)) (get64 s.mem.byte (s.reg r1 + 16)))
        (val3 (get64 s.mem.byte (s.reg r2)) (get64 s.mem.byte (s.reg r2 + 8)) (get64 s.mem.byte (s.reg r2 + 16))) ∧
    ∀ x, ¬ (x - (s.reg fp - 160) < 160) → ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - s.reg r3 < 24) → t.mem.byte x = s.mem.byte x := by
  obtain ⟨n, t, X, b, v, -, -, k, -⟩ := Tower.prod_exec codes d fCook fMul at_cook at_mul s P
  exact ⟨_, n, t, at_prod, X, b, v, k⟩

#assert_std_axioms build_is product_is

end SolanaLift.Crank
