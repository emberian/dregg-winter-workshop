import Dsig.Ir.IntReflect
import Dsig.Ir.LogUpBridge

/-! # Row facts for any table

Integer readings of preprocessed columns, bit columns, packed bit groups, and index-addressed
LogUp pulls (`pull_idx`: a selected source row reading `(addr, vals)` from `(i, tvals)` of a
target table sees exactly the target row `addr`).
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

section
variable {d : CanonicalDescriptor} {pub wit : TableAssignment}

theorem p61_big : (2 ^ 40 : Nat) < p61 := by decide

theorem getD_map_range_list (T : Nat) (f : Nat → Nat) (r : Nat) (hr : r < T) :
    ((List.range T).map f)[r]?.getD 0 = f r := by
  simp [hr]

theorem rowZ_pre {t : EmitTable} {c : String} {T : Nat} {f : Nat → Nat}
    (h : t.columns.find? (fun x => x.name == c) = some (.preprocessedValues c ((List.range T).map f)))
    (r : Nat) (hr : r < T) (hv : f r < p61) :
    rowZ (d := d) pub wit t r c = (f r : Int) := by
  simp only [rowZ, evalEmitColAt, h, getD_map_range_list T f r hr, Fp61.ofNat, Nat.mod_eq_of_lt hv]

theorem rowZ_idx {t : EmitTable} {c : String}
    (h : t.columns.find? (fun x => x.name == c) = some (.preprocessedIndex c)) (r : Nat) (hr : r < p61) :
    rowZ (d := d) pub wit t r c = (r : Int) := by
  simp only [rowZ, evalEmitColAt, h, Fp61.ofNat, Nat.mod_eq_of_lt hr]

theorem act_of_pre {t : EmitTable} {c : String} {T : Nat} {f : Nat → Nat}
    (h : t.columns.find? (fun x => x.name == c) = some (.preprocessedValues c ((List.range T).map f)))
    (r : Nat) (hr : r < T) (h1 : f r = 1) :
    evalEmitExpr (evalEmitColAt (d := d) pub wit t r) (.col c) = Fp61.ofNat 1 := by
  simp only [evalEmitExpr, evalEmitColAt, h, getD_map_range_list T f r hr, h1]

/-- A selected source row of an index-addressed one-source pull sees the target row its address
    names. -/
theorem pull_idx {p : EmitLogUpPull} {src tgt : EmitTable}
    (hS : d.tables.find? (fun t => t.name == p.source) = some src)
    (hT : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hSrcLt : (1 <<< src.logRows) < p61) (hTgtLt : (1 <<< tgt.logRows) < p61)
    (hsat : logupPullSat d pub wit p = true)
    (hiT : tgt.columns.find? (fun x => x.name == "i") = some (.preprocessedIndex "i"))
    {addr : EmitExpr} {vals tvals : List EmitExpr}
    (hsrcT : p.sourceTuple = addr :: vals) (htgtT : p.targetTuple = .col "i" :: tvals)
    (r : Nat) (hr : r < 1 <<< src.logRows)
    (hAct : evalEmitExpr (evalEmitColAt (d := d) pub wit src r) p.selector = Fp61.ofNat 1)
    {a : Nat} (ha : evalZ (rowZ (d := d) pub wit src r) addr = (a : Int))
    (haLt : a < 1 <<< tgt.logRows) (hOne : p.extraSources = [] := by rfl) :
    tvals.map (fun e => ofInt (evalZ (rowZ (d := d) pub wit tgt a) e)) =
      vals.map (fun e => ofInt (evalZ (rowZ (d := d) pub wit src r) e)) := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row hS hT hSrcLt hsat r hr hAct hOne
  rw [evalEmitTuple_row, evalEmitTuple_row, hsrcT, htgtT] at htup
  simp only [List.map_cons, List.cons.injEq] at htup
  obtain ⟨h1, h2⟩ := htup
  rw [ofInt_eq_iff, ha] at h1
  simp only [evalZ] at h1
  rw [rowZ_idx hiT j (Nat.lt_trans hj hTgtLt)] at h1
  have hp := p61_cast
  have hja : j = a := by
    have := Nat.lt_trans hj hTgtLt
    have := Nat.lt_trans haLt hTgtLt
    rw [hp] at h1; unfold p61 at *; omega
  subst hja
  exact h2

/-- A booleanity gate of the descriptor makes its column a bit on every row. -/
theorem bit_col {t : EmitTable} {n c : String} (hsat : Sat d pub wit)
    (hg : mkBoolGate n t.name c ∈ d.polyGates)
    (hfind : d.tables.find? (fun x => x.name == t.name) = some t) (r : Nat) (hr : r < 1 <<< t.logRows) :
    rowZ (d := d) pub wit t r c = 0 ∨ rowZ (d := d) pub wit t r c = 1 :=
  bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _)
    (polyGate_rowZ (g := mkBoolGate n t.name c) hfind (hsat.1 _ hg) r hr)

/-- Two canonical representatives congruent mod `p61` are equal. -/
theorem rowZ_eq_of_ofInt {t t' : EmitTable} {r r' : Nat} {c c' : String}
    (h : rowZ (d := d) pub wit t r c % (p61 : Int) = rowZ (d := d) pub wit t' r' c' % (p61 : Int)) :
    rowZ (d := d) pub wit t r c = rowZ (d := d) pub wit t' r' c' := by
  have := rowZ_nonneg (d := d) pub wit t r c
  have := rowZ_lt (d := d) pub wit t r c
  have := rowZ_nonneg (d := d) pub wit t' r' c'
  have := rowZ_lt (d := d) pub wit t' r' c'
  exact eq_of_emod_eq h (by omega) (by omega)

/-- A canonical representative congruent to a small natural number is that number. -/
theorem rowZ_eq_nat {t : EmitTable} {r : Nat} {c : String} {n : Nat} (hn : n < 2 ^ 59)
    (h : rowZ (d := d) pub wit t r c % (p61 : Int) = (n : Int) % (p61 : Int)) :
    rowZ (d := d) pub wit t r c = n := by
  have := rowZ_nonneg (d := d) pub wit t r c
  have := rowZ_lt (d := d) pub wit t r c
  exact eq_of_emod_eq h (by omega) (by omega)

/-- Residues of two integers in `(-2^59, 2^59)` agree only if they are equal. -/
theorem int_eq_of_ofInt {a b : Int} (h : ofInt a = ofInt b) (ha : -2 ^ 59 < a ∧ a < 2 ^ 59)
    (hb : -2 ^ 59 < b ∧ b < 2 ^ 59) : a = b := by
  rw [ofInt_eq_iff] at h
  exact eq_of_emod_eq h (by omega) (by omega)

/-- A gate congruent to `0` with a small integer value is `0`. -/
theorem gate_zero {a : Int} (h : a % (p61 : Int) = 0) (ha : -2 ^ 59 < a ∧ a < 2 ^ 59) : a = 0 :=
  eq_zero_of_emod_eq_zero h (by omega) (by omega)

theorem rowZ_small {t : EmitTable} {r : Nat} {c : String}
    (h : rowZ (d := d) pub wit t r c = 0 ∨ rowZ (d := d) pub wit t r c = 1) :
    -2 ^ 59 < rowZ (d := d) pub wit t r c ∧ rowZ (d := d) pub wit t r c < 2 ^ 59 := by
  rcases h with h | h <;> rw [h] <;> decide

end

end Dsig.Emit.MlDsa
