-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.KeccakRowsSound
import Dsig.Sheetpan.OfList
import Dsig.Tactics.StdAxioms

/-! # A table on which the Keccak segment holds

`KeccakRows.template` is what a cycle key registers for its child's Keccak argument (`keccak.spg`). `segment_rows`: on a
table on which that piece holds, the rows of each part of the program hold, in the form its theorem in
`KeccakRowsSound` reads them: `layerA_spec` and `layerB_spec` (`Ok`), `constants_spec`, and `ends31_spec` (`EOk`). The
template writes every row with literal numbers (`rowE`), so instantiating it gives the rows back (`rowE_inst`). -/
namespace Dsig.Sheetpan.KeccakRowsSegment

open Gen KeccakRows KeccakRowsSound
set_option autoImplicit false

theorem off_lit (d : Int) (ps env : List Nat) : off ps env (.lit d.toNat) (.lit (-d).toNat) = d := by
  simp only [off, Ex.eval]; omega

theorem lanE_inst (ps env : List Nat) (r : LaneRef) : (lanE r).inst ps env = r := by
  cases r <;> simp [lanE, TLane.inst, off_lit, Ex.eval]

theorem termE_inst (ps env : List Nat) (t : Term) :
    TTerm.inst ps env { slot := .lit t.slot, frob := .lit t.frob, lane := lanE t.lane, gf := t.gf.map .lit } = t := by
  obtain ⟨s, f, l, g⟩ := t
  cases g <;> simp [TTerm.inst, Ex.eval, lanE_inst]

theorem linE_inst (ps env : List Nat) (l : Lin) : (linE l).inst ps env = l := by
  obtain ⟨ts, c⟩ := l
  simp only [linE, TLin.inst, List.map_map, Bool.false_eq_true, ite_false]
  congr 1
  exact (List.map_congr_left fun t _ => termE_inst ps env t).trans (List.map_id _)

theorem rowE_inst (ps env : List Nat) (r : Row) : (rowE r).inst ps env = { r with dst := none } := by
  obtain ⟨s, c, a, b, cc, dst⟩ := r
  simp [rowE, TRow.inst, linE_inst, Ex.eval]

theorem regionE_rows (ps env : List Nat) (rows : List Row) :
    ((regionE rows).rows.eval TRow.inst ps env) = rows.map fun r => { r with dst := none } := by
  simp only [regionE, eval_ofList, List.map_map]
  exact List.map_congr_left fun r _ => rowE_inst ps env r

variable {F : Type} [Lean.Grind.CommRing F] {d : Decode F} {w : Seg}

/-- The rows of a region of the template hold, from the piece's holding. -/
theorem region_rows {rounds : Nat} (hold : (template.piece [rounds]).Holds d fun _ => w) (t : TRegion)
    (ht : TItem.region t ∈ ([.region { regionE rowsA with minRowVars := 9, tailEnd := some 16 },
      .region { regionE (rowsB ++ rowsEnds) with minRowVars := 9, tailStart := 16, tailEnd := some 32 },
      .region chains] ++ links)) :
    ∀ row ∈ t.rows.eval TRow.inst [rounds] [], row.Holds d (t.slotVars.eval [rounds] []) w := by
  have hm : t.inst [rounds] [] ∈ (template.piece [rounds]).regions := by
    unfold Piece.regions Tmpl.piece template
    rw [List.mem_filterMap]
    refine ⟨.region (t.inst [rounds] []), ?_, rfl⟩
    show _ ∈ (ofList _).eval TItem.inst [rounds] []
    rw [eval_ofList]
    exact List.mem_map.2 ⟨_, ht, rfl⟩
  exact (hold.1 _ hm).1

/-- **The rows of each part of the Keccak segment hold** on a table on which the segment's piece holds. -/
theorem segment_rows {rounds : Nat} (hold : (template.piece [rounds]).Holds d fun _ => w) :
    Ok d w runA.2 ∧ Ok d w ((layerB runA.1).run { first := kbLane0 }).2 ∧ (∀ q ∈ constants, q.Holds d 9 w) ∧
      EOk d w (ends31.run #[]).2 := by
  have hA := region_rows hold { regionE rowsA with minRowVars := 9, tailEnd := some 16 } (by simp)
  have hB := region_rows hold
    { regionE (rowsB ++ rowsEnds) with minRowVars := 9, tailStart := 16, tailEnd := some 32 } (by simp)
  simp only [regionE_rows, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hA hB
  replace hA : ∀ q ∈ rowsA, q.Holds d 9 w := fun q hq => hA q hq
  replace hB : ∀ q ∈ rowsB ++ rowsEnds, q.Holds d 9 w := fun q hq => hB q hq
  have toOk : ∀ r : Rows, (∀ q ∈ r.all, q.Holds d 9 w) → Ok d w r := fun r h =>
    ⟨fun q hq => h q (by simp [Rows.all, hq]), fun q hq => h q (by simp [Rows.all, hq])⟩
  refine ⟨toOk _ fun q hq => hA q hq, toOk _ fun q hq => hB q (List.mem_append_left _ hq),
    fun q hq => hB q (List.mem_append_right _ (List.mem_append_left _ hq)),
    fun q hq => hB q (List.mem_append_right _ (List.mem_append_right _ (by simpa using hq)))⟩

#assert_std_axioms rowE_inst regionE_rows region_rows segment_rows

end Dsig.Sheetpan.KeccakRowsSegment
