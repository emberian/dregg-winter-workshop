import Dsig.Sheetpan.Header
import Dsig.Sheetpan.WorkSound

/-!
# `Dsig.Sheetpan.HeaderSound`: what a child's statement header holds

`headed`: on every table whose links and word rows satisfy
`Header.template` at `[chosen, n, laneVars, pinWord]`, with shift codes read
as `ShiftOp` reads them, the header segment's words 1 to 6 and `n + 14` are
the counter's seven words from `chosen`, its words from `n + 15` are the
child's pins, and its first `n + 8` words are the tag, digest and pins packed
as `SFP1 ‖ digest ‖ pins` packs them (`packed`, at `n ≥ 1`). `absorbed` is the
seven digest words the child verifier absorbs, read from the header; it is the
counter's seven words from `chosen` on every such table.
-/

namespace Dsig.Sheetpan.HeaderSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Header
open Dsig.Sheetpan.WorkSound (word_mem link_mem mem_one mem_range mem_range_one pinAt)

set_option autoImplicit false

/-- What `Header.template` at `ps` ties, segments `0` counter, `1` main,
    `2` header. -/
structure Headed (ps : List Nat) (seg : Nat → Seg) : Prop where
  digest : ∀ m < 6, seg 2 (m + 1) = seg 0 (ps.getD 0 0 + m)
  tail : seg 2 (ps.getD 1 0 + 14) = seg 0 (ps.getD 0 0 + 6)
  pins : ∀ i < ps.getD 1 0, seg 2 (ps.getD 1 0 + 15 + i) = seg 1 (pinAt (ps.getD 3 0) i)
  tag : seg 2 0 = UInt64.ofNat tag
  first : seg 2 7 = seg 2 (ps.getD 1 0 + 14) ^^^ (seg 2 (ps.getD 1 0 + 15) <<< 16)
  middle : ∀ i, 0 < i → i < ps.getD 1 0 →
    seg 2 (7 + i) = (seg 2 (ps.getD 1 0 + 15 + i) <<< 16) ^^^ (seg 2 (ps.getD 1 0 + 14 + i) >>> 48)
  last : seg 2 (7 + ps.getD 1 0) = seg 2 (ps.getD 1 0 + 14 + ps.getD 1 0) >>> 48

variable {ps : List Nat}

theorem P_eval (i : Nat) (env : List Nat) : (P i).eval ps env = ps.getD i 0 := by simp [P, Ex.eval]

theorem items_eq : (template.piece ps).items =
    TItem.inst ps [] (.link digest) ::
      ((List.range (((n + .lit (chunk - 1)) / .lit chunk).eval ps [])).map fun k => TItem.inst ps [k] (.link pinPiece)) ++
      [TItem.inst ps [] (.word region)] := by
  simp only [Tmpl.piece, template, pins, Many.eval, List.cons_append, List.nil_append, flatMap_single]

/-- A term `d` lanes on resolves to the lane `d` past the row's. -/
theorem shift_lane (l d : Nat) : (LaneRef.shift ((d : Int) - ((0 : Nat) : Int))).resolve l = l + d := by
  simp only [LaneRef.resolve]; omega

section words
variable (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v)
  (hsll : ∀ v, ops sll16 v = v <<< 16) (hsrl : ∀ v, ops srl48 v = v >>> 48)
  (seg : Nat → Seg)

/-- On an active lane of a row of the header region the row's `c` form is zero. -/
theorem row_zero (hW : (template.piece ps).WordsHold ops seg) {r : TWRow}
    (hr : r.inst ps [] ∈ rows.eval TWRow.inst ps []) (l : Nat) (h1 : (r.start.eval ps []) ≤ l)
    (h2 : l < r.start.eval ps [] + r.count.eval ps []) (ha : r.a = {}) (hb : r.b = {}) (hx : r.cross = none) :
    (r.c.inst ps []).eval ops 0 (seg 2) l = 0 := by
  have hreg := hW (region.inst ps []) (word_mem (by rw [items_eq]; simp [TItem.inst]))
  have := hreg _ hr l (by simpa [TWRow.inst] using h1) (by simpa [TWRow.inst] using h2)
  simpa [TWRow.inst, TWRegion.inst, region, ha, hb, hx, WRow.crossVal, TWLin.inst, WLin.eval, Many.eval] using this

theorem rows_eval : rows.eval TWRow.inst ps [] =
    TWRow.inst ps [] tagRow :: TWRow.inst ps [] firstRow ::
      ((if 1 < ps.getD 1 0 then [TWRow.inst ps [] middleRow] else []) ++ [TWRow.inst ps [] lastRow]) := by
  simp only [rows, Many.eval, List.cons_append, List.nil_append, Ex.eval, n, P_eval]
  split <;> simp_all

theorem xor_solve {a b c : UInt64} (h : a ^^^ b = c) : a = b ^^^ c := by
  rw [← h, UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

include hid hsll hsrl in
/-- The four rows of the header region, on their lanes. -/
theorem rows_hold (hW : (template.piece ps).WordsHold ops seg) :
    seg 2 0 = UInt64.ofNat tag ∧
    seg 2 7 = seg 2 (ps.getD 1 0 + 14) ^^^ (seg 2 (ps.getD 1 0 + 15) <<< 16) ∧
    (∀ i, 0 < i → i < ps.getD 1 0 →
      seg 2 (7 + i) = (seg 2 (ps.getD 1 0 + 15 + i) <<< 16) ^^^ (seg 2 (ps.getD 1 0 + 14 + i) >>> 48)) ∧
    seg 2 (7 + ps.getD 1 0) = seg 2 (ps.getD 1 0 + 14 + ps.getD 1 0) >>> 48 := by
  have r0 := row_zero ops seg hW (r := tagRow) (by rw [rows_eval]; simp) 0 (by simp [tagRow]) (by simp [tagRow])
    rfl rfl rfl
  have r1 := row_zero ops seg hW (r := firstRow) (by rw [rows_eval]; simp) 7 (by simp [firstRow])
    (by simp [firstRow]) rfl rfl rfl
  have r3 := row_zero ops seg hW (r := lastRow) (by rw [rows_eval]; simp) (7 + ps.getD 1 0)
    (by simp [lastRow, n, P_eval, Ex.eval]) (by simp [lastRow, n, P_eval, Ex.eval]) rfl rfl rfl
  simp [tagRow, firstRow, lastRow, lin, TWLin.inst, Many.eval, WLin.eval, TWTerm.inst, TLane.inst, me, tailT,
    lo, hi, at_, LaneRef.resolve, off, hid, hsll, hsrl, n, P_eval, Ex.eval, ← Int.natCast_add, Int.toNat_natCast,
    Int.toNat_add_nat, ← List.getD_eq_getElem?_getD] at r0 r1 r3
  refine ⟨r0.symm, ?_, fun i h0 hn => ?_, ?_⟩
  · rw [xor_solve r1, show 7 + (ps.getD 1 0 + 7) = ps.getD 1 0 + 14 by omega,
      show 7 + (ps.getD 1 0 + 8) = ps.getD 1 0 + 15 by omega]
  · have h1 : 1 < ps[1]?.getD 0 := by simpa [List.getD_eq_getElem?_getD] using (show 1 < ps.getD 1 0 by omega)
    have r2 := row_zero ops seg hW (r := middleRow) (by rw [rows_eval]; simp [h1])
      (7 + i) (by simp [middleRow, Ex.eval]; omega)
      (by simp [middleRow, n, P_eval, Ex.eval, ← List.getD_eq_getElem?_getD]; omega) rfl rfl rfl
    simp [middleRow, lin, TWLin.inst, Many.eval, WLin.eval, TWTerm.inst, TLane.inst, me, lo, Header.hi, at_,
      LaneRef.resolve, off, hid, hsll, hsrl, n, P_eval, Ex.eval, ← Int.natCast_add, Int.toNat_natCast,
      Int.toNat_add_nat, ← List.getD_eq_getElem?_getD] at r2
    rw [xor_solve r2, show 7 + i + (ps.getD 1 0 + 8) = ps.getD 1 0 + 15 + i by omega,
      show 7 + i + (ps.getD 1 0 + 7) = ps.getD 1 0 + 14 + i by omega]
  · rw [r3, show 7 + ps.getD 1 0 + (ps.getD 1 0 + 7) = ps.getD 1 0 + 14 + ps.getD 1 0 by omega]

end words

theorem link_in {l : TLink} {env : List Nat} (h : TItem.inst ps env (.link l) ∈ (template.piece ps).items) :
    l.inst ps env ∈ (template.piece ps).links := link_mem h

/-- The two link families of the header: the selected digest's words and
    the pins. -/
theorem links_hold (seg : Nat → Seg) (hL : (template.piece ps).Linked seg) :
    (∀ m < 6, seg 2 (m + 1) = seg 0 (ps.getD 0 0 + m)) ∧
    seg 2 (ps.getD 1 0 + 14) = seg 0 (ps.getD 0 0 + 6) ∧
    ∀ i < ps.getD 1 0, seg 2 (ps.getD 1 0 + 15 + i) = seg 1 (pinAt (ps.getD 3 0) i) := by
  have hd := hL _ (link_in (l := digest) (env := []) (by rw [items_eq]; simp)) 0 (by simp [digest, TLink.inst])
  simp only [digest, TLink.inst, Many.eval, List.mem_append, Nat.zero_mul, Nat.add_zero] at hd
  refine ⟨fun m hm => ?_, ?_, fun i hi => ?_⟩
  · have := hd _ (.inl (mem_range_one _ _ _ 6 _ m (by simpa using hm)))
    simpa [pairInst, chosen, P_eval, Ex.eval] using this.symm
  · have := hd _ (.inr (mem_one _ _ _ _))
    simpa [pairInst, chosen, tail, n, P_eval, Ex.eval] using this.symm
  · have hk : i / chunk < ((n + .lit (chunk - 1)) / .lit chunk).eval ps [] := by
      simp only [Ex.eval, eval_div, eval_add, n, P_eval, chunk]; omega
    have hmem := link_in (l := pinPiece) (env := [i / chunk]) (by
      rw [items_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨i / chunk, List.mem_range.2 hk, rfl⟩)))
    have hj : i % chunk < (Ex.min (.lit chunk) (n - .lit chunk * .var 0)).eval ps [i / chunk] := by
      simp only [Ex.eval, eval_sub, n, P_eval, List.getD_cons_zero]
      have := Nat.mod_lt i (show 0 < chunk by decide)
      have := Nat.div_add_mod i chunk
      simp only [chunk] at *
      simp only [Nat.min_def]; split <;> omega
    have := hL _ hmem 0 (by simp [pinPiece, TLink.inst]) _ (by
      simp only [pinPiece, TLink.inst]; rw [eval_range_one]; exact List.mem_map.2 ⟨i % chunk, List.mem_range.2 hj, rfl⟩)
    have e : (Ex.lit chunk * .var 1 + .var 0).eval ps [i % chunk, i / chunk] = i := by
      simp only [Ex.eval]; simp [List.getD]; exact Nat.div_add_mod i chunk
    have e' : ∀ x : Ex, x.eval ps [i % chunk, i / chunk] = i →
        (pin x).eval ps [i % chunk, i / chunk] = pinAt (ps.getD 3 0) i := by
      intro x hx
      simp only [pin, eval_add, eval_div, eval_mul, eval_mod, hx, pinWord, P_eval, eval_ofNat, pinAt]
    simp only [pinPiece, TLink.inst, pairInst] at this
    rw [e' _ e, e] at this
    simpa [raw, n, P_eval, Ex.eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this.symm

/-- **The header of a child.** For every parameter list `ps`, every reading
    `ops` of shift codes in which code `0` is the identity and the codes of
    `Sll(16)` and `Srl(48)` are those shifts, and every table whose links and
    word rows satisfy `Header.template` at `ps`, the words it ties are equal
    (`Headed`). `hL` is discharged by `StructuredLinkCo` and `hW` by
    `StructuredWordCo` on the key `dynamic_header::record` registers; `hid`,
    `hsll` and `hsrl` by the reading of `ShiftOp::pack` (`PanZk.Zkvm.CycleWork.ops`
    meets them). -/
theorem headed (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v)
    (hsll : ∀ v, ops sll16 v = v <<< 16) (hsrl : ∀ v, ops srl48 v = v >>> 48) (seg : Nat → Seg)
    (hL : (template.piece ps).Linked seg) (hW : (template.piece ps).WordsHold ops seg) : Headed ps seg := by
  obtain ⟨hd, ht, hp⟩ := links_hold seg hL
  obtain ⟨r0, r1, r2, r3⟩ := rows_hold ops hid hsll hsrl seg hW
  exact ⟨hd, ht, hp, r0, r1, r2, r3⟩

/-- The seven digest words a child verifier absorbs from header `h` of a
    child with `n` pins: words 1 to 6, then the digest tail. -/
def absorbed (h : Seg) (n : Nat) (m : Nat) : UInt64 := if m < 6 then h (m + 1) else h (n + 14)

/-- **The absorbed digest is the selected one.** On every table satisfying
    the header's links, the seven digest words the child verifier absorbs
    are the counter's seven words from `chosen`. -/
theorem absorbed_eq (seg : Nat → Seg) (hL : (template.piece ps).Linked seg) :
    ∀ m < 7, absorbed (seg 2) (ps.getD 1 0) m = seg 0 (ps.getD 0 0 + m) := by
  obtain ⟨hd, ht, -⟩ := links_hold seg hL
  intro m hm
  by_cases h : m < 6
  · simp [absorbed, h, hd m h]
  · simp only [absorbed, h, ite_false, ht]; congr 2; omega

/-- The words of `SFP1 ‖ digest ‖ pins` for a seven-word digest `d` (the last
    word its two tail bytes) and `n ≥ 1` pins `p`. -/
def packedWord (d p : Nat → UInt64) (n j : Nat) : UInt64 :=
  if j = 0 then UInt64.ofNat tag
  else if j < 7 then d (j - 1)
  else if j = 7 then d 6 ^^^ (p 0 <<< 16)
  else if j < 7 + n then (p (j - 7) <<< 16) ^^^ (p (j - 8) >>> 48)
  else p (n - 1) >>> 48

/-- **The packed statement.** On every table satisfying `Header.template`
    at `ps` with at least one pin, under `headed`'s reading of shift codes,
    the header's words `0 … n + 7` are `SFP1 ‖ digest ‖ pins` for the
    counter's seven words from `chosen` and the child's pins. -/
theorem packed (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v)
    (hsll : ∀ v, ops sll16 v = v <<< 16) (hsrl : ∀ v, ops srl48 v = v >>> 48) (seg : Nat → Seg)
    (hL : (template.piece ps).Linked seg) (hW : (template.piece ps).WordsHold ops seg) (hn : 0 < ps.getD 1 0) :
    ∀ j ≤ ps.getD 1 0 + 7, seg 2 j =
      packedWord (fun m => seg 0 (ps.getD 0 0 + m)) (fun i => seg 1 (pinAt (ps.getD 3 0) i)) (ps.getD 1 0) j := by
  have H := headed ops hid hsll hsrl seg hL hW
  intro j hj
  unfold packedWord
  by_cases j0 : j = 0
  · simp [j0, H.tag]
  by_cases j6 : j < 7
  · simp only [j0, j6, ite_false, ite_true]
    have := H.digest (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  by_cases j7 : j = 7
  · subst j7
    simp only [show (7 : Nat) ≠ 0 by decide, show ¬ (7 : Nat) < 7 by decide, ite_false, ite_true, H.first, H.tail]
    have := H.pins 0 hn
    rw [Nat.add_zero] at this
    rw [this]
  by_cases jn : j < 7 + ps.getD 1 0
  · simp only [j0, j6, j7, jn, ite_false, ite_true]
    have := H.middle (j - 7) (by omega) (by omega)
    rw [show 7 + (j - 7) = j by omega] at this
    rw [this, H.pins (j - 7) (by omega), show ps.getD 1 0 + 14 + (j - 7) = ps.getD 1 0 + 15 + (j - 8) by omega,
      H.pins (j - 8) (by omega)]
  · simp only [j0, j6, j7, jn, ite_false]
    have := H.last
    rw [show 7 + ps.getD 1 0 = j by omega] at this
    rw [this, show ps.getD 1 0 + 14 + ps.getD 1 0 = ps.getD 1 0 + 15 + (ps.getD 1 0 - 1) by omega,
      H.pins _ (by omega)]

#assert_std_axioms headed absorbed_eq packed

end Dsig.Sheetpan.HeaderSound
