import Dsig.Sheetpan.Line
import Dsig.Sheetpan.GatesSound
import Dsig.Sheetpan.WorkSound

/-!
# `Dsig.Sheetpan.LineSound`: what a table satisfying the line pieces holds

`eqs`: on every table whose rows satisfy `Line.template` at `[n, q]`
(`n ≥ 2`), the lanes of the line segment satisfy the six equations of one
fold (`Eqs`): the fresh answer is the weight plus `b` times the correction,
every field of the folded claim but the answer interpolates the old and
fresh fields at `t`, the interpolated answer is `line`, the Horner lanes
evaluate the quotient at `t`, and the folded answer is `line` plus
`(t + t^2)` times that value. `PanZk.Zkvm.CycleStep` reads them as
`PanZk.Zkvm.LineFold.Rows`.

`bound`: on every table whose links and word rows satisfy `Line.bind`, the
gate's kind, digest and size words are the child's pinned statement words,
the old claim's limbs are the child's pinned carry, the fresh point's first
coordinates are the child verifier's query slots, and each selector
coordinate has the gate's selector word as limb zero and zero limbs above.
`ladders`: its rows make the ladder coordinates the tapped ones squared
again and again, and the coordinates up to the ladders past the queried
ones zero.

`answered`: the proposed correction and weight are the child verifier's.
`merged`: a merge fold's old and fresh claims are the folded claims of the
two lines `Line.Merge` names.
`published`: the statement carries the gate's kind and new size and the
folded claim's limbs; `published_digests`: and the carried digests the
gate selects among. `fixed_words`: the gate's Base digest words are the
registered ones and the counter words past the gate are zero.
-/

namespace Dsig.Sheetpan.LineSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Line
open Dsig.Sheetpan.WorkSound (word_mem link_mem publish_mem mem_one mem_range mem_range_one one_term lin_zero pinAt)

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-- Lane `l` of a line segment `w`: its one extension slot. -/
def C (d : Decode F) (w : Seg) (l : Nat) : F := cell d 0 w l 0

/-- The equations of one fold over lanes `C`, for claims of `n` fields and
    `q` quotient coefficients. -/
structure Eqs (C : Nat → F) (n q : Nat) : Prop where
  given : C (fresh + (n - 2)) * C corr = C (fresh + (n - 1)) + C weight
  coords : ∀ j < n - 1, C chal * (C (old + j) + C (fresh + j)) = C (old + j) + C (out + j)
  answer : C chal * (C (old + (n - 1)) + C (fresh + (n - 1))) = C (old + (n - 1)) + C line
  stop : C (horner + q) = 0
  chain : ∀ i < q, C chal * C (horner + (i + 1)) = C (horner + i) + C (quot + i)
  final : (C chal + C chal ^ 2) * C horner = C (out + (n - 1)) + C line

section terms

variable {d : Decode F} {w : Seg}

theorem me_eval (hd : d.Lawful) (ps env : List Nat) (l : Nat) :
    Term.eval d 0 w l (me.inst ps env) = C d w l := by
  simp [me, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, C]; grind

theorem fx_eval (hd : d.Lawful) (ps env : List Nat) (l : Nat) (e k : Ex) :
    Term.eval d 0 w l ((fx e k).inst ps env) = C d w (e.eval ps env) ^ 2 ^ k.eval ps env := by
  simp [fx, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, C]

theorem sh_eval (hd : d.Lawful) (ps env : List Nat) (l pos neg : Nat) (h : neg ≤ l + pos) :
    Term.eval d 0 w l ((sh pos neg).inst ps env) = C d w (l + pos - neg) := by
  simp only [sh, TTerm.inst, TLane.inst, off, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval,
    Option.map, eval_ofNat]
  have e : ((l : Int) + ((pos : Int) - (neg : Int))).toNat = l + pos - neg := by omega
  rw [e]; simp; grind

theorem lin_L (hd : d.Lawful) (ps env : List Nat) (l : Nat) (ts : List TTerm) :
    ((L ts).inst ps env).eval d 0 w l = ts.foldr (fun t acc => Term.eval d 0 w l (t.inst ps env) + acc) 0 := by
  simp only [L, TLin.inst, ite_true, Lin.eval_canon d hd]
  simp only [Lin.eval, List.foldr_map]
  have : Limbs.eval d ({} : Limbs) = 0 := hd.zero
  rw [this]

theorem lin_nil (hd : d.Lawful) (ps env : List Nat) (l : Nat) :
    (TLin.inst ps env {}).eval d 0 w l = 0 := by
  simp [TLin.inst, Lin.eval]; exact hd.zero

end terms

theorem solve {d : Decode F} (hd : d.Lawful) {a b : F} (h : a + b = 0) : a = b := by
  have := hd.char2 b; grind

/-! ## The fold -/

section fold

variable {d : Decode F} {seg : Nat → Seg} {ps : List Nat}

theorem rows_hold (h : (template.piece ps).Holds d seg) : ∀ r ∈ rows, (r.inst ps []).Holds d 0 (seg 0) := by
  intro r hr
  have hreg := h.1 (region.inst ps []) (by simp [Piece.regions, Tmpl.piece, template, Many.eval, TItem.inst])
  have := hreg.1 (r.inst ps []) (by
    simp only [region, TRegion.inst]
    rw [GatesSound.ofList_eval]
    exact List.mem_map.2 ⟨r, hr, rfl⟩)
  simpa [region, TRegion.inst] using this

theorem P_eval (i : Nat) (env : List Nat) : (P i).eval ps env = ps.getD i 0 := by simp [P, Ex.eval]

/-- **One fold.** For every lawful reading, every parameter list `[n, q]`
    with `n ≥ 2` and every table whose rows satisfy `Line.template` there,
    the lanes of the line segment satisfy `Eqs`. `hd` is discharged per
    reading (`CyclePieces.reading_lawful`), `h` by `RowSimdBinExtCo` on the
    key `line_gate.rs` registers. -/
theorem eqs (hd : d.Lawful) (hn : 2 ≤ ps.getD 0 0) (h : (template.piece ps).Holds d seg) :
    Eqs (C d (seg 0)) (ps.getD 0 0) (ps.getD 1 0) := by
  have R := rows_hold h
  have row : ∀ r ∈ rows, ∀ l, (r.inst ps []).start ≤ l → l < (r.inst ps []).start + (r.inst ps []).count →
      (r.inst ps []).a.eval d 0 (seg 0) l * (r.inst ps []).b.eval d 0 (seg 0) l +
        (r.inst ps []).c.eval d 0 (seg 0) l = 0 := fun r hr l h1 h2 => R r hr l h1 h2
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    TRow.inst, lin_L hd, lin_nil hd, List.foldr_cons, List.foldr_nil, me_eval hd, fx_eval hd, Ex.eval,
    n, q, P_eval, eval_sub] at row
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := row
  simp only [Line.fresh, Line.out, Line.quot, Line.chal, Line.corr, Line.weight, Line.line, Line.horner,
    Line.cap, Nat.reduceMul, Nat.reduceAdd, Nat.pow_zero, Semiring.pow_one, Semiring.add_zero,
    Nat.zero_le, true_implies] at r1 r2 r3 r4 r5 r6
  generalize ps.getD 0 0 = nn at hn r1 r2 r3 r4 r5 r6 ⊢
  generalize ps.getD 1 0 = qq at r1 r2 r3 r4 r5 r6 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Line.fresh, Line.out, Line.quot, Line.chal, Line.corr, Line.weight, Line.line, Line.horner,
      Line.old, Line.cap, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add]
  · have e := r1 (256 + nn - 1) (by omega) (by omega)
    rw [show 256 + nn - 1 = 256 + (nn - 1) by omega, show 256 + nn - 2 = 256 + (nn - 2) by omega] at e
    exact solve hd e
  · intro j hj
    have e := r2 j (by omega)
    rw [sh_eval hd _ _ _ _ _ (by omega), sh_eval hd _ _ _ _ _ (by omega),
      Nat.sub_zero, Nat.sub_zero, Nat.add_comm j, Nat.add_comm j] at e
    exact solve hd e
  · have e := r3 (nn - 1) (by omega) (by omega)
    rw [sh_eval hd _ _ _ _ _ (by omega), Nat.sub_zero, Nat.add_comm (nn - 1)] at e
    exact solve hd e
  · have e := r4 (1028 + qq) (by omega) (by omega)
    have := solve hd e
    grind
  · intro i hi
    have e := r5 (1028 + i) (by omega) (by omega)
    rw [sh_eval hd _ _ _ _ _ (by omega), sh_eval hd _ _ _ _ _ (by omega),
      show 1028 + i + 1 - 0 = 1028 + (i + 1) by omega, show 1028 + i + 768 - 1028 = 768 + i by omega] at e
    exact solve hd e
  · have e := r6 (512 + nn - 1) (by omega) (by omega)
    rw [show 512 + nn - 1 = 512 + (nn - 1) by omega] at e
    exact solve hd e

end fold

/-! ## Binding a child -/

section bind

open Line.Bind

variable {ps : List Nat}

theorem pin_eval (e : Ex) (env : List Nat) : (pin e).eval ps env = pinAt (ps.getD 0 0) (e.eval ps env) := by
  simp [pin, pinWord, P, Ex.eval, pinAt]

/-- What `Line.bind` at `ps` ties together, segments `0` main, `1` counter, `2` line. -/
structure Bound (ps : List Nat) (seg : Nat → Seg) : Prop where
  kind : seg 1 (ps.getD 5 0) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0))
  step : ∀ i < 7, seg 1 (ps.getD 11 0 + i) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0 + 1 + i))
  join : ps.getD 4 0 ≠ 0 → ∀ i < 7, seg 1 (ps.getD 12 0 + i) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0 + 8 + i))
  shared : ps.getD 4 0 ≠ 0 → ∀ i < 7,
    seg 1 (ps.getD 13 0 + i) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0 + 15 + i))
  old : ∀ i < 5, seg 1 (ps.getD 6 0 + i) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0 + ps.getD 2 0 - 5 + i))
  carry : ∀ j < ps.getD 3 0, ∀ k < 5,
    seg 2 (8 * j + k) = seg 0 (pinAt (ps.getD 0 0) (ps.getD 1 0 + ps.getD 2 0 + (5 * j + k)))
  query : ∀ j < ps.getD 18 0, ∀ k < 5, seg 2 (8 * fresh + 8 * j + k) = seg 0 (8 * ps.getD (22 + j) 0 + k)
  lo : seg 2 ((fresh + ps.getD 9 0) * 8) = seg 1 (ps.getD 7 0)
  hi : ps.getD 4 0 ≠ 0 → seg 2 ((fresh + ps.getD 10 0) * 8) = seg 1 (ps.getD 8 0)

theorem items_eq : (Line.Bind.template.piece ps).items =
    [TItem.inst ps [] (.region ladderRegion), TItem.inst ps [] (.word flag), TItem.inst ps [] (.link selectors),
     TItem.inst ps [] (.link counter)] ++
    (List.range (((count + .lit (chunk - 1)) / .lit chunk).eval ps [])).map fun k => TItem.inst ps [k] (.link piece) := by
  simp only [Tmpl.piece, Line.Bind.template, toLine, Many.eval, List.cons_append, List.nil_append, flatMap_single]

theorem link_holds {seg : Nat → Seg} {l : TLink} {env : List Nat} (h : (l.inst ps env).Holds seg)
    (hc : l.count = 1) (hs : l.srcBase = 0) (hd : l.dstBase = 0) :
    ∀ p ∈ (l.inst ps env).pairs, seg (l.srcSeg.eval ps env) p.1 = seg (l.dstSeg.eval ps env) p.2 := by
  intro p hp
  have := h 0 (by simp [TLink.inst, hc]) p hp
  simpa [TLink.inst, hs, hd] using this

/-- The fields of the carried claim, then the queried coordinates. -/
def countN (ps : List Nat) : Nat := 5 * ps.getD 3 0 + 5 * ps.getD 18 0

/-- Source and destination of main-to-line pair `m`. -/
def srcN (ps : List Nat) (m : Nat) : Nat :=
  if m < 5 * ps.getD 3 0 then pinAt (ps.getD 0 0) (ps.getD 1 0 + ps.getD 2 0 + m)
  else 8 * ps.getD (22 + (m - 5 * ps.getD 3 0) / 5) 0 + (m - 5 * ps.getD 3 0) % 5
def dstN (ps : List Nat) (m : Nat) : Nat :=
  if m < 5 * ps.getD 3 0 then 8 * (m / 5) + m % 5
  else 8 * fresh + 8 * ((m - 5 * ps.getD 3 0) / 5) + (m - 5 * ps.getD 3 0) % 5

theorem src_eval (e : Ex) (env : List Nat) : (src e).eval ps env = srcN ps (e.eval ps env) := by
  simp only [src, srcN, Ex.eval, pin_eval, carried, width, P, eval_sub, eval_div, slot, base, head]
  by_cases h : e.eval ps env < 5 * ps.getD 3 0 <;> simp only [List.getD_eq_getElem?_getD, Nat.not_lt] at h <;>
    simp [h] <;> intro <;> omega

theorem dst_eval (e : Ex) (env : List Nat) : (dst e).eval ps env = dstN ps (e.eval ps env) := by
  simp only [dst, dstN, Ex.eval, carried, width, P, eval_sub, eval_div]
  by_cases h : e.eval ps env < 5 * ps.getD 3 0 <;> simp only [List.getD_eq_getElem?_getD, Nat.not_lt] at h <;>
    simp [h] <;> intro <;> omega

theorem count_eval (env : List Nat) : count.eval ps env = countN ps := by
  simp [count, countN, carried, width, qlen, P, Ex.eval]

/-- Pair `m` of the main-to-line pairs holds. -/
theorem to_line (seg : Nat → Seg) (hL : (Line.Bind.template.piece ps).Linked seg) (m : Nat)
    (hm : m < countN ps) : seg 0 (srcN ps m) = seg 2 (dstN ps m) := by
  have hk : m / chunk < ((count + .lit (chunk - 1)) / .lit chunk).eval ps [] := by
    simp only [eval_div, count_eval, Ex.eval, chunk]; omega
  have hmem : (piece.inst ps [m / chunk]) ∈ (Line.Bind.template.piece ps).links :=
    link_mem (by rw [items_eq]; exact List.mem_append_right _ (List.mem_map.2 ⟨m / chunk, List.mem_range.2 hk, rfl⟩))
  have hi : m % chunk < (Ex.min (.lit chunk) (count - .lit chunk * .var 0)).eval ps [m / chunk] := by
    simp only [Ex.eval, eval_sub, count_eval, List.getD_cons_zero]
    have := Nat.mod_lt m (show 0 < chunk by decide)
    have := Nat.div_add_mod m chunk
    simp only [chunk] at *
    simp only [Nat.min_def]; split <;> omega
  have := link_holds (hL _ hmem) rfl rfl rfl _ (by
    simp only [piece, TLink.inst]; rw [eval_range_one]; exact List.mem_map.2 ⟨m % chunk, List.mem_range.2 hi, rfl⟩)
  have e : (Ex.lit chunk * .var 1 + .var 0).eval ps [m % chunk, m / chunk] = m := by
    simp only [Ex.eval]; simp [List.getD]; exact Nat.div_add_mod m chunk
  simp only [piece, pairInst, src_eval, dst_eval] at this
  rwa [e] at this

theorem link_in {l : TLink} (h : TItem.inst ps [] (.link l) ∈ (Line.Bind.template.piece ps).items) :
    l.inst ps [] ∈ (Line.Bind.template.piece ps).links := link_mem h

/-- **The binding of a child.** For every parameter list and every table
    whose links satisfy `Line.bind` there, the words it ties are equal
    (`Bound`). `hL` is discharged by `StructuredLinkCo` on the key
    `cycle::prepare` registers. -/
theorem bound (seg : Nat → Seg) (hL : (Line.Bind.template.piece ps).Linked seg) : Bound ps seg := by
  have hc := link_holds (hL _ (link_in (l := counter) (by rw [items_eq]; simp))) rfl rfl rfl
  have hs := link_holds (hL _ (link_in (l := selectors) (by rw [items_eq]; simp))) rfl rfl rfl
  simp only [counter, selectors, TLink.inst, eval_ofNat] at hc hs
  have ev : ∀ (a : Ex) (b : Ex) (env : List Nat), pairInst ps env (a, b) = (a.eval ps env, b.eval ps env) :=
    fun _ _ _ => rfl
  have tr : ∀ {α : Type} (c : Ex) (body : Many α) (inst : List Nat → List Nat → α → (Nat × Nat)),
      c.eval ps [] ≠ 0 → (Many.when c body).eval inst ps [] = body.eval inst ps [] := by
    intro α c body inst h; simp only [Many.eval, h, ite_false]
  refine ⟨?_, fun i hi => ?_, fun ht i hi => ?_, fun ht i hi => ?_, fun i hi => ?_, fun j hj k hk => ?_,
    fun j hj k hk => ?_, ?_, fun ht => ?_⟩
  · have := hc _ (List.mem_append_left _ (List.mem_append_left _ (mem_one _ _ _ _)))
    simpa [ev, pin_eval, base, kindSlot, P_eval] using this.symm
  · have := hc _ (List.mem_append_left _ (List.mem_append_right _ (mem_range_one _ _ _ 7 _ i (by simpa using hi))))
    simpa [ev, pin_eval, base, stepWord, P_eval, Ex.eval] using this.symm
  · have := hc _ (List.mem_append_right _ (List.mem_append_left _ (by
      rw [tr _ _ _ (by simpa [tree, P_eval] using ht)]
      exact List.mem_append_left _ (mem_range_one _ _ _ 7 _ i (by simpa using hi)))))
    simpa [ev, pin_eval, base, joinWord, P_eval, Ex.eval] using this.symm
  · have := hc _ (List.mem_append_right _ (List.mem_append_left _ (by
      rw [tr _ _ _ (by simpa [tree, P_eval] using ht)]
      exact List.mem_append_right _ (mem_range_one _ _ _ 7 _ i (by simpa using hi)))))
    simpa [ev, pin_eval, base, sharedWord, P_eval, Ex.eval] using this.symm
  · have := hc _ (List.mem_append_right _ (List.mem_append_right _ (mem_range_one _ _ _ 5 _ i (by simpa using hi))))
    simpa [ev, pin_eval, base, head, oldSlot, P_eval, Ex.eval] using this.symm
  · have := to_line seg hL (5 * j + k) (by simp only [countN]; omega)
    simp only [srcN, dstN, show 5 * j + k < 5 * ps.getD 3 0 by omega, ite_true] at this
    rw [show (5 * j + k) / 5 = j by omega, show (5 * j + k) % 5 = k by omega] at this
    exact this.symm
  · have := to_line seg hL (5 * ps.getD 3 0 + (5 * j + k)) (by simp only [countN]; omega)
    simp only [srcN, dstN, show ¬ 5 * ps.getD 3 0 + (5 * j + k) < 5 * ps.getD 3 0 by omega, ite_false,
      Nat.add_sub_cancel_left] at this
    rw [show (5 * j + k) / 5 = j by omega, show (5 * j + k) % 5 = k by omega] at this
    exact this.symm
  · have := hs _ (List.mem_append_left _ (mem_one _ _ _ _))
    simpa [ev, loSlot, lo, P_eval, Ex.eval] using this.symm
  · have := hs _ (List.mem_append_right _ (by
      rw [tr _ _ _ (by simpa [tree, P_eval] using ht)]; exact mem_one _ _ _ _))
    simpa [ev, hiSlot, hi, P_eval, Ex.eval] using this.symm

/-- **The selector limbs.** For every reading of shift codes in which code
    `0` is the identity and every table whose word rows satisfy `Line.bind`,
    limbs one to four of the selector lanes `fresh + lo + t`, `t ≤ tree`,
    are zero. `hW` is discharged by `StructuredWordCo` on the key
    `cycle::prepare` registers. -/
theorem flagged (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v) (seg : Nat → Seg)
    (hW : (Line.Bind.template.piece ps).WordsHold ops seg) :
    ∀ t ≤ ps.getD 4 0, ∀ k, 1 ≤ k → k < 5 → seg 2 ((fresh + ps.getD 9 0 + t) * 8 + k) = 0 := by
  intro t ht k hk1 hk5
  have ht' := ht
  simp only [List.getD_eq_getElem?_getD] at ht'
  have hf := hW (flag.inst ps []) (word_mem (by rw [items_eq]; simp [TItem.inst]))
  have := hf (limb.inst ps [k - 1]) (by
    simp only [flag, TWRegion.inst]; exact mem_range_one _ _ _ 4 _ (k - 1) (by simp; omega))
    (fresh + ps.getD 9 0 + t) (by simp [limb, TWRow.inst, lo, P_eval, Ex.eval])
    (by simp [limb, TWRow.inst, lo, tree, P_eval, Ex.eval]; omega)
  simp only [limb, flag, TWRegion.inst, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map,
    Ex.eval, UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, eval_ofNat, eval_add] at this
  have e : (k - 1 + 1) = k := by omega
  simp only [List.getD_cons_zero, e, Nat.reducePow] at this
  simpa using this

/-- The first coordinate of ladder `i` (`Line.Bind.first`): the ladders follow
    one another from parameter 14, each as long as its parameter `19 + i`. -/
def firstN (ps : List Nat) : Nat → Nat
  | 0 => ps.getD 14 0
  | i + 1 => firstN ps i + ps.getD (19 + i) 0

theorem first_eval (i : Nat) (env : List Nat) : (first i).eval ps env = firstN ps i := by
  induction i with
  | zero => simp [first, firstN, taps, P_eval]
  | succ i ih => simp [first, firstN, sq, P_eval, ih]

/-- The ladders and zero coordinates of the fresh point, over lanes `C`:
    ladder `i` (the scale's, the transcript's, the squeeze's) holds
    `ps.getD (19 + i) 0` successive squarings of tapped coordinate
    `ps.getD (15 + i) 0`, from coordinate `firstN ps i`. -/
structure Ladders (C : Nat → F) (ps : List Nat) : Prop where
  ladder : ∀ i < 3, ∀ k < ps.getD (19 + i) 0,
    C (fresh + firstN ps i + k) = C (fresh + ps.getD (15 + i) 0) ^ 2 ^ (k + 1)
  zeros : ∀ j, ps.getD 18 0 ≤ j → j < ps.getD 14 0 → C (fresh + j) = 0

/-- **The ladders.** For every lawful reading, every table whose rows
    satisfy `Line.bind` and every length of each ladder, each ladder
    coordinate is its tapped coordinate squared once more than the previous
    one, and the coordinates from the last queried one up to the ladders are
    zero. `h` is discharged by `RowSimdBinExtCo` on the key `cycle::prepare`
    registers. -/
theorem ladders {d : Decode F} (hd : d.Lawful) (seg : Nat → Seg) (h : (Line.Bind.template.piece ps).Holds d seg) :
    Ladders (C d (seg 2)) ps := by
  have hr := (h.1 (ladderRegion.inst ps []) (List.mem_filterMap.2 ⟨Item.region (ladderRegion.inst ps []), by rw [items_eq]; simp [TItem.inst], rfl⟩)).1
  simp only [ladderRegion, TRegion.inst, eval_ofNat] at hr
  have row : ∀ i k, (square i).inst ps [k] ∈ (ladderRegion.inst ps []).rows →
      C d (seg 2) (fresh + firstN ps i + k) = C d (seg 2) (fresh + ps.getD (15 + i) 0) ^ 2 ^ (k + 1) := by
    intro i k hm
    have := hr _ (by simpa [ladderRegion, TRegion.inst] using hm) (fresh + firstN ps i + k)
      (by simp [square, TRow.inst, first_eval, Ex.eval]) (by simp [square, TRow.inst, first_eval, Ex.eval])
    simp only [square, TRow.inst, lin_L hd, lin_nil hd, List.foldr_cons, List.foldr_nil, me_eval hd, fx_eval hd,
      Ex.eval, eval_ofNat, eval_add, tap, first_eval, P_eval, List.getD_cons_zero] at this
    have := solve hd (by grind : C d (seg 2) (fresh + firstN ps i + k) +
      C d (seg 2) (fresh + ps.getD (15 + i) 0) ^ 2 ^ (k + 1) = 0)
    exact this
  have mem : ∀ i < 3, ∀ k < ps.getD (19 + i) 0, (square i).inst ps [k] ∈ (ladderRegion.inst ps []).rows := by
    intro i hi k hk
    have hk' : k < (sq i).eval ps [] := by simpa [sq, P_eval] using hk
    simp only [ladderRegion, TRegion.inst, Many.eval, List.mem_append]
    match i, hi with
    | 0, _ => exact .inl (.inl (mem_range_one _ _ _ _ _ k hk'))
    | 1, _ => exact .inl (.inr (mem_range_one _ _ _ _ _ k hk'))
    | 2, _ => exact .inr (.inl (mem_range_one _ _ _ _ _ k hk'))
  refine ⟨fun i hi k hk => row i k (mem i hi k hk), fun j h1 h2 => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at h1 h2
  have hz : zeros.inst ps [] ∈ (ladderRegion.inst ps []).rows := by
    simp only [ladderRegion, TRegion.inst, Many.eval, List.mem_append]
    refine .inr (.inr ?_)
    have : ¬ (Ex.lt qlen taps).eval ps [] = 0 := by simp [Ex.eval, qlen, taps, P_eval]; omega
    simp only [this, ite_false]; exact mem_one _ _ _ _
  have := hr _ (by simpa [ladderRegion, TRegion.inst] using hz) (fresh + j)
    (by simp [zeros, TRow.inst, qlen, P_eval, Ex.eval]; omega)
    (by simp [zeros, TRow.inst, qlen, taps, P_eval, Ex.eval]; omega)
  simp only [zeros, TRow.inst, lin_L hd, lin_nil hd, List.foldr_cons, List.foldr_nil, me_eval hd] at this
  grind

theorem bound_of_check (seg : Nat → Seg) (h : (Line.Bind.template.piece ps).checkLinks seg = true) :
    Bound ps seg :=
  bound seg (Piece.linked_of_check h)

end bind

/-! ## The answers and the statement -/

section answers

open Line.Answers

/-- **The proposed answers.** For every table whose links satisfy
    `Line.answers` at `[static, weight]`, the correction lane's limbs are
    the static correction's (segment `0`) and the weight lane's the
    weight's (segment `1`). `hL` is discharged by `StructuredLinkCo`. -/
theorem answered (ps : List Nat) (seg : Nat → Seg) (hL : (Line.Answers.template.piece ps).Linked seg) :
    (∀ i < 5, seg 2 (8 * corr + i) = seg 0 (ps.getD 0 0 + i)) ∧
    ∀ i < 5, seg 2 (8 * weight + i) = seg 1 (ps.getD 1 0 + i) := by
  have hc := link_holds (ps := ps) (l := correction) (env := []) (hL _ (link_mem (l := correction.inst ps [])
    (by simp [Tmpl.piece, Line.Answers.template, Many.eval, TItem.inst]))) rfl rfl rfl
  have hw := link_holds (ps := ps) (l := weighted) (env := []) (hL _ (link_mem (l := weighted.inst ps [])
    (by simp [Tmpl.piece, Line.Answers.template, Many.eval, TItem.inst]))) rfl rfl rfl
  simp only [correction, weighted, TLink.inst, eval_ofNat] at hc hw
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hc _ (mem_range_one _ _ _ 5 _ i (by simpa using hi))
    simpa [pairInst, staticWord, P, Ex.eval] using this.symm
  · have := hw _ (mem_range_one _ _ _ 5 _ i (by simpa using hi))
    simpa [pairInst, weightWord, P, Ex.eval] using this.symm

end answers

section merge

open Line.Merge

variable {ps : List Nat}

theorem limb_eval (base : Nat) (e : Ex) (env : List Nat) :
    (limb base e).eval ps env = 8 * base + 8 * (e.eval ps env / 5) + e.eval ps env % 5 := by
  simp [limb, Ex.eval]

theorem merge_links (src dst : Nat) (hs : src = 0 ∧ dst = old ∨ src = 1 ∧ dst = fresh) (k : Nat)
    (hk : k < ((count + .lit (Bind.chunk - 1)) / .lit Bind.chunk).eval ps []) :
    (piece src dst).inst ps [k] ∈ (Line.Merge.template.piece ps).links := by
  refine link_mem ?_
  simp only [Tmpl.piece, Line.Merge.template, links, Many.eval, flatMap_single, List.mem_append, List.mem_map,
    List.mem_range]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨k, hk, rfl⟩
  · exact .inr ⟨k, hk, rfl⟩

/-- Pair `m` of the links from segment `src` into lanes `dst` holds. -/
theorem merge_pair (seg : Nat → Seg) (src dst : Nat) (hs : src = 0 ∧ dst = old ∨ src = 1 ∧ dst = fresh)
    (hL : (Line.Merge.template.piece ps).Linked seg) (m : Nat) (hm : m < 5 * ps.getD 0 0) :
    seg src (8 * out + 8 * (m / 5) + m % 5) = seg 2 (8 * dst + 8 * (m / 5) + m % 5) := by
  have hk : m / Bind.chunk < ((count + .lit (Bind.chunk - 1)) / .lit Bind.chunk).eval ps [] := by
    simp only [eval_div, count, width, P, Ex.eval, Bind.chunk]; omega
  have hi : m % Bind.chunk < (Ex.min (.lit Bind.chunk) (count - .lit Bind.chunk * .var 0)).eval ps [m / Bind.chunk] := by
    simp only [Ex.eval, eval_sub, count, width, P, List.getD_cons_zero]
    have := Nat.mod_lt m (show 0 < Bind.chunk by decide)
    have := Nat.div_add_mod m Bind.chunk
    simp only [Bind.chunk] at *
    simp only [Nat.min_def]; split <;> omega
  have := link_holds (hL _ (merge_links src dst hs _ hk)) rfl rfl rfl _ (by
    simp only [piece, TLink.inst]; rw [eval_range_one]; exact List.mem_map.2 ⟨m % Bind.chunk, List.mem_range.2 hi, rfl⟩)
  simp only [piece, pairInst, limb_eval, Ex.eval, List.getD_cons_zero, List.getD_cons_succ,
    Nat.div_add_mod m Bind.chunk] at this
  exact this

/-- **The claims of a merge.** For every table whose links satisfy
    `Line.Merge` at `[width]`, limb `k` of lane `old + j` of the merge's line
    (segment `2`) is limb `k` of lane `out + j` of segment `0`, and of lane
    `fresh + j` that of segment `1`, for `j < width`. `hL` is discharged by
    `StructuredLinkCo` on the key `cycle::publish` registers. -/
theorem merged (seg : Nat → Seg) (hL : (Line.Merge.template.piece ps).Linked seg) :
    ∀ j < ps.getD 0 0, ∀ k < 5,
      seg 2 (8 * old + 8 * j + k) = seg 0 (8 * out + 8 * j + k) ∧
      seg 2 (8 * fresh + 8 * j + k) = seg 1 (8 * out + 8 * j + k) := by
  intro j hj k hk
  have e1 : (5 * j + k) / 5 = j := by omega
  have e2 : (5 * j + k) % 5 = k := by omega
  have a := merge_pair seg 0 old (.inl ⟨rfl, rfl⟩) hL (5 * j + k) (by omega)
  have b := merge_pair seg 1 fresh (.inr ⟨rfl, rfl⟩) hL (5 * j + k) (by omega)
  rw [e1, e2] at a b
  exact ⟨a.symm, b.symm⟩

end merge

section publish

open Line.Publish

/-- **The statement of a Step or Join.** For every table whose statement
    words satisfy `Line.publish` at `[p0, kind, new, head, width]`: the kind
    word is the counter's `kind`, the five size words from `p0 + head - 5`
    are the counter's from `new`, and the carry's `5 width` words from
    `p0 + head` are the limbs of the folded claim's lanes. `hX` is
    discharged by the statement's binding of `dynamic_positions`. -/
theorem published (ps : List Nat) (seg : Nat → Seg) (x : Nat → UInt64)
    (hX : (Line.Publish.template.piece ps).Published seg x) :
    x (ps.getD 0 0) = seg 0 (ps.getD 1 0) ∧
    (∀ i < 5, x (ps.getD 0 0 + ps.getD 3 0 - 5 + i) = seg 0 (ps.getD 2 0 + i)) ∧
    ∀ j < ps.getD 4 0, ∀ k < 5, x (ps.getD 0 0 + ps.getD 3 0 + 5 * j + k) = seg 1 (8 * out + 8 * j + k) := by
  have pc := hX (counterT.inst ps []) (publish_mem (by simp [Tmpl.piece, Line.Publish.template, Many.eval, TItem.inst]))
  have pl := hX (lineT.inst ps []) (publish_mem (by simp [Tmpl.piece, Line.Publish.template, Many.eval, TItem.inst]))
  simp only [counterT, lineT, TPublish.inst, Publish.Holds, eval_ofNat] at pc pl
  refine ⟨?_, fun i hi => ?_, fun j hj k hk => ?_⟩
  · simpa [pairInst, p0, kindWord, P, Ex.eval] using pc _ (List.mem_append_left _ (mem_one _ _ _ _))
  · simpa [pairInst, p0, head, newWord, P, Ex.eval] using
      pc _ (List.mem_append_right _ (mem_range_one _ _ _ 5 _ i (by simpa using hi)))
  · have := pl _ (mem_range _ _ _ _ _ j (by simpa [width, P, Ex.eval] using hj)
      (mem_range_one _ _ _ 5 _ k (by simpa using hk)))
    simpa [pairInst, p0, head, P, Ex.eval] using this

/-- **The carried digests of a Step or Join statement.** For every table
    whose statement words satisfy `Line.publish` at
    `[p0, kind, new, head, width, tree, step, join, shared]`: the seven words
    after the kind word are the counter's from `step`, and with `tree` the
    next fourteen are the counter's from `join` and from `shared`. `hX` as
    in `published`. -/
theorem published_digests (ps : List Nat) (seg : Nat → Seg) (x : Nat → UInt64)
    (hX : (Line.Publish.template.piece ps).Published seg x) :
    (∀ m < 7, x (ps.getD 0 0 + 1 + m) = seg 0 (ps.getD 6 0 + m)) ∧
    (ps.getD 5 0 ≠ 0 → ∀ m < 7,
      x (ps.getD 0 0 + 8 + m) = seg 0 (ps.getD 7 0 + m) ∧ x (ps.getD 0 0 + 15 + m) = seg 0 (ps.getD 8 0 + m)) := by
  have pd := hX (digestT.inst ps []) (publish_mem (by simp [Tmpl.piece, Line.Publish.template, Many.eval, TItem.inst]))
  simp only [digestT, TPublish.inst, Publish.Holds, eval_ofNat] at pd
  refine ⟨fun m hm => ?_, fun ht m hm => ?_⟩
  · simpa [pairInst, p0, stepWord, P, Ex.eval] using
      pd _ (List.mem_append_left _ (mem_range_one _ _ _ 7 _ m (by simpa using hm)))
  · have ht' : tree.eval ps [] ≠ 0 := by simpa [tree, P, Ex.eval] using ht
    have hB : ∀ q ∈ Many.eval pairInst ps []
        ((Many.range 7 (.one (p0 + 8 + .var 0, joinWord + .var 0))).app
          (Many.range 7 (.one (p0 + 15 + .var 0, sharedWord + .var 0)))), x q.1 = seg 0 q.2 := by
      intro q hq
      refine pd q (List.mem_append_right _ ?_)
      simp only [Many.eval, ht', ite_false]
      simpa [Many.eval] using hq
    constructor
    · simpa [pairInst, p0, joinWord, P, Ex.eval] using
        hB _ (List.mem_append_left _ (mem_range_one _ _ _ 7 _ m (by simpa using hm)))
    · simpa [pairInst, p0, sharedWord, P, Ex.eval] using
        hB _ (List.mem_append_right _ (mem_range_one _ _ _ 7 _ m (by simpa using hm)))

end publish

section fixed

open Line.Fixed

/-- **What a key fixes in its counter segment.** For every reading of shift
    codes in which code `0` is the identity and every table whose word rows
    satisfy `Line.Fixed` at `[wordVars, base, words, d0, …, d6]`: the seven
    words from `base` are `d0, …, d6`, and every word from `words` below
    `2 ^ wordVars` is zero. `hW` is discharged by `StructuredWordCo` on the
    key `cycle_key::build` registers. -/
theorem fixed_words (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v) (ps : List Nat) (seg : Nat → Seg)
    (hW : (Line.Fixed.template.piece ps).WordsHold ops seg) :
    (∀ m < 7, seg 0 (ps.getD 1 0 + m) = UInt64.ofNat (ps.getD (3 + m) 0)) ∧
    ∀ m, ps.getD 2 0 ≤ m → m < 2 ^ ps.getD 0 0 → seg 0 m = 0 := by
  have hr := hW (Fixed.region.inst ps []) (word_mem (by simp [Tmpl.piece, Line.Fixed.template, Many.eval, TItem.inst]))
  simp only [Fixed.region, TWRegion.inst, WRegion.Holds, eval_ofNat] at hr
  refine ⟨fun m hm => ?_, fun m h1 h2 => ?_⟩
  · have := hr (fixed.inst ps [m]) (by
      simp only [Many.eval, List.mem_append]
      exact .inl (mem_range_one _ _ _ 7 _ m (by simpa using hm))) 0 (by simp [fixed, TWRow.inst])
      (by simp [fixed, TWRow.inst])
    simp only [fixed, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, Ex.eval,
      UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, Nat.zero_mul, Nat.zero_add, digest, baseWord, P,
      List.getD_cons_zero, eval_ofNat] at this
    have e := UInt64.xor_eq_zero_iff.mp this
    simpa using e.symm
  · have := hr (unused.inst ps [m - ps.getD 2 0]) (by
      simp only [Many.eval, List.mem_append]
      exact .inr (mem_range_one _ _ _ _ _ (m - ps.getD 2 0)
        (by simp only [Ex.eval, eval_sub, words, wordVars, P, List.getD_eq_getElem?_getD] at h1 h2 ⊢; omega)))
      0 (by simp [unused, TWRow.inst])
      (by simp [unused, TWRow.inst])
    simp only [unused, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, Ex.eval,
      UInt64.zero_xor, UInt64.and_zero, UInt64.xor_zero, Nat.zero_mul, Nat.zero_add, words, P,
      List.getD_cons_zero, eval_ofNat] at this
    rw [show ps.getD 2 0 + (m - ps.getD 2 0) = m by omega] at this
    simpa using this

end fixed

end Dsig.Sheetpan.LineSound
