-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabDiv
import Dsig.Tactics.StdAxioms
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# `Dsig.Compiler.SlabDivWide`: a 128-bit word pair divided by a word

`rows hi lo d b` and `mulRow d b` divide `2^64 hi + lo` by the word `d`, with quotient and remainder as advice, like
`Dsig.Compiler.SlabDiv.divW`. The quotient is a word exactly when `hi < d`, which also says that `d` is not 0. Where it
is none, quotient and remainder are 0 and the top bit of word `b` is set; so the rows have a witness for all operands
(`Dsig.Compiler.WRegion.Slab.wdiv_complete`) and a caller asks for that bit to be clear only where the division runs.

Eight words from `b`: the carries of `hi + ¬d + 1`, the quotient, the remainder, the two halves of quotient times `d`,
the carries of that product's low half and the remainder, the carries of its high half and the carry before it, and the
carries of remainder `+ ¬d + 1`. Eight AND rows and one multiplication row.

`Dsig.Compiler.SlabCall.Def.wdiv` is the definition a run computes the two advice words by.
-/

namespace Dsig.Compiler.SlabDivWide

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabDiv

set_option autoImplicit false

/-- Quotient and remainder of `2^64 hi + lo` by `d`; both 0 where the quotient is no word. -/
def wdivVal (hi lo d : BitVec 64) : BitVec 64 × BitVec 64 :=
  if hi.toNat < d.toNat then
    (BitVec.ofNat 64 ((2 ^ 64 * hi.toNat + lo.toNat) / d.toNat), BitVec.ofNat 64 ((2 ^ 64 * hi.toNat + lo.toNat) % d.toNat))
  else (0#64, 0#64)

/-- What the low half of quotient times `d`, and the remainder, sum to. -/
def lowSum (b : Nat) : SlabLin := ((SlabLin.word (b + 3)).xor (SlabLin.word (b + 2))).xor (sl1 (b + 5))

/-- What the high half and the carry before it sum to. -/
def highSum (b : Nat) : SlabLin := ((SlabLin.word (b + 4)).xor (sl1 (b + 6))).xor (sr63 (b + 5))

def rows (hi lo d b : Nat) : List SlabAndRow :=
  [carryRow (SlabLin.word hi) (SlabLin.word d).not (SlabLin.const 1#64) b,
   ⟨SlabLin.word (b + 1), topMask b, SlabLin.zero⟩,
   carryRow (SlabLin.word (b + 3)) (SlabLin.word (b + 2)) SlabLin.zero (b + 5),
   ⟨SlabLin.word lo, (topMask b).not, lowSum b⟩,
   carryRow (SlabLin.word (b + 4)) SlabLin.zero (sr63 (b + 5)) (b + 6),
   ⟨SlabLin.word hi, (topMask b).not, highSum b⟩,
   carryRow (SlabLin.word (b + 2)) (SlabLin.word d).not (SlabLin.const 1#64) (b + 7),
   ⟨sr63 (b + 7), (topMask b).not, SlabLin.zero⟩]

def mulRow (d b : Nat) : SlabMul64Row :=
  ⟨SlabLin.word (b + 1), SlabLin.word d, SlabLin.word (b + 3), SlabLin.word (b + 4)⟩

theorem shr63_bits (x : BitVec 64) : ∀ i, 0 < i → (x >>> 63).getLsbD i = false := by
  intro i hi
  rw [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem shr63_low (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x.getLsbD 63).toNat := by
  rw [BitVec.getLsbD_ushiftRight]

/-- The arithmetic of a division that runs: with `Q D = l + 2^64 h`, `l + R` and `h` with its carry are the dividend. -/
theorem div_of_sums {H L D Q R l h P : Nat} (hP : Q * D = P) (hD : D < 2 ^ 64) (hQ : Q < 2 ^ 64) (hl : l < 2 ^ 64)
    (hR : R < D) (hm : P = l + 2 ^ 64 * h) (e0 : (l + R) % 2 ^ 64 = L) (_ : h < 2 ^ 64)
    (e1 : (h + (if 2 ^ 64 ≤ l + R then 1 else 0)) % 2 ^ 64 = H) :
    Q = (2 ^ 64 * H + L) / D ∧ R = (2 ^ 64 * H + L) % D := by
  have hb : P ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := hP ▸ Nat.mul_le_mul (by omega) (by omega)
  have key : 2 ^ 64 * H + L = R + D * Q := by
    rw [Nat.mul_comm D Q, hP]
    split at e1 <;> omega
  have hD0 : 0 < D := by omega
  rw [key, Nat.add_mul_div_left _ _ hD0, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hR, Nat.mod_eq_of_lt hR]
  exact ⟨(Nat.zero_add _).symm, rfl⟩

theorem toNat_bool {b : Bool} {p : Prop} [Decidable p] (h : b.toNat = if p then 1 else 0) : b = decide p := by
  by_cases c : p
  · rw [ite_eq_left c] at h
    rw [decide_eq_true c]
    cases b <;> simp_all
  · rw [ite_eq_right c] at h
    rw [decide_eq_false c]
    cases b <;> simp_all

/-- **The rows are the division.** -/
theorem rows_sound {hi lo d b : Nat} {w : Nat → BitVec 64} (h : ∀ r ∈ rows hi lo d b, r.Sat w) (hm : (mulRow d b).Sat w) :
    w (b + 1) = (wdivVal (w hi) (w lo) (w d)).1 ∧ w (b + 2) = (wdivVal (w hi) (w lo) (w d)).2 ∧
      (w b).getLsbD 63 = decide ((w d).toNat ≤ (w hi).toNat) := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have c1 := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h1).1
  obtain ⟨c3, e3⟩ := carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h3
  have e5 := (carryRow_spec (fun i hi => by rw [eval_sr63]; exact shr63_bits _ i hi) h5).2
  have c7 := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h7).1
  rw [eval_word, eval_not, eval_word, eval_const, top_toNat, BitVec.toNat_not, show ((1#64).getLsbD 0).toNat = 1 from rfl] at c1 c7
  rw [eval_word, eval_word, eval_zero, top_toNat, show ((0#64).getLsbD 0).toNat = 0 from rfl] at c3
  rw [eval_word, eval_word, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl, BitVec.xor_zero] at e3
  rw [eval_word, eval_zero, eval_sr63, shr63_low, BitVec.xor_zero, BitVec.toNat_zero, ← BitVec.xor_assoc] at e5
  rw [SlabAndRow.Sat, eval_word, eval_zero, BitVec.xor_zero] at h2
  rw [SlabAndRow.Sat, eval_word, eval_not, lowSum, eval_xor, eval_xor, eval_word, eval_word, eval_sl1, BitVec.xor_eq_zero_iff] at h4
  rw [SlabAndRow.Sat, eval_word, eval_not, highSum, eval_xor, eval_xor, eval_word, eval_sl1, eval_sr63, BitVec.xor_eq_zero_iff] at h6
  rw [SlabAndRow.Sat, eval_sr63, eval_not, eval_zero, BitVec.xor_zero] at h8
  rw [mulRow, SlabMul64Row.Sat] at hm
  dsimp only at hm
  rw [eval_word, eval_word, eval_word, eval_word] at hm
  rw [← h4] at e3
  rw [← h6] at e5
  have bD := (w d).isLt; have bH := (w hi).isLt; have bL := (w lo).isLt; have bQ := (w (b + 1)).isLt
  have bR := (w (b + 2)).isLt; have bl := (w (b + 3)).isLt; have bh := (w (b + 4)).isLt
  have t1 := toNat_bool c1
  have t7 := toNat_bool c7
  have top : (w b).getLsbD 63 = decide ((w d).toNat ≤ (w hi).toNat) := by
    rw [t1]; exact decide_eq_decide.mpr (by omega)
  have mask := topMask_eval w b
  rw [top] at mask
  rw [mask] at h2 e3 e5 h8
  rw [← and_assoc]
  refine ⟨?_, top⟩
  unfold wdivVal
  by_cases c : (w d).toNat ≤ (w hi).toNat
  · rw [ite_eq_right (by omega)]
    rw [decide_eq_true c, ite_eq_left rfl] at h2 e3
    rw [BitVec.and_allOnes] at h2
    rw [BitVec.not_allOnes, BitVec.and_zero, BitVec.toNat_zero] at e3
    refine ⟨h2, BitVec.eq_of_toNat_eq ?_⟩
    rw [h2, BitVec.toNat_zero, Nat.zero_mul] at hm
    rw [BitVec.toNat_zero]
    omega
  · rw [ite_eq_left (by omega)]
    rw [decide_eq_false c, ite_eq_right Bool.false_ne_true, BitVec.not_zero, BitVec.and_allOnes] at e3 e5 h8
    have hR : (w (b + 2)).toNat < (w d).toNat := by
      have z := congrArg BitVec.toNat h8
      rw [top_toNat, t7, BitVec.toNat_zero] at z
      by_cases k : 2 ^ 64 ≤ (w (b + 2)).toNat + (2 ^ 64 - 1 - (w d).toNat) + 1
      · rw [decide_eq_true k] at z; cases z
      · omega
    rw [c3] at e5
    obtain ⟨q, r⟩ := div_of_sums (L := (w lo).toNat) (H := (w hi).toNat) rfl bD bQ bl hR hm (by omega) bh (by rw [e5]; rfl)
    have hr : (2 ^ 64 * (w hi).toNat + (w lo).toNat) % (w d).toNat < 2 ^ 64 := by omega
    constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> assumption

/-- What `Dsig.Compiler.SlabCall.Def.wdiv` computes from the words `[hi, lo, d]`. -/
def wdivRun : List (BitVec 64) → List (BitVec 64)
  | [hi, lo, d] => [(wdivVal hi lo d).1, (wdivVal hi lo d).2]
  | _ => []

/-- The division's rows are rows of `c`; its words start before the quotient's. -/
def wdivOk (c : SlabCircuit) (q r hi lo d : Nat) : Bool :=
  decide (1 ≤ q) && r == q + 1 && (rows hi lo d (q - 1)).all (c.andRows.contains ·) && c.mulRows.contains (mulRow d (q - 1))

theorem wdivOk_holds {c : SlabCircuit} {q r hi lo d : Nat} (h : wdivOk c q r hi lo d = true)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hs : c.Sat pubIo w) :
    [q, r].map w = wdivRun ([hi, lo, d].map w) := by
  unfold wdivOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, rfl⟩, hr⟩, hm⟩ := h
  obtain ⟨e1, e2, _⟩ := rows_sound (fun x hx => hs.2.2.1 x (List.mem_append.2 (.inr (hr x hx)))) (hs.2.2.2.1 _ hm)
  rw [show q - 1 + 1 = q by omega] at e1
  rw [show q - 1 + 2 = q + 1 by omega] at e2
  simp only [List.map_cons, List.map_nil, wdivRun, e1, e2]

/-- Exact membership in the flat rows. Shared by both division widths. The
thunk lets schedules and orders with no division avoid building either set. -/
structure RowLookup where
  row : SlabAndRow → Bool
  mul : SlabMul64Row → Bool

deriving instance Hashable for SlabShiftOp, SlabLin, SlabAndRow, SlabMul64Row

def lookup (c : SlabCircuit) : Thunk RowLookup :=
  ⟨fun _ => ⟨c.andRows.contains, c.mulRows.contains⟩⟩

private def indexed (c : SlabCircuit) : Thunk RowLookup :=
  ⟨fun _ =>
    let rs := Std.HashSet.ofList c.andRows
    let ms := Std.HashSet.ofList c.mulRows
    ⟨rs.contains, ms.contains⟩⟩

@[csimp] theorem lookup_eq : lookup = indexed := by
  funext c
  unfold lookup indexed
  congr 1
  funext u
  congr 1 <;> funext x <;> simp only [Std.HashSet.contains_ofList]

def wideOk (ix : RowLookup) (q r hi lo d : Nat) : Bool :=
  decide (1 ≤ q) && r == q + 1 && (rows hi lo d (q - 1)).all ix.row && ix.mul (mulRow d (q - 1))

theorem wideOk_eq (c : SlabCircuit) : wideOk (lookup c).get = wdivOk c := rfl

/-- The divisions of `c` that `wdivOk` accepts: quotient, remainder, dividend and divisor words. Found from the two rows
that mask the dividend's halves, which name their division's first word. -/
def divisionsWith (c : SlabCircuit) (ix : Thunk RowLookup) : Array (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut los : Std.HashMap Nat Nat := {}
  let mut his : Std.HashMap Nat Nat := {}
  for r in c.andRows do
    match r.a.terms, r.b.terms, r.c.terms with
    | [(x, _)], [(b, _)], _ :: _ :: _ =>
      if r.b == (topMask b).not then
        if r.c == lowSum b then los := los.insert b x
        else if r.c == highSum b then his := his.insert b x
    | _, _, _ => pure ()
  let mut out := #[]
  for m in c.mulRows do
    match m.lhs.terms, m.rhs.terms with
    | [(q, _)], [(d, _)] =>
      match his[q - 1]?, los[q - 1]? with
      | some hi, some lo => if wideOk ix.get q (q + 1) hi lo d then out := out.push (q, q + 1, hi, lo, d)
      | _, _ => pure ()
    | _, _ => pure ()
  return out

def divisions (c : SlabCircuit) := divisionsWith c (lookup c)

#assert_std_axioms rows_sound wdivOk_holds wideOk_eq lookup_eq

end Dsig.Compiler.SlabDivWide
