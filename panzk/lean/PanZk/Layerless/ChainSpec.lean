import PanZk.Layerless.ChainProg
import PanZk.Layerless.ChainMath

/-!
# `PanZk.Layerless.ChainSpec` — what the block's bound words compute

For every final environment `E` that satisfies the block's bound words (`ChainWords.Sat`), the
statements of each phase of `ChainProg.blockProg` as numbers of the call's and the state's words:

* `expProg_spec`: the next anchor time, the sign of the next drift `δ = t - b`, the numerator
  `|δ| · 2^16` of hint `Q`, the hint's check, and the exponent's magnitude once the hint is the
  quotient.
* `targetProg_spec`: the next required target is `ChainMath.tgtN` of the sign and the magnitude.

The other phases are in `ChainWorkSpec`.

The ranges each needs are hypotheses; `ChainCell` discharges them from the encoding of the state
and the call.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Layerless.ChainWords
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-! ## Bits and words -/

section Bits

variable (E : List W)

theorem ev_notLower (x y : BExp) :
    (BExp.cmp .NotLower x y).eval E = boolWord (decide (nv E y ≤ nv E x)) := by
  simp only [ev_cmp, wordCmp]
  congr 1
  unfold nv
  by_cases h : (x.eval E).toNat < (y.eval E).toNat <;> simp [h] <;> omega

theorem ev_lower (x y : BExp) :
    (BExp.cmp .Lower x y).eval E = boolWord (decide (nv E x < nv E y)) := rfl

theorem ev_equal (x y : BExp) :
    (BExp.cmp .Equal x y).eval E = boolWord (decide (nv E x = nv E y)) := by
  rw [ev_cmp, cmp_equal]; rfl

theorem ev_notEqual (x y : BExp) :
    (BExp.cmp .NotEqual x y).eval E = boolWord (decide (nv E x ≠ nv E y)) := by
  have e : (x.eval E != y.eval E) = decide (nv E x ≠ nv E y) := by
    by_cases h : x.eval E = y.eval E
    · simp [h, nv]
    · have h' : (x.eval E).toNat ≠ (y.eval E).toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      simp [h, h', nv]
  simp only [ev_cmp, wordCmp, e]

theorem ev_bitAnd {x y : BExp} {β γ : Bool} (hx : x.eval E = boolWord β)
    (hy : y.eval E = boolWord γ) : (BExp.op .And x y).eval E = boolWord (β && γ) := by
  rw [ev_and, hx, hy, and_bits]

theorem ev_bitOr {x y : BExp} {β γ : Bool} (hx : x.eval E = boolWord β)
    (hy : y.eval E = boolWord γ) : (BExp.op .Or x y).eval E = boolWord (β || γ) := by
  rw [ev_or, hx, hy, or_bits]

theorem ev_bitNot {x : BExp} {β : Bool} (hx : x.eval E = boolWord β) :
    (BExp.op .Xor x (.lit 1)).eval E = boolWord !β := by
  rw [ev_xor, hx]; exact not_bit β

theorem nv_lit' (n : Nat) (h : n < 2 ^ 64) : nv E (.lit n) = n := nv_lit E n h

theorem valL_two (a b : BExp) : valL E [a, b] = nv E a + 2 ^ 64 * nv E b := by
  simp [valL]

theorem valL_one (a : BExp) : valL E [a] = nv E a := by
  simp [valL]

theorem list_two {α : Type} (l : List α) (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem list_three {α : Type} (l : List α) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

end Bits

/-! ## The exponent -/

/-- The value of two operand words, low first. -/
def opv (E : List W) (i : Nat) : Nat := nv E (o i) + 2 ^ 64 * nv E (o (i + 1))

/-- The next anchor time: the block's time for the first block, the anchor's after. -/
def aTOf (E : List W) : Nat :=
  if nv E (c Cell.count) = 0 then nv E (o Op.time) else nv E (c Cell.anchorTime)

/-- The time the next state's schedule puts the next block's parent at. -/
def bOf (E : List W) : Nat := aTOf E + nv E (c Cell.spacing) * nv E (c Cell.count)

/-- `|δ|` for the next drift `δ = t - b`. -/
def dOf (E : List W) : Nat :=
  if bOf E ≤ nv E (o Op.time) then nv E (o Op.time) - bOf E else bOf E - nv E (o Op.time)

/-- The ranges the exponent's words are exact in. -/
structure ExpRange (E : List W) : Prop where
  t : nv E (o Op.time) < 2 ^ 62
  aT : nv E (c Cell.anchorTime) < 2 ^ 62
  n : nv E (c Cell.count) < 2 ^ 32
  sp : nv E (c Cell.spacing) < 2 ^ 30
  hl0 : 1 ≤ nv E (c Cell.halflife)
  hl : nv E (c Cell.halflife) < 2 ^ 32

theorem dOf_lt (E : List W) (r : ExpRange E) : dOf E < 2 ^ 63 := by
  have h1 : nv E (c Cell.spacing) * nv E (c Cell.count) < 2 ^ 62 := by
    calc nv E (c Cell.spacing) * nv E (c Cell.count) < 2 ^ 30 * 2 ^ 32 :=
          Nat.mul_lt_mul'' r.sp r.n
      _ = 2 ^ 62 := by decide
  have := r.t
  have := r.aT
  unfold dOf bOf aTOf
  split <;> split <;> omega

/-- **The exponent's words.** In every environment that satisfies them, within the ranges: the
next anchor time; the sign of the next drift; `|δ| · 2^16` as the hint's numerator; the hint's
check is `Q · halflife ≤ |δ| · 2^16 < Q · halflife + halflife`; and once it holds, the magnitude
is `Q`, plus one for a negative drift whose `|δ| · 2^16` the halflife does not divide. -/
theorem expProg_spec (E : List W) (r : ExpRange E) :
    Holds E expProg fun x =>
      nv E x.aT = aTOf E ∧ x.pos.eval E = boolWord (decide (bOf E ≤ nv E (o Op.time))) ∧
      valL E x.nq = dOf E * 65536 ∧
      x.okQ.eval E = boolWord (decide (opv E Op.hintQ * nv E (c Cell.halflife) ≤ dOf E * 65536 ∧
        dOf E * 65536 < opv E Op.hintQ * nv E (c Cell.halflife) + nv E (c Cell.halflife))) ∧
      (opv E Op.hintQ = dOf E * 65536 / nv E (c Cell.halflife) →
        nv E x.m0 + 2 ^ 64 * nv E x.m1 = dOf E * 65536 / nv E (c Cell.halflife) +
          (if ¬ bOf E ≤ nv E (o Op.time) ∧ dOf E * 65536 % nv E (c Cell.halflife) ≠ 0
            then 1 else 0)) := by
  have hd := dOf_lt E r
  have hsn : nv E (c Cell.count) * nv E (c Cell.spacing) < 2 ^ 62 := by
    calc nv E (c Cell.count) * nv E (c Cell.spacing) < 2 ^ 32 * 2 ^ 30 :=
          Nat.mul_lt_mul'' r.n r.sp
      _ = 2 ^ 62 := by decide
  refine Holds.emit_bind fun aT haT => Holds.emit_bind fun sn hsn' =>
    Holds.emit_bind fun b hb => Holds.emit_bind fun pos hpos => Holds.emit_bind fun d hdd =>
    Holds.emit_bind fun nl hnl => Holds.emit_bind fun nh hnh => ?_
  have eaT : nv E aT = aTOf E := by
    rw [nv_eq E haT, nv_sel E _ _ _ _ (ev_equal E _ _), nv_lit E 0 (by decide)]
    simp [aTOf]
  have esn : nv E sn = nv E (c Cell.count) * nv E (c Cell.spacing) := by
    rw [nv_eq E hsn', nv_mulN E 32 _ _ r.n (by omega)]
  have eb : nv E b = bOf E := by
    have : aTOf E < 2 ^ 62 := by unfold aTOf; have := r.t; have := r.aT; split <;> omega
    rw [nv_eq E hb, nv_add, eaT, esn, bOf, Nat.mul_comm (nv E (c Cell.spacing))]
    exact Nat.mod_eq_of_lt (by omega)
  have epos : pos.eval E = boolWord (decide (bOf E ≤ nv E (o Op.time))) := by
    rw [hpos, ev_notLower, eb]
  have ed : nv E d = dOf E := by
    rw [nv_eq E hdd, nv_sel E _ _ _ _ epos, nv_sub, nv_sub, eb]
    unfold dOf
    have := nv_lt E (o Op.time)
    have : bOf E < 2 ^ 64 := by rw [← eb]; exact nv_lt E b
    by_cases hbt : bOf E ≤ nv E (o Op.time)
    · simp only [hbt, decide_true, ↓reduceIte]; omega
    · simp only [hbt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have enl : nv E nl = dOf E * 65536 % 2 ^ 64 := by rw [nv_eq E hnl, nv_shl, ed]
  have enh : nv E nh = dOf E / 2 ^ 48 := by rw [nv_eq E hnh, nv_shr, ed]
  have eN : valL E [nl, nh] = dOf E * 65536 := by
    rw [valL_two, enl, enh]; omega
  have hHL := r.hl
  refine Holds.bind_ (rowN_spec E 32 [o Op.hintQ, o (Op.hintQ + 1)] (c Cell.halflife) hHL
    (Nat.le_refl _)) fun pq ⟨epq, lpq⟩ => ?_
  rw [valL_two] at epq
  refine Holds.bind_ (divBit_spec E pq [c Cell.halflife] [nl, nh] (by simp [lpq])
    (by simp [lpq])) fun okQ eokQ => ?_
  rw [epq, eN, valL_one] at eokQ
  refine Holds.emit_bind fun inc hinc => ?_
  obtain ⟨p0, p1, p2, rfl⟩ := list_three pq (by simpa using lpq)
  have eeq := eqL_eval E [p0, p1, p2] [nl, nh, .lit 0] rfl
  have einc : inc.eval E = boolWord (decide (¬ bOf E ≤ nv E (o Op.time) ∧
      opv E Op.hintQ * nv E (c Cell.halflife) ≠ dOf E * 65536)) := by
    rw [hinc, ev_bitAnd E (ev_bitNot E epos) (ev_bitNot E eeq)]
    congr 1
    have v3 : valL E [nl, nh, .lit 0] = dOf E * 65536 := by
      have := eN; simp only [valL, nv_lit E 0 (by decide)] at this ⊢; omega
    rw [v3, epq]
    by_cases h1 : bOf E ≤ nv E (o Op.time) <;>
      by_cases h2 : opv E Op.hintQ * nv E (c Cell.halflife) = dOf E * 65536 <;> simp [h1, h2, opv]
  have hinc1 : nv E inc ≤ 1 := by rw [nv_bit E inc _ einc]; split <;> omega
  refine Holds.bind_ (addL_spec E [o Op.hintQ, o (Op.hintQ + 1)] [inc, .lit 0] (.lit 0) rfl
    (by rw [nv_lit E 0 (by decide)]; omega)) fun m ⟨em, _, lm⟩ => Holds.pure_ ?_
  obtain ⟨m0, m1, hm⟩ := list_two m.1 (by simpa using lm)
  refine ⟨eaT, epos, eN, eokQ, fun hq => ?_⟩
  show nv E (wd m.1 0) + 2 ^ 64 * nv E (wd m.1 1) = _
  rw [hm] at em
  rw [hm]
  simp only [wd, List.getD_cons_zero, List.getD_cons_succ]
  simp only [valL, nv_lit E 0 (by decide), Nat.mul_zero, Nat.add_zero, List.length_cons,
    List.length_nil] at em
  have hpos1 : 0 < nv E (c Cell.halflife) := r.hl0
  have hne : opv E Op.hintQ * nv E (c Cell.halflife) ≠ dOf E * 65536 ↔
      dOf E * 65536 % nv E (c Cell.halflife) ≠ 0 := by
    have := Nat.div_add_mod (dOf E * 65536) (nv E (c Cell.halflife))
    rw [hq]
    constructor
    · intro h h0; apply h; rw [h0, Nat.add_zero] at this; rw [Nat.mul_comm]; exact this
    · intro h h0; apply h; rw [Nat.mul_comm] at h0; omega
  have einc' : nv E inc = if ¬ bOf E ≤ nv E (o Op.time) ∧ dOf E * 65536 % nv E (c Cell.halflife) ≠ 0
      then 1 else 0 := by
    rw [nv_bit E inc _ einc]
    by_cases h1 : bOf E ≤ nv E (o Op.time)
    · simp [h1]
    · by_cases h2 : dOf E * 65536 % nv E (c Cell.halflife) = 0
      · have : ¬ (opv E Op.hintQ * nv E (c Cell.halflife) ≠ dOf E * 65536) :=
          fun h => hne.mp h h2
        simp [h1, h2, this]
      · simp [h1, h2, hne.mpr h2]
  rw [einc'] at em
  have hQ : opv E Op.hintQ < 2 ^ 79 := by
    rw [hq]
    have : dOf E * 65536 < 2 ^ 79 := by omega
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
  rw [← hq]
  unfold opv at hQ ⊢
  split at em <;> split <;> omega

#assert_std_axioms expProg_spec

/-! ## The target -/

theorem nv_mask' (E : List W) (a : BExp) (k mask : Nat) (hk : k ≤ 64) (hm : mask = 2 ^ k - 1) :
    nv E (.op .And a (.lit mask)) = nv E a % 2 ^ k := by
  subst hm; exact nv_mask E a k hk

/-- The cubic's sum stays below `2 ^ 64` for every fraction below `2 ^ 16`. -/
theorem cubic_lt (f : Nat) (hf : f < 65536) :
    f * A1 + A2 * (f * f) + A3 * (f * (f * f)) + 2 ^ 47 < 2 ^ 64 := by
  have h1 : f * A1 ≤ 65535 * A1 := Nat.mul_le_mul_right _ (by omega)
  have h2 : f * f ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : f * (f * f) ≤ 65535 * (65535 * 65535) := Nat.mul_le_mul (by omega) h2
  have h2' : A2 * (f * f) ≤ A2 * (65535 * 65535) := Nat.mul_le_mul_left _ h2
  have h3' : A3 * (f * (f * f)) ≤ A3 * (65535 * (65535 * 65535)) := Nat.mul_le_mul_left _ h3
  have : 65535 * A1 + A2 * (65535 * 65535) + A3 * (65535 * (65535 * 65535)) + 2 ^ 47 < 2 ^ 64 := by
    decide +kernel
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2') h3')
    (Nat.le_refl _)) this

theorem poly_eq (f : Nat) :
    (f * A1 + A2 * (f * f) + A3 * (f * (f * f)) + 2 ^ 47) / 2 ^ 48 = ChainBlock.asertPoly f := by
  unfold ChainBlock.asertPoly A1 A2 A3
  congr 1
  grind

/-- The ranges the target's words are exact in. -/
structure TgtRange (E : List W) : Prop where
  lo : 1 ≤ nv E (c Cell.minTarget)
  lohi : nv E (c Cell.minTarget) ≤ nv E (c Cell.maxTarget)

/-- **The target's words.** For a sign bit `β` and a magnitude `m = m0 + 2^64 m1` below `2^80`,
at least `1` for a negative drift, the target is `ChainMath.tgtN β m` of the anchor target and the
bounds. -/
theorem targetProg_spec (E : List W) (r : TgtRange E) (pos m0 m1 : BExp) (β : Bool)
    (hpos : pos.eval E = boolWord β) (hm : nv E m0 + 2 ^ 64 * nv E m1 < 2 ^ 80)
    (hm1 : β = false → 1 ≤ nv E m0 + 2 ^ 64 * nv E m1) :
    Holds E (targetProg pos m0 m1) fun req =>
      nv E req = ChainMath.tgtN β (nv E m0 + 2 ^ 64 * nv E m1) (nv E (c Cell.anchorTarget))
        (nv E (c Cell.minTarget)) (nv E (c Cell.maxTarget)) := by
  generalize hmv : nv E m0 + 2 ^ 64 * nv E m1 = m at hm hm1
  have h0 := nv_lt E m0
  have z : nv E (.lit 0) = 0 := nv_lit E 0 (by decide)
  refine Holds.emit_bind fun satP hsatP => Holds.emit_bind fun satN hsatN =>
    Holds.emit_bind fun fr hfr => Holds.emit_bind fun f2 hf2 => Holds.emit_bind fun f3 hf3 =>
    Holds.emit_bind fun poly hpoly => Holds.emit_bind fun factor hfactor => ?_
  have esatP : satP.eval E = boolWord (decide (2 ^ 22 ≤ m)) := by
    rw [hsatP, ev_bitOr E (ev_notEqual E _ _) (ev_notLower E _ _), z, nv_lit E _ (by decide)]
    congr 1
    by_cases h1 : nv E m1 = 0 <;> simp [h1] <;> omega
  have esatN : satN.eval E = boolWord (decide (127 * 65536 < m)) := by
    rw [hsatN, ev_bitOr E (ev_notEqual E _ _) (ev_lower E _ _), z, nv_lit E _ (by decide)]
    congr 1
    by_cases h1 : nv E m1 = 0 <;> simp [h1] <;> omega
  have efr : nv E fr = ChainMath.fracOf β m := by
    rw [nv_eq E hfr, nv_sel E _ _ _ _ hpos, nv_mask' E _ 16 _ (by decide) (by decide),
      nv_mask' E _ 16 _ (by decide) (by decide), nv_sub, z]
    unfold ChainMath.fracOf
    cases β <;> simp <;> omega
  have hfr : nv E fr < 65536 := by
    rw [efr]; unfold ChainMath.fracOf; split <;> omega
  have ef2 : nv E f2 = nv E fr * nv E fr := by
    rw [nv_eq E hf2, nv_mulN E 16 _ _ hfr (by
      have := Nat.mul_lt_mul'' hfr hfr; omega)]
  have ef3 : nv E f3 = nv E fr * (nv E fr * nv E fr) := by
    have : nv E fr * (nv E fr * nv E fr) < 2 ^ 64 := by
      have := Nat.mul_lt_mul'' hfr (Nat.mul_lt_mul'' hfr hfr); omega
    rw [nv_eq E hf3, nv_mulN E 16 _ _ hfr (by rw [ef2]; exact this), ef2]
  have hc := cubic_lt (nv E fr) hfr
  have eA1 : nv E (mulN 16 fr (.lit A1)) = nv E fr * A1 := by
    rw [nv_mulN E 16 _ _ hfr (by rw [nv_lit E A1 (by decide)]; omega), nv_lit E A1 (by decide)]
  have eA2 : nv E (mulN 30 (.lit A2) f2) = A2 * (nv E fr * nv E fr) := by
    rw [nv_mulN E 30 _ _ (by rw [nv_lit E A2 (by decide)]; decide)
      (by rw [nv_lit E A2 (by decide), ef2]; omega), nv_lit E A2 (by decide), ef2]
  have eA3 : nv E (mulN 13 (.lit A3) f3) = A3 * (nv E fr * (nv E fr * nv E fr)) := by
    rw [nv_mulN E 13 _ _ (by rw [nv_lit E A3 (by decide)]; decide)
      (by rw [nv_lit E A3 (by decide), ef3]; omega), nv_lit E A3 (by decide), ef3]
  have epoly : nv E poly = ChainBlock.asertPoly (nv E fr) := by
    rw [nv_eq E hpoly, nv_shr, nv_add, nv_add, nv_add, eA1, eA2, eA3, nv_lit E _ (by decide),
      ← poly_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpl : ChainBlock.asertPoly (nv E fr) < 65536 := by
    rw [← poly_eq]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have efac : nv E factor = 65536 + ChainBlock.asertPoly (nv E fr) := by
    rw [nv_eq E hfactor, nv_add, nv_lit E _ (by decide), epoly]; omega
  have hfac : nv E factor < 2 ^ 17 := by rw [efac]; omega
  have hbase := nv_lt E (c Cell.anchorTarget)
  refine Holds.bind_ (mulWide_spec E 0 17 factor (c Cell.anchorTarget) (by decide))
    fun ⟨x0, x1⟩ ⟨ex, bx⟩ => ?_
  simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hfac] at ex bx
  rw [Nat.mul_comm (nv E factor)] at ex
  generalize hsc : nv E (c Cell.anchorTarget) * nv E factor / 65536 = sc
  have hX : nv E (c Cell.anchorTarget) * nv E factor < 2 ^ 81 := by
    have := Nat.mul_lt_mul'' hbase hfac; omega
  refine Holds.emit_bind fun scLo hscLo => Holds.emit_bind fun scHi hscHi =>
    Holds.emit_bind fun sP hsP => ?_
  have esc : nv E scLo + 2 ^ 64 * nv E scHi = sc := by
    rw [nv_eq E hscLo, nv_eq E hscHi, nv_add, nv_shr, nv_shl, nv_shr, ← hsc]
    have := nv_lt E x0
    omega
  have hsc65 : sc < 2 ^ 65 := by omega
  have esP : nv E sP = nv E m0 / 65536 % 64 := by
    rw [nv_eq E hsP, nv_mask' E _ 6 _ (by decide) (by decide), nv_shr]
  refine Holds.bind_ (shrB_spec E sP 6 (c Cell.maxTarget)) fun mx emx =>
    Holds.bind_ (shlB_spec E sP 6 scLo) fun up eup =>
    Holds.emit_bind fun posRes hposRes => Holds.emit_bind fun sN hsN => ?_
  have hsP64 : nv E sP % 2 ^ 6 = nv E sP := Nat.mod_eq_of_lt (by rw [esP]; omega)
  rw [hsP64] at emx eup
  have eposR : nv E posRes = if 2 ^ 22 ≤ m ∨ nv E scHi ≠ 0 ∨ nv E mx < nv E scLo
      then nv E (c Cell.maxTarget) else nv E up := by
    rw [nv_eq E hposRes, nv_sel E _ _ _ _ (ev_bitOr E esatP
      (ev_bitOr E (ev_notEqual E _ _) (ev_lower E _ _))), z]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  have esN : nv E sN = nv E m0 / 65536 + (if nv E m0 % 65536 = 0 then 0 else 1) := by
    rw [nv_eq E hsN, nv_add, nv_shr, nv_bit E _ _ (ev_notEqual E _ _),
      nv_mask' E _ 16 _ (by decide) (by decide), z]
    split <;> split <;> simp_all <;> omega
  refine Holds.bind_ (shr2B_spec E sN 7 (scLo, scHi) (by decide)) fun ⟨dn, dh⟩ edn => ?_
  simp only at edn
  rw [esc] at edn
  refine Holds.emit_bind fun negRes hnegRes => Holds.emit_bind fun shifted hshifted =>
    Holds.mono (Holds.emit_ _) fun req hreq => ?_
  have enegR : nv E negRes = if 127 * 65536 < m then 0 else nv E dn := by
    rw [nv_eq E hnegRes, nv_sel E _ _ _ _ esatN, z]
    try simp only [decide_eq_true_eq]
  have eshift : nv E shifted = if β then nv E posRes else nv E negRes := by
    rw [nv_eq E hshifted, nv_sel E _ _ _ _ hpos]
  have ereq : nv E req = ChainBlock.clampN (nv E shifted) (nv E (c Cell.minTarget))
      (nv E (c Cell.maxTarget)) := by
    rw [nv_eq E hreq, nv_sel E _ _ _ _ (ev_lower E _ _), nv_sel E _ _ _ _ (ev_lower E _ _)]
    have := r.lohi
    unfold ChainBlock.clampN
    by_cases h1 : nv E shifted < nv E (c Cell.minTarget) <;>
      by_cases h2 : nv E (c Cell.maxTarget) < nv E shifted <;> simp [h1, h2] <;> omega
  rw [ereq, eshift]
  unfold ChainMath.tgtN
  dsimp only
  rw [← efr, ← efac, hsc]
  congr 1
  cases β
  · -- a negative drift
    have hm1' := hm1 rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [enegR]
    by_cases hs : 127 * 65536 < m
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hm0 : nv E m0 = m := by omega
      have hsN : nv E sN = m / 65536 + (if m % 65536 = 0 then 0 else 1) := by rw [esN, hm0]
      have hsN128 : nv E sN % 2 ^ 7 = nv E sN := Nat.mod_eq_of_lt (by rw [hsN]; split <;> omega)
      rw [hsN128, hsN] at edn
      have hge : 1 ≤ m / 65536 + (if m % 65536 = 0 then 0 else 1) := by split <;> omega
      have hlt : sc / 2 ^ (m / 65536 + (if m % 65536 = 0 then 0 else 1)) < 2 ^ 64 := by
        have : sc / 2 ^ (m / 65536 + (if m % 65536 = 0 then 0 else 1)) ≤ sc / 2 ^ 1 :=
          Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hge) (by decide)
        omega
      have := nv_lt E dn
      omega
  · -- a drift that is not negative
    simp only [↓reduceIte]
    rw [eposR]
    by_cases hs : 2 ^ 22 ≤ m
    · simp [hs]
    · simp only [hs, false_or, ↓reduceIte]
      have hm0 : nv E m0 = m := by omega
      have hsv : nv E sP = m / 65536 := by rw [esP, hm0]; omega
      rw [hsv] at emx eup
      have hmx := nv_lt E (c Cell.maxTarget)
      have hp := Nat.two_pow_pos (m / 65536)
      by_cases hb : nv E (c Cell.maxTarget) / 2 ^ (m / 65536) < sc
      · rw [ifT hb]
        apply ifT
        by_cases h0 : nv E scHi = 0
        · right; rw [emx]; omega
        · left; exact h0
      · rw [ifF hb]
        have hsc' : sc ≤ nv E (c Cell.maxTarget) / 2 ^ (m / 65536) := by omega
        have hz : nv E scHi = 0 := by
          have : nv E (c Cell.maxTarget) / 2 ^ (m / 65536) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hmx
          omega
        rw [ifF (by rw [emx]; omega), eup]
        have hle : sc * 2 ^ (m / 65536) ≤ nv E (c Cell.maxTarget) :=
          (Nat.le_div_iff_mul_le hp).mp hsc'
        rw [show nv E scLo = sc by omega]
        exact Nat.mod_eq_of_lt (by omega)


#assert_std_axioms expProg_spec targetProg_spec

end PanZk.Layerless.ChainProg
