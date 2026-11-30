import Dsig.Emit.P256.EcdsaBus

/-! # The ladder of `ecdsaDescriptor`

Row `2t + 1` is the addition of Shamir step `t` and row `2t + 2` the doubling of step `t + 1`.
`ladder` shows by induction on `t` that the output of row `2t + 1` stands for
`C.shamir K G Q (G + Q) b1 b2 (t + 1)`, where `b1 b`, `b2 b` are the selector bits that row
`2(K - 1 - b) + 1` used, and that its accumulators hold the limbs of the scalars those bits
spell (`topVal`). No group law is used: each row is one application of `C.pointAdd` in the
order `C.shamir` applies it.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

namespace ECfg

variable {c : ECfg} {pub w : TableAssignment}

/-! ## Splitting the chain tuples -/

theorem append5 {a b c d e a' b' c' d' e' : List Int} (h : a ++ b ++ c ++ d ++ e = a' ++ b' ++ c' ++ d' ++ e')
    (ha : a.length = a'.length) (hb : b.length = b'.length) (hc : c.length = c'.length)
    (hd : d.length = d'.length) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [ha, hb, hc, hd])
  obtain ⟨h3, h4, h5, h6⟩ := append4 h1 ha hb hc
  exact ⟨h3, h4, h5, h6, h2⟩

theorem len_limbs (ν : String → Int) (nm : String) (L : Nat) : ((limbCols nm L).map ν).length = L := by
  simp [limbCols]

theorem len_ua (ν : String → Int) (nm : String) : ((c.uaCols nm).map ν).length = c.UL := by
  simp [uaCols]

theorem pop_push {ν ν' : String → Int} (h : c.popVals ν = c.pushVals ν') :
    ν "inf1" = ν' "inf3" ∧ (limbCols "x1" c.L).map ν = (limbCols "x3" c.L).map ν' ∧
    (limbCols "y1" c.L).map ν = (limbCols "y3" c.L).map ν' ∧
    (c.uaCols "ua").map ν = (c.uaCols "uan").map ν' ∧ (c.uaCols "ub").map ν = (c.uaCols "ubn").map ν' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := append5 h rfl (by rw [len_limbs, len_limbs]) (by rw [len_limbs, len_limbs])
    (by rw [len_ua, len_ua])
  simp only [List.cons.injEq, and_true] at h1
  exact ⟨h1, h2, h3, h4, h5⟩

theorem pop_seed {ν : String → Int} (h : c.popVals ν = c.seedVals) :
    ν "inf1" = 1 ∧ (limbCols "x1" c.L).map ν = List.replicate c.L 0 ∧
    (limbCols "y1" c.L).map ν = List.replicate c.L 0 ∧
    (c.uaCols "ua").map ν = List.replicate c.UL 0 ∧ (c.uaCols "ub").map ν = List.replicate c.UL 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := append5 h rfl (by rw [len_limbs, List.length_replicate])
    (by rw [len_limbs, List.length_replicate]) (by rw [len_ua, List.length_replicate])
  simp only [List.cons.injEq, and_true] at h1
  exact ⟨h1, h2, h3, h4, h5⟩

theorem ok_of_eq_x3 (hwf : c.WF) (h : Sat (ecdsaDescriptor c) pub w) {r r' : Nat} (hr' : r' < c.rows)
    {a b : String} (hb : b = "x3" ∨ b = "y3")
    (he : (limbCols a c.L).map (E c pub w r) = (limbCols b c.L).map (E c pub w r')) :
    (c.num a).Ok (E c pub w r) := by
  intro k hk
  have hm : E c pub w r k ∈ (limbCols b c.L).map (E c pub w r') := he ▸ List.mem_map_of_mem hk
  obtain ⟨k', hk', e⟩ := List.mem_map.mp hm
  have hbas := c.ec_basics hwf (E_range r') (ec_gatesZ h hr') (ec_range hwf h hr')
  rw [← e]
  rcases hb with rfl | rfl
  · exact hbas.x3 k' hk'
  · exact hbas.y3 k' hk'

theorem ok_zeros {ν : String → Int} {nm : String} (h : (limbCols nm c.L).map ν = List.replicate c.L 0) :
    (c.num nm).Ok ν := by
  intro k hk
  have hm : ν k ∈ List.replicate c.L 0 := h ▸ List.mem_map_of_mem hk
  rw [(List.mem_replicate.mp hm).2]
  exact ⟨Int.le_refl _, Int.natCast_nonneg _⟩

theorem val_eq {ν ν' : String → Int} {a b : String} (h : (limbCols a c.L).map ν = (limbCols b c.L).map ν') :
    c.val ν a = c.val ν' b := by
  unfold val; rw [h]

/-! ## Row kinds -/

theorem kinds_bits (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) :
    (E c pub w r "kd" = 0 ∨ E c pub w r "kd" = 1) ∧ (E c pub w r "ka" = 0 ∨ E c pub w r "ka" = 1) ∧
    (E c pub w r "kg" = 0 ∨ E c pub w r "kg" = 1) := by
  rw [E_kd hwf hpre hr, E_ka hwf hpre hr, E_kg hwf hpre hr]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> simp

theorem kinds_add (hwf : c.WF) (hpre : c.Pre) {t : Nat} (hr : 2 * t + 1 < c.rows) :
    E c pub w (2 * t + 1) "kd" = 0 ∧ E c pub w (2 * t + 1) "ka" = 1 ∧ E c pub w (2 * t + 1) "kg" = 0 := by
  rw [E_kd hwf hpre hr, E_ka hwf hpre hr, E_kg hwf hpre hr]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> first | rfl | omega

theorem kinds_dbl (hwf : c.WF) (hpre : c.Pre) {t : Nat} (hr : 2 * t + 2 < c.rows) :
    E c pub w (2 * t + 2) "kd" = 1 ∧ E c pub w (2 * t + 2) "ka" = 0 ∧ E c pub w (2 * t + 2) "kg" = 0 := by
  rw [E_kd hwf hpre hr, E_ka hwf hpre hr, E_kg hwf hpre hr]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> first | rfl | omega

theorem kinds_zero (hwf : c.WF) (hpre : c.Pre) :
    E c pub w 0 "kd" = 0 ∧ E c pub w 0 "ka" = 0 ∧ E c pub w 0 "kg" = 1 := by
  have h0 : 0 < c.rows := by have := hwf.hrows; have := hwf.hK; omega
  rw [E_kd hwf hpre h0, E_ka hwf hpre h0, E_kg hwf hpre h0]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The fixed points -/

/-- The public key as a specification point. -/
def qPt (qx qy : Nat) : Point := some (qx, qy)

/-- `G + Q`, the fourth table entry. -/
def gqPt (c : ECfg) (qx qy : Nat) : Point := c.C.pointAdd c.gPt (qPt qx qy)

/-- Facts about the key every row uses: its limbs on every row of `ec`, from public columns or
from `key` (`ec_key`). -/
structure KeyIn (c : ECfg) (pub w : TableAssignment) (qx qy : Nat) : Prop where
  hqx : qx < c.C.p
  hqy : qy < c.C.p
  ec : ∀ r < c.rows, (limbCols "qx" c.L).map (E c pub w r) = (digits c.B c.L qx).map Int.ofNat ∧
    (limbCols "qy" c.L).map (E c pub w r) = (digits c.B c.L qy).map Int.ofNat

theorem key_rep (hwf : c.WF) (hpre : c.Pre) {qx qy : Nat} (hk : c.KeyIn pub w qx qy) {r : Nat} (hr : r < c.rows) :
    Rep c.C 0 (c.val (E c pub w r) "qx") (c.val (E c pub w r) "qy") (qPt qx qy) ∧
    (c.num "qx").Ok (E c pub w r) ∧ (c.num "qy").Ok (E c pub w r) := by
  have ex := (hk.ec r hr).1
  have ey := (hk.ec r hr).2
  refine ⟨.inr ⟨rfl, qx, qy, rfl, hk.hqx, hk.hqy, ?_, ?_⟩, c.num_ok_digits ex, c.num_ok_digits ey⟩
  · rw [c.val_digits hwf (Nat.lt_trans hk.hqx hwf.hpL) ex]; exact Cg.refl _
  · rw [c.val_digits hwf (Nat.lt_trans hk.hqy hwf.hpL) ey]; exact Cg.refl _

/-- **Row `0` computes `G + Q`.** -/
theorem row0_rep (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {qx qy : Nat}
    (hk : c.KeyIn pub w qx qy) :
    Rep c.C (E c pub w 0 "inf3") (c.val (E c pub w 0) "x3") (c.val (E c pub w 0) "y3") (c.gqPt qx qy) := by
  have h0 : 0 < c.rows := by have := hwf.hrows; have := hwf.hK; omega
  have hg := ec_gatesZ h h0
  obtain ⟨hkd, hka, hkg⟩ := kinds_zero (w := w) hwf hpre
  obtain ⟨hkd', hka', hkg'⟩ := kinds_bits (w := w) hwf hpre h0
  have hf := c.ec_flags hwf (E_range 0) hg hkd' hka' hkg'
  obtain ⟨hi1, hx1, hy1, hi2, hx2, hy2⟩ := c.ec_row0 hwf (E_range 0) hg hf hkd hka hkg
  obtain ⟨hQ, hqxo, hqyo⟩ := key_rep (w := w) hwf hpre hk h0
  refine c.ec_add hwf (E_range 0) hg (ec_range hwf h h0) hkd' hka' hkg' (c.num_ok_digits hx1) (c.num_ok_digits hy1)
    (c.num_ok_congr hx2 hqxo) (c.num_ok_congr hy2 hqyo) ?_ ?_
  · rw [hi1, c.val_digits hwf (Nat.lt_trans hwf.hgx hwf.hpL) hx1, c.val_digits hwf (Nat.lt_trans hwf.hgy hwf.hpL) hy1]
    exact Rep.some_canon hwf.hgx hwf.hgy
  · rw [hi2, val_eq hx2, val_eq hy2]; exact hQ

/-! ## The ladder -/

/-- The selector bits of row `r`. -/
def β1 (c : ECfg) (pub w : TableAssignment) (r : Nat) : Int := E c pub w r "sg" + E c pub w r "sgq"
def β2 (c : ECfg) (pub w : TableAssignment) (r : Nat) : Int := E c pub w r "sq" + E c pub w r "sgq"

/-- The bit the ladder used for scalar bit `b`. -/
def bit1 (c : ECfg) (pub w : TableAssignment) (b : Nat) : Bool := decide (β1 c pub w (2 * (c.K - 1 - b) + 1) = 1)
def bit2 (c : ECfg) (pub w : TableAssignment) (b : Nat) : Bool := decide (β2 c pub w (2 * (c.K - 1 - b) + 1) = 1)

/-- The scalar bits of step `s`, as natural numbers. -/
def bn1 (c : ECfg) (pub w : TableAssignment) (s : Nat) : Nat := (β1 c pub w (2 * s + 1)).toNat
def bn2 (c : ECfg) (pub w : TableAssignment) (s : Nat) : Nat := (β2 c pub w (2 * s + 1)).toNat

/-- The ladder's accumulator of steps `0 .. t - 1`. -/
abbrev acc (c : ECfg) (pub w : TableAssignment) (qx qy : Nat) (t : Nat) : Point :=
  c.C.shamir c.K c.gPt (qPt qx qy) (c.gqPt qx qy) (bit1 c pub w) (bit2 c pub w) t

/-- An addition row: its selector bits are bits and its second input is the selected entry. -/
theorem add_row_sel (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {qx qy : Nat}
    (hk : c.KeyIn pub w qx qy) {t : Nat} (ht : t < c.K) :
    let r := 2 * t + 1
    (β1 c pub w r = 0 ∨ β1 c pub w r = 1) ∧ (β2 c pub w r = 0 ∨ β2 c pub w r = 1) ∧
    (c.num "x2").Ok (E c pub w r) ∧ (c.num "y2").Ok (E c pub w r) ∧
    Rep c.C (E c pub w r "inf2") (c.val (E c pub w r) "x2") (c.val (E c pub w r) "y2")
      (Curve.shamirSel c.gPt (qPt qx qy) (c.gqPt qx qy) (bit1 c pub w (c.K - 1 - t)) (bit2 c pub w (c.K - 1 - t))) := by
  intro r
  have hr : r < c.rows := by have := hwf.hrows; omega
  have hg := ec_gatesZ h hr
  obtain ⟨hkd, hka, hkg⟩ := kinds_add (w := w) hwf hpre hr
  obtain ⟨hkd', hka', hkg'⟩ := kinds_bits (w := w) hwf hpre hr
  have hf := c.ec_flags hwf (E_range r) hg hkd' hka' hkg'
  obtain ⟨hQ, hqxo, hqyo⟩ := key_rep (w := w) hwf hpre hk hr
  obtain ⟨hgi, hgx, hgy⟩ := gq_pull hwf hpre h hr hka
  have h0 : 0 < c.rows := by omega
  have hb0 := c.ec_basics hwf (E_range 0) (ec_gatesZ h h0) (ec_range hwf h h0)
  have hGQ := row0_rep (w := w) hwf hpre h hk
  have e : 2 * (c.K - 1 - (c.K - 1 - t)) + 1 = r := by show _ = 2 * t + 1; omega
  have := c.ec_p2_add hwf (E_range r) hg hf hkd hka hkg hQ hqxo hqyo
    (by rw [hgi, val_eq hgx, val_eq hgy]; exact hGQ) (ok_of_eq_x3 hwf h h0 (.inl rfl) hgx)
    (ok_of_eq_x3 hwf h h0 (.inr rfl) hgy)
  simp only [bit1, bit2, e, β1, β2]
  exact this

/-- One addition row: input `A` and accumulators `ua`, output `A + sel` and `ua + bit · wa`. -/
theorem add_step (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {qx qy : Nat}
    (hk : c.KeyIn pub w qx qy) {t : Nat} (ht : t < c.K) {A : Point}
    (hA : Rep c.C (E c pub w (2 * t + 1) "inf1") (c.val (E c pub w (2 * t + 1)) "x1") (c.val (E c pub w (2 * t + 1)) "y1") A)
    (hx1 : (c.num "x1").Ok (E c pub w (2 * t + 1))) (hy1 : (c.num "y1").Ok (E c pub w (2 * t + 1))) :
    Rep c.C (E c pub w (2 * t + 1) "inf3") (c.val (E c pub w (2 * t + 1)) "x3") (c.val (E c pub w (2 * t + 1)) "y3")
      (c.C.pointAdd A (Curve.shamirSel c.gPt (qPt qx qy) (c.gqPt qx qy) (bit1 c pub w (c.K - 1 - t))
        (bit2 c pub w (c.K - 1 - t)))) := by
  have hr : 2 * t + 1 < c.rows := by have := hwf.hrows; omega
  obtain ⟨hkd', hka', hkg'⟩ := kinds_bits (w := w) hwf hpre hr
  obtain ⟨-, -, hx2, hy2, hB⟩ := add_row_sel hwf hpre h hk ht
  exact c.ec_add hwf (E_range _) (ec_gatesZ h hr) (ec_range hwf h hr) hkd' hka' hkg' hx1 hy1 hx2 hy2 hA hB

/-- One doubling row. -/
theorem dbl_step (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {t : Nat}
    (ht : 2 * t + 2 < c.rows) {A : Point}
    (hA : Rep c.C (E c pub w (2 * t + 2) "inf1") (c.val (E c pub w (2 * t + 2)) "x1") (c.val (E c pub w (2 * t + 2)) "y1") A)
    (hx1 : (c.num "x1").Ok (E c pub w (2 * t + 2))) (hy1 : (c.num "y1").Ok (E c pub w (2 * t + 2))) :
    Rep c.C (E c pub w (2 * t + 2) "inf3") (c.val (E c pub w (2 * t + 2)) "x3") (c.val (E c pub w (2 * t + 2)) "y3")
      (c.C.pointAdd A A) := by
  have hg := ec_gatesZ h ht
  obtain ⟨hkd, hka, hkg⟩ := kinds_dbl (w := w) hwf hpre ht
  obtain ⟨hkd', hka', hkg'⟩ := kinds_bits (w := w) hwf hpre ht
  have hf := c.ec_flags hwf (E_range _) hg hkd' hka' hkg'
  obtain ⟨hi, hx, hy⟩ := c.ec_p2_dbl (E_range _) hg hf hkd hka hkg
  refine c.ec_add hwf (E_range _) hg (ec_range hwf h ht) hkd' hka' hkg' hx1 hy1 (c.num_ok_congr hx hx1) (c.num_ok_congr hy hy1) hA ?_
  rw [hi, val_eq hx, val_eq hy]; exact hA

/-- The accumulator limbs after `t` steps. -/
def Acc (c : ECfg) (ν : String → Int) (nm : String) (V : Nat) : Prop :=
  ∀ j < c.UL, Cg p61 (ν s!"{nm}{j}") (digit c.UW j V : Int)

theorem acc_of_eq {ν ν' : String → Int} {a b : String} {V : Nat} (h : (c.uaCols a).map ν = (c.uaCols b).map ν')
    (hb : c.Acc ν' b V) : c.Acc ν a V := by
  intro j hj
  have := congrArg (fun l => l[j]?) h
  simp only [uaCols, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at this
  rw [this]; exact hb j hj

theorem acc_zero {ν : String → Int} {a : String} (h : (c.uaCols a).map ν = List.replicate c.UL 0) :
    c.Acc ν a 0 := by
  intro j hj
  have := congrArg (fun l => l[j]?) h
  simp only [uaCols, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    List.getElem?_replicate, hj, ite_true, Option.some.injEq] at this
  rw [this]; simp [digit]; exact Cg.refl _

theorem waVal_add (j t : Nat) : c.waVal j (2 * t + 1) =
    if (c.K - 1 - t) / c.UW = j then 2 ^ ((c.K - 1 - t) % c.UW) else 0 := by
  unfold waVal bitOf
  have e1 : (2 * t + 1) % 2 = 1 := by omega
  have e2 : (2 * t + 1 - 1) / 2 = t := by omega
  simp only [e1, e2, true_and]

theorem waVal_dbl (j t : Nat) : c.waVal j (2 * t + 2) = 0 := by
  unfold waVal
  have e1 : ¬ (2 * t + 2) % 2 = 1 := by omega
  simp only [e1, false_and, ↓reduceIte]

/-- An addition row adds its bit to the accumulators. -/
theorem acc_add (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {qx qy : Nat}
    (hk : c.KeyIn pub w qx qy) {t : Nat} (ht : t < c.K) {V1 V2 : Nat}
    (hd1 : 2 ^ (c.K - t) ∣ V1) (hd2 : 2 ^ (c.K - t) ∣ V2)
    (h1 : c.Acc (E c pub w (2 * t + 1)) "ua" V1) (h2 : c.Acc (E c pub w (2 * t + 1)) "ub" V2) :
    c.Acc (E c pub w (2 * t + 1)) "uan" (V1 + bn1 c pub w t * 2 ^ (c.K - 1 - t)) ∧
    c.Acc (E c pub w (2 * t + 1)) "ubn" (V2 + bn2 c pub w t * 2 ^ (c.K - 1 - t)) := by
  have hr : 2 * t + 1 < c.rows := by have := hwf.hrows; omega
  obtain ⟨hb1, hb2, -⟩ := add_row_sel (w := w) hwf hpre h hk ht
  have e : c.K - 1 - t + 1 = c.K - t := by omega
  have hb1' : bn1 c pub w t ≤ 1 := by unfold bn1; rcases hb1 with h' | h' <;> rw [h'] <;> decide
  have hb2' : bn2 c pub w t ≤ 1 := by unfold bn2; rcases hb2 with h' | h' <;> rw [h'] <;> decide
  have c1 : ((bn1 c pub w t : Nat) : Int) = β1 c pub w (2 * t + 1) := by
    unfold bn1; rcases hb1 with h' | h' <;> rw [h'] <;> rfl
  have c2 : ((bn2 c pub w t : Nat) : Int) = β2 c pub w (2 * t + 1) := by
    unfold bn2; rcases hb2 with h' | h' <;> rw [h'] <;> rfl
  constructor
  · intro j hj
    obtain ⟨ha, -⟩ := c.ec_acc (ec_gatesZ h hr) j hj
    rw [E_wa hwf hpre hj hr, waVal_add] at ha
    rw [digit_step hwf.hUW hb1' (e ▸ hd1) j]
    refine ha.trans ?_
    rw [Int.natCast_add]
    refine (h1 j hj).add ?_
    show Cg p61 (β1 c pub w (2 * t + 1) * _) _
    rw [← c1]
    split <;> simp [Cg.refl]
  · intro j hj
    obtain ⟨-, hb⟩ := c.ec_acc (ec_gatesZ h hr) j hj
    rw [E_wa hwf hpre hj hr, waVal_add] at hb
    rw [digit_step hwf.hUW hb2' (e ▸ hd2) j]
    refine hb.trans ?_
    rw [Int.natCast_add]
    refine (h2 j hj).add ?_
    show Cg p61 (β2 c pub w (2 * t + 1) * _) _
    rw [← c2]
    split <;> simp [Cg.refl]

/-- A doubling row passes the accumulators on. -/
theorem acc_dbl (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {t : Nat}
    (ht : 2 * t + 2 < c.rows) {V1 V2 : Nat}
    (h1 : c.Acc (E c pub w (2 * t + 2)) "ua" V1) (h2 : c.Acc (E c pub w (2 * t + 2)) "ub" V2) :
    c.Acc (E c pub w (2 * t + 2)) "uan" V1 ∧ c.Acc (E c pub w (2 * t + 2)) "ubn" V2 := by
  constructor
  · intro j hj
    obtain ⟨ha, -⟩ := c.ec_acc (ec_gatesZ h ht) j hj
    rw [E_wa hwf hpre hj ht, waVal_dbl] at ha
    simpa using ha.trans (by simpa using h1 j hj)
  · intro j hj
    obtain ⟨-, hb⟩ := c.ec_acc (ec_gatesZ h ht) j hj
    rw [E_wa hwf hpre hj ht, waVal_dbl] at hb
    simpa using hb.trans (by simpa using h2 j hj)

/-- What the output of an addition row carries after step `t`. -/
def LadderAt (c : ECfg) (pub w : TableAssignment) (qx qy t : Nat) : Prop :=
  Rep c.C (E c pub w (2 * t + 1) "inf3") (c.val (E c pub w (2 * t + 1)) "x3") (c.val (E c pub w (2 * t + 1)) "y3")
    (acc c pub w qx qy (t + 1)) ∧
  c.Acc (E c pub w (2 * t + 1)) "uan" (topVal c.K (bn1 c pub w) (t + 1)) ∧
  c.Acc (E c pub w (2 * t + 1)) "ubn" (topVal c.K (bn2 c pub w) (t + 1))

theorem shamir_succ_zero {C : Curve} {K : Nat} {g q gq : Point} {b1 b2 : Nat → Bool} :
    C.shamir K g q gq b1 b2 1 = C.pointAdd none (Curve.shamirSel g q gq (b1 (K - 1 - 0)) (b2 (K - 1 - 0))) := rfl

/-- **The ladder.** -/
theorem ladder (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {qx qy : Nat}
    (hk : c.KeyIn pub w qx qy) : ∀ t < c.K, LadderAt c pub w qx qy t := by
  intro t
  induction t with
  | zero =>
    intro hK
    have hr : 1 < c.rows := by have := hwf.hrows; omega
    rcases state_pop hwf hpre h (Nat.le_refl 1) hr with ⟨-, hs⟩ | ⟨h2, _⟩
    · obtain ⟨hi, hx, hy, hua, hub⟩ := pop_seed hs
      refine ⟨?_, ?_⟩
      · exact add_step hwf hpre h hk hK (A := none) (.inl ⟨hi, rfl⟩) (ok_zeros hx) (ok_zeros hy)
      · have := acc_add hwf hpre h hk hK (V1 := 0) (V2 := 0) (Nat.dvd_zero _) (Nat.dvd_zero _)
          (acc_zero hua) (acc_zero hub)
        simpa [topVal] using this
    · omega
  | succ t ih =>
    intro ht
    obtain ⟨hR, hA1, hA2⟩ := ih (by omega)
    have hr2 : 2 * t + 2 < c.rows := by have := hwf.hrows; omega
    have hr3 : 2 * (t + 1) + 1 < c.rows := by have := hwf.hrows; omega
    -- the doubling row `2t + 2`
    rcases state_pop hwf hpre h (by omega : 1 ≤ 2 * t + 2) hr2 with ⟨h1, _⟩ | ⟨-, hs⟩
    · omega
    have e1 : 2 * t + 2 - 1 = 2 * t + 1 := by omega
    rw [e1] at hs
    obtain ⟨hi, hx, hy, hua, hub⟩ := pop_push hs
    have hx1 := ok_of_eq_x3 hwf h (by omega) (.inl rfl) hx
    have hy1 := ok_of_eq_x3 hwf h (by omega) (.inr rfl) hy
    have hD := dbl_step hwf hpre h hr2 (A := acc c pub w qx qy (t + 1))
      (by rw [hi, val_eq hx, val_eq hy]; exact hR) hx1 hy1
    obtain ⟨hD1, hD2⟩ := acc_dbl hwf hpre h hr2 (acc_of_eq hua hA1) (acc_of_eq hub hA2)
    -- the addition row `2t + 3`
    rcases state_pop hwf hpre h (by omega : 1 ≤ 2 * (t + 1) + 1) hr3 with ⟨h1, _⟩ | ⟨-, hs'⟩
    · omega
    have e2 : 2 * (t + 1) + 1 - 1 = 2 * t + 2 := by omega
    rw [e2] at hs'
    obtain ⟨hi', hx', hy', hua', hub'⟩ := pop_push hs'
    have hx1' := ok_of_eq_x3 hwf h hr2 (.inl rfl) hx'
    have hy1' := ok_of_eq_x3 hwf h hr2 (.inr rfl) hy'
    refine ⟨?_, ?_⟩
    · exact add_step hwf hpre h hk ht (by rw [hi', val_eq hx', val_eq hy']; exact hD) hx1' hy1'
    · have hd1 := topVal_dvd c.K (bn1 c pub w) (t + 1) (by omega)
      have hd2 := topVal_dvd c.K (bn2 c pub w) (t + 1) (by omega)
      exact acc_add hwf hpre h hk ht hd1 hd2 (acc_of_eq hua' hD1) (acc_of_eq hub' hD2)

end ECfg

end Dsig.Emit.P256
