import Dsig.Hypergraph.WeldRegion

/-! # `Dsig.Hypergraph.WeldSound`: soundness of the weld's region lowering

For every region `r` the lowering accepts, every assignment that satisfies the lowered netlist,
has its zero checks at `0` and carries public inputs within their declared widths, carries the
outputs of `Region.eval` on those inputs (`lowerRegion_sound`, `lowerTop_sound`).

The invariant (`R v l x`): the wire of the lowered value `l` carries `x` (as an integer, its
`Val.asWord`), and when `l` has a static width `b`, then `b ≤ 59` and `x < 2^b`. It holds for
every value on the active path; inside an untaken `Gamma` arm nothing is claimed, and the merge
reads the taken arm only. The proof is by induction over regions, node lists and nodes, with the
gadget facts of `WeldGadgets.lean` for word nodes and `spliceW_sound` for `Box` netlists.
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

set_option autoImplicit false

/-! ## Lists related elementwise -/

inductive Forall2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : P a b → Forall2 P as bs → Forall2 P (a :: as) (b :: bs)

theorem Forall2.length_eq {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 P as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Forall2.get {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 P as bs) : ∀ (i : Nat) (h1 : i < as.length) (h2 : i < bs.length), P as[i] bs[i] := by
  induction h with
  | nil => intro i h1; simp at h1
  | cons hab _ ih =>
    intro i h1 h2
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simp at h1; omega) (by simp at h2; omega)

theorem Forall2.append {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    {a : α} {b : β} (h : Forall2 P as bs) (hab : P a b) : Forall2 P (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Forall2.imp {α β : Type} {P Q : α → β → Prop} {as : List α} {bs : List β}
    (hpq : ∀ a b, P a b → Q a b) (h : Forall2 P as bs) : Forall2 Q as bs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (hpq _ _ h1) ih

/-! ## The invariant -/

def R (v : Assign) (l : Lv) (x : Val) : Prop :=
  (v l.wire).val = x.asWord ∧ ∀ b, l.bits = some b → b ≤ 59 ∧ x.asWord < 2 ^ b

@[simp] theorem Val.asWord_w (n : Nat) : (Val.w n).asWord = n := rfl
@[simp] theorem Val.asWord_f (a : Fp61) : (Val.f a).asWord = a.val := rfl

/-- A generator that, when it succeeds, extends its state and keeps the invariant. -/
def GoodE {α : Type} (g : LM α) : Prop :=
  ∀ st a st', g st = .ok (a, st') → Inv st → Ext st st' ∧ Inv st'

theorem pow59_lt_p : 2 ^ 59 < p61 := by rw [p61_lit]; decide

theorem lt_p_of_bits {x b : Nat} (hb : b ≤ 59) (hx : x < 2 ^ b) : x < p61 :=
  Nat.lt_of_lt_of_le hx (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hb) pow59_lt_p))

theorem ofNat_val_of_lt {x : Nat} (h : x < p61) : (Fp61.ofNat x).val = x := Nat.mod_eq_of_lt h

/-- The wire of a related value is its field image. -/
theorem R.fp {v : Assign} {l : Lv} {x : Val} (h : R v l x) : v l.wire = x.asFp := by
  apply Fp61.ext
  cases x with
  | w n =>
    simp only [Val.asFp]
    have hv := h.1; simp only [Val.asWord] at hv
    rw [ofNat_val_of_lt (by rw [← hv]; exact (v l.wire).isLt), hv]
  | f a => simpa [Val.asWord, Val.asFp] using h.1

theorem R.lt_p {v : Assign} {l : Lv} {x : Val} (h : R v l x) : x.asWord < p61 := by
  rw [← h.1]; exact (v l.wire).isLt

/-- A word value: its width and its bound. -/
theorem R.width {v : Assign} {l : Lv} {x : Val} {b : Nat} (h : R v l x) (hw : widthOf l = .ok b) :
    b ≤ 59 ∧ x.asWord < 2 ^ b ∧ (v l.wire).val = x.asWord := by
  unfold widthOf at hw
  cases hb : l.bits with
  | none => rw [hb] at hw; cases hw
  | some b' =>
    rw [hb] at hw; cases hw
    exact ⟨(h.2 b hb).1, (h.2 b hb).2, h.1⟩

/-! ## Ports -/

theorem getL_sound (v : Assign) (ins : List Lv) (xs : List Val) (vals : List (List Lv))
    (ys : List (List Val)) (hi : Forall2 (R v) ins xs)
    (hv : Forall2 (Forall2 (R v)) vals ys) (p : Port) (l : Lv)
    (h : getL ins vals p = .ok l) : ∃ x, getV xs ys p = some x ∧ R v l x := by
  cases p with
  | inp i =>
    simp only [getL] at h
    have hl := hi.length_eq
    split at h
    · rename_i l' hl'
      cases h
      have hi' : i < ins.length := by
        rcases Nat.lt_or_ge i ins.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hl'; cases hl'
      rw [List.getElem?_eq_getElem hi'] at hl'
      cases hl'
      refine ⟨xs[i]'(by omega), by simp [getV, List.getElem?_eq_getElem (show i < xs.length by omega)], ?_⟩
      exact hi.get i hi' (by omega)
    · cases h
  | out n k =>
    simp only [getL] at h
    split at h
    · rename_i l' hl'
      cases h
      have hl := hv.length_eq
      cases hvn : vals[n]? with
      | none => rw [hvn] at hl'; cases hl'
      | some row =>
        rw [hvn] at hl'
        simp only [Option.bind_eq_bind, Option.bind_some] at hl'
        have hn : n < vals.length := by
          rcases Nat.lt_or_ge n vals.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hvn; cases hvn
        rw [List.getElem?_eq_getElem hn] at hvn
        cases hvn
        have hrow := hv.get n hn (by omega)
        have hk : k < vals[n].length := by
          rcases Nat.lt_or_ge k vals[n].length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hl'; cases hl'
        rw [List.getElem?_eq_getElem hk] at hl'
        cases hl'
        have hrl := hrow.length_eq
        refine ⟨(ys[n]'(by omega))[k]'(by omega), ?_, ?_⟩
        · simp [getV, List.getElem?_eq_getElem (show n < ys.length by omega)]
        · exact hrow.get k hk _
    · cases h

theorem mapM_getL_sound (v : Assign) (ins : List Lv) (xs : List Val) (vals : List (List Lv))
    (ys : List (List Val)) (hi : Forall2 (R v) ins xs)
    (hv : Forall2 (Forall2 (R v)) vals ys) :
    ∀ (ps : List Port) (ls : List Lv), ps.mapM (getL ins vals) = .ok ls →
      ∃ zs, ps.mapM (getV xs ys) = some zs ∧ Forall2 (R v) ls zs
  | [], ls, h => by simp only [List.mapM_nil] at h; cases h; exact ⟨[], rfl, .nil⟩
  | p :: ps, ls, h => by
    simp only [List.mapM_cons] at h
    cases hp : getL ins vals p with
    | error e => rw [hp] at h; cases h
    | ok l =>
      rw [hp] at h
      cases hps : ps.mapM (getL ins vals) with
      | error e => rw [hps] at h; cases h
      | ok ls' =>
        rw [hps] at h; cases h
        obtain ⟨x, hx, hr⟩ := getL_sound v ins xs vals ys hi hv p l hp
        obtain ⟨zs, hzs, hrs⟩ := mapM_getL_sound v ins xs vals ys hi hv ps ls' hps
        exact ⟨x :: zs, by simp [List.mapM_cons, hx, hzs], .cons hr hrs⟩

/-! ## Word gadgets on lowered values -/

theorem splitL_sound (x : Lv) (k : Nat) (act : Option Nat) (st st' : LSt) (q r : Lv)
    (h : splitL x k act st = .ok ((q, r), st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign) (X : Val), Sat st' v → On v act → R v x X →
      R v q (.w (X.asWord / 2 ^ k)) ∧ R v r (.w (X.asWord % 2 ^ k)) := by
  unfold splitL at h
  cases hw : widthOf x with
  | error e => rw [hw] at h; cases h
  | ok bx =>
    simp only [hw, bind, Except.bind] at h
    by_cases hk : bx ≤ k
    · simp only [hk, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨e1, i1⟩ := konstW_good Fp61.zero st hi
      refine ⟨e1, i1, fun v X hs _ hx => ?_⟩
      obtain ⟨hb, hX, hv⟩ := hx.width hw
      have hlt : X.asWord < 2 ^ k := Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) hk)
      have hd : X.asWord / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
      have hm : X.asWord % 2 ^ k = X.asWord := Nat.mod_eq_of_lt hlt
      refine ⟨⟨?_, fun b hb' => ?_⟩, ?_⟩
      · rw [konstW_val _ _ v hs, Val.asWord_w, hd]; rfl
      · cases hb'; rw [Val.asWord_w, hd]; decide
      · refine ⟨by rw [Val.asWord_w, hm, hv], fun b hb' => ?_⟩
        rw [Val.asWord_w, hm]; exact hx.2 b hb'
    · simp only [hk, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨e1, i1⟩ := splitW_good x.wire bx k act st hi
      refine ⟨e1, i1, fun v X hs hon hx => ?_⟩
      obtain ⟨hb, hX, hv⟩ := hx.width hw
      obtain ⟨h1, h2, h3⟩ := splitW_sound x.wire bx k act st hi v hs hon hb (by omega)
      rw [hv] at h1 h2
      refine ⟨⟨by rw [Val.asWord_w]; exact h1, fun b hb' => ?_⟩, ⟨by rw [Val.asWord_w]; exact h2, fun b hb' => ?_⟩⟩
      · cases hb'; refine ⟨by omega, ?_⟩; rw [Val.asWord_w, ← h1]; exact h3
      · cases hb'; exact ⟨by omega, by rw [Val.asWord_w]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem mkLv_ok {w b : Nat} {l : Lv} (h : mkLv w b = .ok l) : l = ⟨w, some b⟩ ∧ b ≤ 59 := by
  unfold mkLv at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, by simp only [maxBits] at *; omega⟩

theorem val_add_lt (a b : Fp61) (h : a.val + b.val < p61) : (Fp61.add a b).val = a.val + b.val := by
  rw [Fp61.add_val]; exact Nat.mod_eq_of_lt h

theorem val_mul_lt (a b : Fp61) (h : a.val * b.val < p61) : (Fp61.mul a b).val = a.val * b.val := by
  rw [Fp61.mul_val]; exact Nat.mod_eq_of_lt h

theorem pow_le59 {b : Nat} (h : b ≤ 59) : 2 ^ b ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) h

/-- `1 - c` for a bit `c`. -/
theorem notBit_val (one c : Nat) (st : LSt) (v : Assign) (hs : Sat (subW one c st).2 v)
    (hone : v one = Fp61.one) (hc : iv (v c) = 0 ∨ iv (v c) = 1) :
    (v (subW one c st).1).val = 1 - (v c).val := by
  have h := subW_val one c st v hs
  rw [hone, iv_one] at h
  have := iv_lt (v (subW one c st).1); have := iv_nonneg (v (subW one c st).1)
  simp only [iv] at h hc this ⊢
  rcases hc with hc | hc <;> rw [hc] at h <;> omega

theorem toI64_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : toI64 a < toI64 b ↔ a < b := by
  simp only [toI64, ha, hb, ↓reduceIte]; omega

theorem toI64_le {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : toI64 b ≤ toI64 a ↔ b ≤ a := by
  simp only [toI64, ha, hb, ↓reduceIte]; omega

theorem lt_bitlen (c : Nat) : c < 2 ^ bitlen c := by
  unfold bitlen; split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem bitlen_le {c b : Nat} (h : c < 2 ^ b) : bitlen c ≤ b := by
  unfold bitlen; split
  · omega
  · rename_i hc; have := (Nat.log2_lt hc).mpr h; omega

theorem maskOf_some {st : LSt} {w k : Nat} (h : maskOf st w = some k) :
    ∃ c, constOf st w = some c ∧ c.val = 2 ^ k - 1 := by
  unfold maskOf at h
  split at h
  · rename_i c hc
    split at h
    · rename_i he; cases h; exact ⟨c, hc, by omega⟩
    · cases h
  · cases h

theorem maskAnd_sound (a : Lv) (k : Nat) (act : Option Nat) (st st' : LSt) (l : Lv)
    (h : maskAnd a k act st = .ok (l, st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign) (A : Val), Sat st' v → On v act → R v a A →
      R v l (.w (A.asWord % 2 ^ k)) := by
  unfold maskAnd at h
  cases hw : widthOf a with
  | error e => simp [hw, bind, Except.bind] at h
  | ok ba =>
    simp only [hw, bind, Except.bind] at h
    by_cases hk : ba ≤ k
    · simp only [hk, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Ext.refl st, hi, fun v A _ _ ha => ?_⟩
      obtain ⟨_, hA, _⟩ := ha.width hw
      have hm : A.asWord % 2 ^ k = A.asWord :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) hk))
      exact ⟨by rw [Val.asWord_w, hm]; exact ha.1, fun b hb => by rw [Val.asWord_w, hm]; exact ha.2 b hb⟩
    · simp only [hk, ↓reduceIte] at h
      cases hsp : splitL a k act st with
      | error e => simp [hsp] at h
      | ok res =>
        obtain ⟨⟨q0, r0⟩, st2⟩ := res
        simp only [hsp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, i1, hs1⟩ := splitL_sound a k act st st2 q0 r0 hsp hi
        exact ⟨e1, i1, fun v A hs hon ha => (hs1 v A hs hon ha).2⟩

theorem divremL_core (x d : Lv) (act : Option Nat) (st st' : LSt) (q r : Lv) (bx bd bq br : Nat)
    (hx : widthOf x = .ok bx) (hd : widthOf d = .ok bd) (hw : ¬ (bq + bd > maxBits ∨ bx > maxBits))
    (hq : mkLv (divremW x.wire d.wire bq br bd act st).1.1 bq = .ok q)
    (hr : mkLv (divremW x.wire d.wire bq br bd act st).1.2 br = .ok r)
    (hst : st' = (divremW x.wire d.wire bq br bd act st).2) (hi : Inv st)
    (hwid : ∀ (v : Assign) (X D : Val), Sat st v → R v x X → R v d D → 0 < D.asWord →
      X.asWord / D.asWord < 2 ^ bq ∧ X.asWord % D.asWord < 2 ^ br) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign) (X D : Val), Sat st' v → On v act → R v x X → R v d D →
      R v q (.w (udiv X.asWord D.asWord)) ∧ R v r (.w (urem X.asWord D.asWord)) := by
  subst hst
  obtain ⟨rfl, hbq⟩ := mkLv_ok hq
  obtain ⟨rfl, hbr⟩ := mkLv_ok hr
  obtain ⟨e1, i1⟩ := divremW_good x.wire d.wire bq br bd act st hi
  refine ⟨e1, i1, fun v X D hs hon hrx hrd => ?_⟩
  obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
  obtain ⟨hbd, hD, hvd⟩ := hrd.width hd
  simp only [maxBits] at hw
  obtain ⟨hpos, hqv, hrv⟩ := divremW_sound x.wire d.wire bq br bd act st hi v hs hon (by omega) hbr
    (Nat.lt_of_lt_of_le (hvx ▸ hX) (pow_le59 hbx)) (hvd ▸ hD)
  rw [hvx, hvd] at hqv hrv
  rw [hvd] at hpos
  have hd0 : D.asWord ≠ 0 := by omega
  have hwd := hwid v X D (Sat.of_ext e1 hs) hrx hrd hpos
  refine ⟨⟨?_, fun b hb' => ?_⟩, ⟨?_, fun b hb' => ?_⟩⟩
  · simp only [Val.asWord_w, udiv, hd0, ↓reduceIte]; exact hqv
  · cases hb'; simp only [Val.asWord_w, udiv, hd0, ↓reduceIte]; exact ⟨by omega, hwd.1⟩
  · simp only [Val.asWord_w, urem, hd0, ↓reduceIte]; exact hrv
  · cases hb'; simp only [Val.asWord_w, urem, hd0, ↓reduceIte]; exact ⟨by omega, hwd.2⟩

-- Peel the width check and the two `mkLv` of `divremL`'s tail.
set_option hygiene false in
macro "divrem_tail" hwid:term : tactic => `(tactic| (
  split at h
  · cases h
  · rename_i hw
    split at h
    · cases h
    · rename_i q' hq
      split at h
      · cases h
      · rename_i r' hr
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact divremL_core _ _ _ _ _ _ _ _ _ _ _ hx hd hw hq hr rfl hi $hwid))

theorem divremL_sound (x d : Lv) (act : Option Nat) (st st' : LSt) (q r : Lv)
    (h : divremL x d act st = .ok ((q, r), st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign) (X D : Val), Sat st' v → On v act → R v x X → R v d D →
      R v q (.w (udiv X.asWord D.asWord)) ∧ R v r (.w (urem X.asWord D.asWord)) := by
  unfold divremL at h
  cases hx : widthOf x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok bx =>
  cases hd : widthOf d with
  | error e => simp [hx, hd, bind, Except.bind] at h
  | ok bd =>
  simp only [hx, hd, bind, Except.bind] at h
  have plain : ∀ (v : Assign) (X D : Val), Sat st v → R v x X → R v d D → 0 < D.asWord →
      X.asWord / D.asWord < 2 ^ bx ∧ X.asWord % D.asWord < 2 ^ bd := fun v X D _ hrx hrd hp =>
    ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hrx.width hx).2.1,
     Nat.lt_trans (Nat.mod_lt _ hp) (hrd.width hd).2.1⟩
  cases hc : constOf st d.wire with
  | none => simp only [hc] at h; divrem_tail plain
  | some c =>
    simp only [hc] at h
    by_cases hc0 : 0 < c.val
    · simp only [hc0, ↓reduceIte] at h
      have hw2 : ∀ (v : Assign) (X D : Val), Sat st v → R v x X → R v d D → 0 < D.asWord →
          X.asWord / D.asWord < 2 ^ bitlen ((2 ^ bx - 1) / c.val) ∧
          X.asWord % D.asWord < 2 ^ bitlen (c.val - 1) := by
        intro v X D hs hrx hrd hp
        have hcD : c.val = D.asWord := by rw [← (hrd.width hd).2.2, constOf_val st hi v hs d.wire c hc]
        have hX := (hrx.width hx).2.1
        rw [hcD]
        refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) (lt_bitlen _), ?_⟩
        exact Nat.lt_of_le_of_lt (by have := Nat.mod_lt X.asWord hp; omega) (lt_bitlen _)
      divrem_tail hw2
    · simp only [hc0, ↓reduceIte] at h; divrem_tail plain

theorem bit_R (v : Assign) (c : Nat) (P : Prop) [Decidable P] (hb : iv (v c) = 0 ∨ iv (v c) = 1)
    (hp : iv (v c) = 1 ↔ P) : R v ⟨c, some 1⟩ (.w (decide P).toNat) := by
  refine ⟨?_, fun b hb' => ?_⟩
  · simp only [Val.asWord_w, iv] at hb hp ⊢
    by_cases h : P
    · have := hp.mpr h; simp only [h, decide_true, Bool.toNat_true]; omega
    · have := mt hp.mp h; simp only [h, decide_false, Bool.toNat_false]; omega
  · cases hb'; refine ⟨by omega, ?_⟩; simp only [Val.asWord_w]; cases decide P <;> decide

theorem bit_R_not (v : Assign) (c n : Nat) (P : Prop) [Decidable P] (hb : iv (v c) = 0 ∨ iv (v c) = 1)
    (hp : iv (v c) = 1 ↔ P) (hn : (v n).val = 1 - (v c).val) : R v ⟨n, some 1⟩ (.w (decide ¬P).toNat) := by
  refine ⟨?_, fun b hb' => ?_⟩
  · simp only [Val.asWord_w, iv] at hb hp ⊢
    rw [hn]
    by_cases h : P
    · have := hp.mpr h; simp only [h, not_true_eq_false, decide_false, Bool.toNat_false]; omega
    · have := mt hp.mp h; simp only [h, not_false_eq_true, decide_true, Bool.toNat_true]; omega
  · cases hb'; refine ⟨by omega, ?_⟩; simp only [Val.asWord_w]; cases decide ¬P <;> decide

theorem fp_eq_iff_word {v : Assign} {x y : Lv} {X Y : Val} (hx : R v x X) (hy : R v y Y) :
    v x.wire = v y.wire ↔ X.asWord = Y.asWord := by
  constructor
  · intro h; rw [← hx.1, ← hy.1, h]
  · intro h; apply Fp61.ext; rw [hx.1, hy.1, h]

-- Peel a `mkLv` tail: `l` is the made value.
set_option hygiene false in
macro "mk_tail" : tactic => `(tactic| (
  split at h
  all_goals try (cases h; done)
  rename_i l' hm
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, hb⟩ := mkLv_ok hm))

def WordOk (act : Option Nat) (x y l : Lv) (st' : LSt) (f : Nat → Nat → Nat) : Prop :=
  ∀ (v : Assign) (X Y : Val), Sat st' v → On v act → R v x X → R v y Y → R v l (.w (f X.asWord Y.asWord))

theorem w64_lit : w64 = 18446744073709551616 := rfl
theorem pow59_lit : (2 : Nat) ^ 59 = 576460752303423488 := by decide

theorem bitwise_case (op : BitOp) (x y : Lv) (bx by_ : Nat) (act : Option Nat) (st st' : LSt) (l : Lv)
    (f : Nat → Nat → Nat) (hf : ∀ a b, f a b = op.nat a b)
    (hx : widthOf x = .ok bx) (hy : widthOf y = .ok by_) (hi : Inv st)
    (hm : mkLv (bitwiseW op x.wire bx y.wire by_ act st).1 (op.width bx by_) = .ok l)
    (hst : st' = (bitwiseW op x.wire bx y.wire by_ act st).2) :
    Ext st st' ∧ Inv st' ∧ WordOk act x y l st' f := by
  subst hst
  obtain ⟨rfl, hb⟩ := mkLv_ok hm
  obtain ⟨e1, i1⟩ := bitwiseW_good op x.wire bx y.wire by_ act st hi
  refine ⟨e1, i1, fun v X Y hs hon hrx hry => ?_⟩
  obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
  obtain ⟨hby, hY, hvy⟩ := hry.width hy
  obtain ⟨h1, h2⟩ := bitwiseW_sound op x.wire bx y.wire by_ act st hi v hs hon hbx hby (hvx ▸ hX) (hvy ▸ hY)
  rw [hvx, hvy] at h1
  refine ⟨by rw [Val.asWord_w, hf]; exact h1, fun b hb' => ?_⟩
  cases hb'; rw [Val.asWord_w, hf, ← h1]; exact ⟨hb, h2⟩

theorem wordOpL_sound (op : WOp) (x y : Lv) (act : Option Nat) (st st' : LSt) (l : Lv)
    (h : wordOpL op x y act st = .ok (l, st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ WordOk act x y l st' op.eval := by
  unfold wordOpL at h
  cases hx : widthOf x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok bx =>
  cases hy : widthOf y with
  | error e => simp [hx, hy, bind, Except.bind] at h
  | ok by_ =>
  simp only [hx, hy, bind, Except.bind] at h
  cases op with
  | bin b =>
    cases b with
    | add =>
      simp only at h; mk_tail
      obtain ⟨e1, i1⟩ := edge1_good .add [] [x.wire, y.wire] st hi
      refine ⟨e1, i1, fun v X Y hs _ hrx hry => ?_⟩
      obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
      obtain ⟨hby, hY, hvy⟩ := hry.width hy
      have hw := edgeOk_add _ _ _ v (hs.1 _ (edge1_mem _ _ _ st))
      have hX' : X.asWord < 2 ^ max bx by_ := Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega))
      have hY' : Y.asWord < 2 ^ max bx by_ := Nat.lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt : X.asWord + Y.asWord < 2 ^ (max bx by_ + 1) := by rw [Nat.pow_succ]; omega
      have h59 := pow_le59 hb
      rw [pow59_lit] at h59
      have hval : (v (addW x.wire y.wire st).1).val = X.asWord + Y.asWord := by
        show (v (edge1 .add [] [x.wire, y.wire] st).1).val = _
        rw [hw, val_add_lt _ _ (by rw [hvx, hvy, p61_lit]; omega), hvx, hvy]
      refine ⟨?_, fun b' hb' => ?_⟩
      · rw [hval]; simp only [Val.asWord_w, WOp.eval, PBin.eval, w64_lit]; omega
      · cases hb'; simp only [Val.asWord_w, WOp.eval, PBin.eval, w64_lit]
        exact ⟨hb, by rw [Nat.mod_eq_of_lt (by omega)]; exact hlt⟩
    | mul =>
      simp only at h
      split at h
      · cases h
      · rename_i hw0
        mk_tail
        obtain ⟨e1, i1⟩ := edge1_good .mul [] [x.wire, y.wire] st hi
        refine ⟨e1, i1, fun v X Y hs _ hrx hry => ?_⟩
        obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
        obtain ⟨hby, hY, hvy⟩ := hry.width hy
        have hw := edgeOk_mul _ _ _ v (hs.1 _ (edge1_mem _ _ _ st))
        have hlt : X.asWord * Y.asWord < 2 ^ (bx + by_) := by
          rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hX hY
        have h59 := pow_le59 hb
        rw [pow59_lit] at h59
        have hval : (v (mulW x.wire y.wire st).1).val = X.asWord * Y.asWord := by
          show (v (edge1 .mul [] [x.wire, y.wire] st).1).val = _
          rw [hw, val_mul_lt _ _ (by rw [hvx, hvy, p61_lit]; omega), hvx, hvy]
        refine ⟨?_, fun b' hb' => ?_⟩
        · rw [hval]; simp only [Val.asWord_w, WOp.eval, PBin.eval, w64_lit]; omega
        · cases hb'; simp only [Val.asWord_w, WOp.eval, PBin.eval, w64_lit]
          exact ⟨hb, by rw [Nat.mod_eq_of_lt (by omega)]; exact hlt⟩
    | sub =>
      simp only at h; mk_tail
      let s1 := allocRanged bx act st
      let s2 := addW y.wire s1.1 s1.2
      let s3 := subW x.wire s2.1 s2.2
      obtain ⟨e1, i1⟩ := allocRanged_good bx act st hi
      obtain ⟨e2, i2⟩ := edge1_good .add [] [y.wire, s1.1] s1.2 i1
      obtain ⟨e3, i3⟩ := subW_good x.wire s2.1 s2.2 i2
      obtain ⟨e4, i4⟩ := zeroW_good s3.1 act s3.2 i3
      refine ⟨e1.trans (e2.trans (e3.trans e4)), i4, fun v X Y hs hon hrx hry => ?_⟩
      obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
      obtain ⟨hby, hY, hvy⟩ := hry.width hy
      have hs3 : Sat s3.2 v := Sat.of_ext e4 hs
      have hs2 : Sat s2.2 v := Sat.of_ext e3 hs3
      have hs1 : Sat s1.2 v := Sat.of_ext e2 hs2
      have hr : (v s1.1).val < 2 ^ bx := allocRanged_sound bx act st hi v hs1 hon hbx
      have hz := zeroW_val s3.1 act s3.2 v hs hon
      have hd := subW_val x.wire s2.1 s2.2 v hs3
      have hyr := edgeOk_add _ _ _ v (hs2.1 _ (edge1_mem _ _ _ s1.2))
      have h59 := pow_le59 hbx
      rw [pow59_lit] at h59
      have hY59 := Nat.lt_of_lt_of_le hY (pow_le59 hby)
      rw [pow59_lit] at hY59
      have hyrv : (v s2.1).val = Y.asWord + (v s1.1).val := by
        show (v (edge1 .add [] [y.wire, s1.1] s1.2).1).val = _
        rw [hyr, val_add_lt _ _ (by rw [hvy, p61_lit]; omega), hvy]
      rw [eq_zero_iff_iv] at hz; rw [hz] at hd
      simp only [iv] at hd
      rw [hvx, hyrv] at hd
      have hxy : X.asWord = Y.asWord + (v s1.1).val := by omega
      have heval : (WOp.bin PBin.sub).eval X.asWord Y.asWord = (v s1.1).val := by
        simp only [WOp.eval, PBin.eval, w64_lit]; omega
      refine ⟨?_, fun b' hb' => ?_⟩
      · rw [Val.asWord_w, heval]
      · cases hb'; rw [Val.asWord_w, heval]; exact ⟨hbx, hr⟩
    | and =>
      simp only at h
      cases hmy : maskOf st y.wire with
      | some k =>
        simp only [hmy] at h
        obtain ⟨c, hc, hcv⟩ := maskOf_some hmy
        obtain ⟨e1, i1, hs1⟩ := maskAnd_sound x k act st st' l h hi
        refine ⟨e1, i1, fun v X Y hs hon hrx hry => ?_⟩
        have hYc : Y.asWord = 2 ^ k - 1 := by
          rw [← hry.1, constOf_val st hi v (Sat.of_ext e1 hs) y.wire c hc, hcv]
        have := hs1 v X hs hon hrx
        simp only [WOp.eval, PBin.eval, hYc, Nat.and_two_pow_sub_one_eq_mod]; exact this
      | none =>
        simp only [hmy] at h
        cases hmx : maskOf st x.wire with
        | some k =>
          simp only [hmx] at h
          obtain ⟨c, hc, hcv⟩ := maskOf_some hmx
          obtain ⟨e1, i1, hs1⟩ := maskAnd_sound y k act st st' l h hi
          refine ⟨e1, i1, fun v X Y hs hon hrx hry => ?_⟩
          have hXc : X.asWord = 2 ^ k - 1 := by
            rw [← hrx.1, constOf_val st hi v (Sat.of_ext e1 hs) x.wire c hc, hcv]
          have := hs1 v Y hs hon hry
          simp only [WOp.eval, PBin.eval, hXc, Nat.and_comm (2 ^ k - 1), Nat.and_two_pow_sub_one_eq_mod]
          exact this
        | none =>
          simp only [hmx] at h
          split at h
          · cases h
          · rename_i l' hm
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact bitwise_case .and x y bx by_ act st _ l' _ (fun _ _ => rfl) hx hy hi hm rfl
    | or =>
      simp only at h
      split at h
      · cases h
      · rename_i l' hm
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact bitwise_case .or x y bx by_ act st _ l' _ (fun _ _ => rfl) hx hy hi hm rfl
    | xor =>
      simp only at h
      split at h
      · cases h
      · rename_i l' hm
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact bitwise_case .xor x y bx by_ act st _ l' _ (fun _ _ => rfl) hx hy hi hm rfl
  | cmp c =>
    have h63 : ∀ (b : Nat) (X : Val), b ≤ 59 → X.asWord < 2 ^ b → X.asWord < 2 ^ 63 := fun b X hb hX =>
      Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega))
    cases c with
    | equal =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1⟩ := eqW_good x.wire y.wire act st hi
      refine ⟨e1, i1, fun v X Y hs hon hrx hry => ?_⟩
      obtain ⟨hb, hp⟩ := eqW_sound x.wire y.wire act st hi v hs hon
      exact bit_R v _ _ hb (hp.trans (fp_eq_iff_word hrx hry))
    | notEqual =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1⟩ := eqW_good x.wire y.wire act st hi
      obtain ⟨e2, i2⟩ := oneW_good _ i1
      obtain ⟨e3, i3⟩ := subW_good _ _ _ i2
      refine ⟨e1.trans (e2.trans e3), i3, fun v X Y hs hon hrx hry => ?_⟩
      have hs2 := Sat.of_ext e3 hs
      have hs1 := Sat.of_ext e2 hs2
      obtain ⟨hb, hp⟩ := eqW_sound x.wire y.wire act st hi v hs1 hon
      have hn := notBit_val _ _ _ v hs (oneW_val _ i1 v hs2) hb
      have := bit_R_not v _ _ _ hb (hp.trans (fp_eq_iff_word hrx hry)) hn
      simpa [WOp.eval, PCmp.eval] using this
    | less | lower =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1⟩ := ltuW_good x.wire y.wire (max bx by_) act st hi
      refine ⟨e1, i1, fun v X Y hs hon hrx hry => ?_⟩
      obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
      obtain ⟨hby, hY, hvy⟩ := hry.width hy
      obtain ⟨hb, hp⟩ := ltuW_sound x.wire y.wire (max bx by_) act st hi v hs hon (by omega)
        (by rw [hvx]; exact Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))
        (by rw [hvy]; exact Nat.lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hvx, hvy] at hp
      first
        | (have := bit_R v _ _ hb (hp.trans (toI64_lt (h63 _ _ hbx hX) (h63 _ _ hby hY)).symm)
           simpa [WOp.eval, PCmp.eval] using this)
        | (have := bit_R v _ _ hb hp; simpa [WOp.eval, PCmp.eval] using this)
    | notLess | notLower =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1⟩ := ltuW_good x.wire y.wire (max bx by_) act st hi
      obtain ⟨e2, i2⟩ := oneW_good _ i1
      obtain ⟨e3, i3⟩ := subW_good _ _ _ i2
      refine ⟨e1.trans (e2.trans e3), i3, fun v X Y hs hon hrx hry => ?_⟩
      have hs2 := Sat.of_ext e3 hs
      have hs1 := Sat.of_ext e2 hs2
      obtain ⟨hbx, hX, hvx⟩ := hrx.width hx
      obtain ⟨hby, hY, hvy⟩ := hry.width hy
      obtain ⟨hb, hp⟩ := ltuW_sound x.wire y.wire (max bx by_) act st hi v hs1 hon (by omega)
        (by rw [hvx]; exact Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))
        (by rw [hvy]; exact Nat.lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hvx, hvy] at hp
      have hn := notBit_val _ _ _ v hs (oneW_val _ i1 v hs2) hb
      have := bit_R_not v _ _ _ hb hp hn
      have h1 := h63 _ _ hbx hX; have h2 := h63 _ _ hby hY
      have hiff : (decide (toI64 Y.asWord ≤ toI64 X.asWord)) = decide ¬(X.asWord < Y.asWord) :=
        decide_eq_decide.mpr (by rw [toI64_le h1 h2]; omega)
      have hiff2 : (decide (Y.asWord ≤ X.asWord)) = decide ¬(X.asWord < Y.asWord) :=
        decide_eq_decide.mpr (by omega)
      first
        | (simp only [WordOk, WOp.eval, PCmp.eval, hiff]; exact this)
        | (simp only [WordOk, WOp.eval, PCmp.eval, hiff2]; exact this)
  | div =>
    simp only at h
    split at h
    · cases h
    · rename_i qr hdr
      obtain ⟨⟨q, r⟩, st2⟩ := qr
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1, hs1⟩ := divremL_sound x y act st st2 q r hdr hi
      exact ⟨e1, i1, fun v X Y hs hon hrx hry => (hs1 v X Y hs hon hrx hry).1⟩
  | rem =>
    simp only at h
    split at h
    · cases h
    · rename_i qr hdr
      obtain ⟨⟨q, r⟩, st2⟩ := qr
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e1, i1, hs1⟩ := divremL_sound x y act st st2 q r hdr hi
      exact ⟨e1, i1, fun v X Y hs hon hrx hry => (hs1 v X Y hs hon hrx hry).2⟩

/-! ## Copying a `Box` netlist -/

theorem getD_map_v {l : List Nat} {v : Assign} {k : Nat} (h : k < l.length) :
    v (l.getD k 0) = (l.map v).getD k Fp61.zero := by
  rw [getD_of_lt _ _ h, getD_of_lt _ _ (by simpa using h)]; simp

/-- An edge's relation reads its wires only through their values. -/
theorem edgeOk_congr (e1 e2 : Edge) (v1 v2 : Assign) (hop : e1.op = e2.op) (hpl : e1.pl = e2.pl)
    (hs : e1.srcs.map v1 = e2.srcs.map v2) (ht : e1.tgts.map v1 = e2.tgts.map v2) :
    edgeOk e1 v1 = edgeOk e2 v2 := by
  have hsl : e1.srcs.length = e2.srcs.length := by simpa using congrArg List.length hs
  have htl : e1.tgts.length = e2.tgts.length := by simpa using congrArg List.length ht
  unfold edgeOk
  rw [hop]
  split
  · unfold lookupOk
    rw [hsl, htl, hpl]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rw [getD_map_v (v := v1) (show 0 < e1.srcs.length by omega), hs, ← getD_map_v (show 0 < e2.srcs.length by omega)] at h4 h5
      rw [getD_map_v (v := v1) (show 0 < e1.tgts.length by omega), ht, ← getD_map_v (show 0 < e2.tgts.length by omega)] at h5
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rw [getD_map_v (v := v2) (show 0 < e2.srcs.length by omega), ← hs, ← getD_map_v (show 0 < e1.srcs.length by omega)] at h4 h5
      rw [getD_map_v (v := v2) (show 0 < e2.tgts.length by omega), ← ht, ← getD_map_v (show 0 < e1.tgts.length by omega)] at h5
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · unfold polyOk
    rw [hsl, htl, hpl, hs, hop]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k hk => ?_⟩
      have := h2 k hk
      rwa [getD_map_v (v := v1) (show k < e1.tgts.length by omega), ht, ← getD_map_v hk] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k hk => ?_⟩
      have := h2 k hk
      rwa [getD_map_v (v := v2) hk, ← ht, ← getD_map_v (show k < e1.tgts.length by omega)] at this

theorem freshN_length (st : LSt) : ∀ m, (freshN st m).1.length = m
  | 0 => rfl
  | m + 1 => by simp [freshN, freshN_length _ m]

theorem freshN_keep (st : LSt) : ∀ m, (freshN st m).2.edges = st.edges ∧ (freshN st m).2.zeros = st.zeros ∧
    (freshN st m).2.one = st.one ∧ (freshN st m).2.consts = st.consts
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | m + 1 => by
    simp only [freshN]
    obtain ⟨h1, h2, h3, h4⟩ := freshN_keep (fresh .field st).2 m
    exact ⟨h1, h2, h3, h4⟩

theorem edgeN_good (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) : Good (edgeN op pl srcs m) := by
  intro st hi
  obtain ⟨h1, h2, h3, h4⟩ := freshN_keep st m
  refine ⟨⟨⟨[⟨op, pl, srcs, (freshN st m).1⟩], by simp [edgeN, h1]⟩, ⟨[], by simp [edgeN, h2]⟩⟩, ?_, ?_⟩
  · intro w hw; simp only [edgeN, h3] at hw ⊢; exact List.mem_cons_of_mem _ (h1 ▸ hi.1 w hw)
  · intro p hp; simp only [edgeN, h4] at hp ⊢; exact List.mem_cons_of_mem _ (h1 ▸ hi.2 p hp)

theorem edgeN_mem (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) (st : LSt) :
    (⟨op, pl, srcs, (edgeN op pl srcs m st).1⟩ : Edge) ∈ (edgeN op pl srcs m st).2.edges := by
  simp [edgeN]

theorem edgeN_ext (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) (st : LSt) :
    Ext st (edgeN op pl srcs m st).2 := by
  obtain ⟨h1, h2, _, _⟩ := freshN_keep st m
  exact ⟨⟨[⟨op, pl, srcs, (freshN st m).1⟩], by simp [edgeN, h1]⟩, ⟨[], by simp [edgeN, h2]⟩⟩

theorem spliceGo_ext : ∀ (es : List Edge) (map : Array (Option Nat)) (st : LSt), Ext st (spliceGo map es st).2
  | [], _, st => Ext.refl st
  | ed :: es, map, st => by
    simp only [spliceGo]
    exact (edgeN_ext _ _ _ _ st).trans (spliceGo_ext es _ _)

theorem spliceGo_good : ∀ (es : List Edge) (map : Array (Option Nat)), Good (spliceGo map es)
  | [], _ => fun st hi => ⟨Ext.refl st, hi⟩
  | ed :: es, map => fun st hi => by
    simp only [spliceGo]
    obtain ⟨e1, i1⟩ := edgeN_good ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st hi
    obtain ⟨e2, i2⟩ := spliceGo_good es _ _ i1
    exact ⟨e1.trans e2, i2⟩

/-- Pulled back along the final map, the copied edges are the netlist's edges, and the images of
the wires defined before stay put. -/
theorem spliceGo_sound (v : Assign) (N : Nat) : ∀ (es : List Edge) (map : Array (Option Nat)) (st : LSt)
    (d : List Nat), orderedFrom es d = true → map.size = N → (∀ ed ∈ es, ∀ t ∈ ed.tgts, t < N) →
    Sat (spliceGo map es st).2 v →
      (∀ w ∈ d, mget (spliceGo map es st).1 w = mget map w) ∧
      (∀ ed ∈ es, edgeOk ed (fun w => v (mget (spliceGo map es st).1 w)) = true)
  | [], map, st, d, _, _, _, _ => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | ed :: es, map, st, d, ho, hsz, htg, hs => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hsrc, htgt⟩, hnd⟩, hrest⟩ := ho
    simp only [spliceGo] at hs ⊢
    let r := edgeN ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st
    let map1 := setAll map ed.tgts r.1
    have hsz1 : map1.size = N := by simp only [map1, size_setAll, hsz]
    obtain ⟨hkeep, hedges⟩ := spliceGo_sound v N es map1 r.2 (ed.tgts ++ d) hrest hsz1
      (fun e he t ht => htg e (List.mem_cons_of_mem _ he) t ht) hs
    have hd1 : ∀ w ∈ d, mget map1 w = mget map w := fun w hw => by
      simp only [mget, map1]
      rw [setAll_not_mem _ _ _ w (fun h => by have := htgt w h; simp_all)]
    refine ⟨fun w hw => (hkeep w (List.mem_append_right _ hw)).trans (hd1 w hw), ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · -- the copied edge
      have hmem : (⟨e.op, e.pl, e.srcs.map (mget map), r.1⟩ : Edge) ∈ (spliceGo map1 es r.2).2.edges := by
        obtain ⟨⟨es', hes⟩, _⟩ := spliceGo_ext es map1 r.2
        rw [hes]; exact List.mem_append_right _ (edgeN_mem _ _ _ _ st)
      rw [← hs.1 _ hmem]
      apply edgeOk_congr e ⟨e.op, e.pl, e.srcs.map (mget map), r.1⟩ _ v rfl rfl
      · rw [List.map_map]
        apply List.map_congr_left
        intro w hw
        simp only [Function.comp]
        rw [hkeep w (List.mem_append_right _ (hsrc w hw)), hd1 w (hsrc w hw)]
      · have hl : r.1.length = e.tgts.length := freshN_length _ _
        apply List.ext_getElem (by simp [hl])
        intro j h1 h2
        simp only [List.getElem_map]
        have hj : j < e.tgts.length := by simpa using h1
        rw [hkeep _ (List.mem_append_left _ (List.getElem_mem hj))]
        have := setAll_mem map e.tgts r.1 hnd hl (fun t ht => hsz ▸ htg e he t ht) j hj
        rw [getD_of_lt _ _ hj, getD_of_lt _ _ (by omega)] at this
        simp only [mget, map1, this, Option.getD_some]
    · exact hedges e he

/-- **Splicing is sound.** If the copied edges hold, the netlist evaluates on the argument values
and the copies of its outputs carry its outputs. -/
theorem spliceW_sound (g : Net) (ins : List Nat) (st st' : LSt) (outs : List Nat)
    (h : spliceW g ins st = .ok (outs, st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign), Sat st' v →
      ∃ u, g.evalWires (ins.map v) = some u ∧ outs.map v = g.outputs.map u := by
  unfold spliceW at h
  split at h
  · cases h
  rename_i hlen
  split at h
  · cases h
  rename_i hord
  split at h
  · cases h
  rename_i hrng
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hord' : g.ordered = true := by cases h' : g.ordered <;> simp_all
  have hrng' : (g.inputs.all (· < g.wires.length) && g.outputs.all (· < g.wires.length) &&
      g.edges.all fun ed => ed.tgts.all (· < g.wires.length)) = true := by
    revert hrng; cases (g.inputs.all (· < g.wires.length) && g.outputs.all (· < g.wires.length) &&
      g.edges.all fun ed => ed.tgts.all (· < g.wires.length)) <;> simp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrng'
  simp only [Net.ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hord'
  obtain ⟨⟨hnd, ho⟩, hdef⟩ := hord'
  obtain ⟨⟨hin, hout⟩, htg⟩ := hrng'
  let N := g.wires.length
  let map0 := setAll (Array.replicate N none) g.inputs ins
  obtain ⟨e1, i1⟩ := spliceGo_good g.edges map0 st hi
  refine ⟨e1, i1, fun v hs => ?_⟩
  have hsz : map0.size = N := by simp [map0, size_setAll, N]
  obtain ⟨hkeep, hedges⟩ := spliceGo_sound v N g.edges map0 st g.inputs ho hsz
    (fun ed hed t ht => htg ed hed t ht) hs
  generalize hM : (spliceGo map0 g.edges st).1 = M at hkeep hedges
  let a : Assign := fun w => v (mget M w)
  have hil : ins.length = g.inputs.length := by simpa using hlen
  have hxa : ∀ (k : Nat) (hk : k < g.inputs.length), a g.inputs[k] = (ins.map v)[k]'(by simp; omega) := by
    intro k hk
    simp only [a]
    rw [hkeep _ (List.getElem_mem hk)]
    have := setAll_mem (Array.replicate N none) g.inputs ins hnd hil
      (fun w hw => by simpa using hin w hw) k hk
    rw [getD_of_lt _ _ hk, getD_of_lt _ _ (by omega)] at this
    simp only [mget, map0, this, Option.getD_some, List.getElem_map]
  have hxl : (ins.map v).length = g.inputs.length := by simp [hil]
  have hagree : ∀ w ∈ g.inputs, a w = writeAll (fun _ => Fp61.zero) g.inputs (ins.map v) w := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [writeAll_inputs _ _ hnd hxl k hk, hxa k hk]
  obtain ⟨u, hu⟩ := evalEdges_complete g.edges g.inputs _ a ho hedges hagree
  have huniq := evalEdges_unique g.edges g.inputs _ u a ho hu hedges hagree
  refine ⟨u, by simp only [Net.evalWires, hxl, ↓reduceIte]; exact hu, ?_⟩
  simp only [List.map_map]
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp]
  have := huniq w (hdef w (hout w hw))
  simp only [a] at this
  exact this

end Dsig.Hypergraph.Weld
