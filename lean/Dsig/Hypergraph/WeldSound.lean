import Dsig.Hypergraph.WeldRegion

/-! # `Dsig.Hypergraph.WeldSound`: soundness of the weld's region lowering

For every region `r` the lowering accepts, every assignment that satisfies the lowered netlist,
has its zero checks at `0` and carries public inputs within their declared widths, carries the
outputs of `Region.eval` on those inputs (`lowerRegion_sound`, `lowerTop_sound`).

The invariant (`R v l x`): the wire of the lowered value `l` carries `x` (as an integer, its
`Val.asWord`), and when `l` has a static width `b`, then `x < 2^b`. It holds for
every value on the active path; inside an untaken `Gamma` arm nothing is claimed, and the merge
reads the taken arm only. The proof is by induction over regions, node lists and nodes, with the
gadget facts of `WeldGadgets.lean` for word nodes and `spliceW_sound` for `Box` netlists.

Main statements: `lowerRegion_sound` (with `lowerNodes_sound`, `lowerNode_sound`, by mutual
structural recursion) and `lowerTop_sound`: for `lowerTop r bits = .ok c`, every assignment with
`c.net.Holds v`, its zero-check outputs at `0` and public inputs `xs` with `PubOk` (a word input below its
declared width; implied by `check_public`) carries `Region.eval r xs` on the region
outputs, and a word output below `2^width` of its static width. The assignment's values are the
witness the theorem names: the outputs are read off it. Falsifier `falsifier_lowered_sub_is_ranged`.

The statement is about `c.net`; `WeldCheck.lean` carries it to `c.hg`, the shared-table CSR
circuit the prover runs on (`hg_holds_iff`, `lowerChecked_sound`), behind the mirror of
`Region::check` and the checks of `validate`. Open (M11): the hint table for the witness, the
pinned emission, the Rust switch.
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
  (v l.wire).val = x.asWord ∧ ∀ b, l.bits = some b → x.asWord < 2 ^ b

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
    simp only [hb] at hw
    split at hw
    · cases hw; rename_i hle; exact ⟨by simp only [maxBits] at hle; omega, h.2 _ hb, h.1⟩
    · cases hw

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
      · cases hb'; rw [Val.asWord_w, ← h1]; exact h3
      · cases hb'; rw [Val.asWord_w]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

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
  · cases hb'; simp only [Val.asWord_w, udiv, hd0, ↓reduceIte]; exact hwd.1
  · simp only [Val.asWord_w, urem, hd0, ↓reduceIte]; exact hrv
  · cases hb'; simp only [Val.asWord_w, urem, hd0, ↓reduceIte]; exact hwd.2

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
  · cases hb'; simp only [Val.asWord_w]; cases decide P <;> decide

theorem bit_R_not (v : Assign) (c n : Nat) (P : Prop) [Decidable P] (hb : iv (v c) = 0 ∨ iv (v c) = 1)
    (hp : iv (v c) = 1 ↔ P) (hn : (v n).val = 1 - (v c).val) : R v ⟨n, some 1⟩ (.w (decide ¬P).toNat) := by
  refine ⟨?_, fun b hb' => ?_⟩
  · simp only [Val.asWord_w, iv] at hb hp ⊢
    rw [hn]
    by_cases h : P
    · have := hp.mpr h; simp only [h, not_true_eq_false, decide_false, Bool.toNat_false]; omega
    · have := mt hp.mp h; simp only [h, not_false_eq_true, decide_true, Bool.toNat_true]; omega
  · cases hb'; simp only [Val.asWord_w]; cases decide ¬P <;> decide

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
  cases hb'; rw [Val.asWord_w, hf, ← h1]; exact h2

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
        rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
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
          rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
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
      · cases hb'; rw [Val.asWord_w, heval]; exact hr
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

theorem freshNS_length (s : WSort) (st : LSt) : ∀ m, (freshNS s st m).1.length = m
  | 0 => rfl
  | m + 1 => by simp [freshNS, freshNS_length s _ m]

theorem freshNS_keep (s : WSort) (st : LSt) : ∀ m, (freshNS s st m).2.edges = st.edges ∧ (freshNS s st m).2.zeros = st.zeros ∧
    (freshNS s st m).2.one = st.one ∧ (freshNS s st m).2.consts = st.consts
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | m + 1 => by
    simp only [freshNS]
    obtain ⟨h1, h2, h3, h4⟩ := freshNS_keep s (fresh s st).2 m
    exact ⟨h1, h2, h3, h4⟩

theorem freshN_length (st : LSt) (m : Nat) : (freshN st m).1.length = m := freshNS_length .field st m

theorem freshN_keep (st : LSt) (m : Nat) : (freshN st m).2.edges = st.edges ∧ (freshN st m).2.zeros = st.zeros ∧
    (freshN st m).2.one = st.one ∧ (freshN st m).2.consts = st.consts := freshNS_keep .field st m

theorem edgeN_good (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) : Good (edgeN op pl srcs m) := by
  intro st hi
  obtain ⟨h1, h2, h3, h4⟩ := freshNS_keep op.targetSort st m
  refine ⟨⟨⟨[⟨op, pl, srcs, (freshNS op.targetSort st m).1⟩], by simp [edgeN, h1]⟩, ⟨[], by simp [edgeN, h2]⟩⟩, ?_, ?_⟩
  · intro w hw; simp only [edgeN, h3] at hw ⊢; exact List.mem_cons_of_mem _ (h1 ▸ hi.1 w hw)
  · intro p hp; simp only [edgeN, h4] at hp ⊢; exact List.mem_cons_of_mem _ (h1 ▸ hi.2 p hp)

theorem edgeN_mem (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) (st : LSt) :
    (⟨op, pl, srcs, (edgeN op pl srcs m st).1⟩ : Edge) ∈ (edgeN op pl srcs m st).2.edges := by
  simp [edgeN]

theorem edgeN_ext (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) (st : LSt) :
    Ext st (edgeN op pl srcs m st).2 := by
  obtain ⟨h1, h2, _, _⟩ := freshNS_keep op.targetSort st m
  exact ⟨⟨[⟨op, pl, srcs, (freshNS op.targetSort st m).1⟩], by simp [edgeN, h1]⟩, ⟨[], by simp [edgeN, h2]⟩⟩

theorem spliceGo_ext (act : Option Nat) : ∀ (es : List Edge) (map : Array (Option Nat)) (st : LSt), Ext st (spliceGo act map es st).2
  | [], _, st => Ext.refl st
  | ed :: es, map, st => by
    unfold spliceGo
    split
    · exact ((gateIndexW_ext _ _ st).trans (edgeN_ext _ _ _ _ _)).trans (spliceGo_ext _ es _ _)
    · exact (edgeN_ext _ _ _ _ st).trans (spliceGo_ext _ es _ _)

theorem spliceGo_good (act : Option Nat) : ∀ (es : List Edge) (map : Array (Option Nat)), Good (spliceGo act map es)
  | [], _ => fun st hi => ⟨Ext.refl st, hi⟩
  | ed :: es, map => fun st hi => by
    unfold spliceGo
    split
    · obtain ⟨e0, i0⟩ := gateIndexW_good _ _ st hi
      obtain ⟨e1, i1⟩ := edgeN_good _ _ _ _ _ i0
      obtain ⟨e2, i2⟩ := spliceGo_good _ es _ _ i1
      exact ⟨(e0.trans e1).trans e2, i2⟩
    · obtain ⟨e1, i1⟩ := edgeN_good ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st hi
      obtain ⟨e2, i2⟩ := spliceGo_good _ es _ _ i1
      exact ⟨e1.trans e2, i2⟩

/-- Pulled back along the final map, the copied edges are the netlist's edges when the activity
wire is on (`On v act`), and the images of the wires defined before stay put. -/
theorem spliceGo_sound (act : Option Nat) (v : Assign) (N : Nat) : ∀ (es : List Edge) (map : Array (Option Nat)) (st : LSt)
    (d : List Nat), orderedFrom es d = true → map.size = N → (∀ ed ∈ es, ∀ t ∈ ed.tgts, t < N) →
    Sat (spliceGo act map es st).2 v → On v act →
      (∀ w ∈ d, mget (spliceGo act map es st).1 w = mget map w) ∧
      (∀ ed ∈ es, edgeOk ed (fun w => v (mget (spliceGo act map es st).1 w)) = true)
  | [], map, st, d, _, _, _, _, _ => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | ed :: es, map, st, d, ho, hsz, htg, hs, hon => by
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hsrc, htgt⟩, hnd⟩, hrest⟩ := ho
    have plain : ∀ (hstep : spliceGo act map (ed :: es) st =
        let r := edgeN ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st
        spliceGo act (setAll map ed.tgts r.1) es r.2),
        (∀ w ∈ d, mget (spliceGo act map (ed :: es) st).1 w = mget map w) ∧
        (∀ e ∈ ed :: es, edgeOk e (fun w => v (mget (spliceGo act map (ed :: es) st).1 w)) = true) := by
      intro hstep
      rw [hstep] at hs ⊢
      let r := edgeN ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st
      let map1 := setAll map ed.tgts r.1
      have hsz1 : map1.size = N := by simp only [map1, size_setAll, hsz]
      obtain ⟨hkeep, hedges⟩ := spliceGo_sound act v N es map1 r.2 (ed.tgts ++ d) hrest hsz1
        (fun e he t ht => htg e (List.mem_cons_of_mem _ he) t ht) hs hon
      have hd1 : ∀ w ∈ d, mget map1 w = mget map w := fun w hw => by
        simp only [mget, map1]
        rw [setAll_not_mem _ _ _ w (fun h => by have := htgt w h; simp_all)]
      refine ⟨fun w hw => (hkeep w (List.mem_append_right _ hw)).trans (hd1 w hw), ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · have hmem : (⟨e.op, e.pl, e.srcs.map (mget map), r.1⟩ : Edge) ∈ (spliceGo act map1 es r.2).2.edges := by
          obtain ⟨⟨es', hes⟩, _⟩ := spliceGo_ext act es map1 r.2
          rw [hes]; exact List.mem_append_right _ (edgeN_mem _ _ _ _ st)
        rw [← hs.1 _ hmem]
        apply edgeOk_congr e ⟨e.op, e.pl, e.srcs.map (mget map), r.1⟩ _ v rfl rfl
        · rw [List.map_map]; apply List.map_congr_left; intro w hw; simp only [Function.comp]
          rw [hkeep w (List.mem_append_right _ (hsrc w hw)), hd1 w (hsrc w hw)]
        · have hl : r.1.length = e.tgts.length := freshNS_length _ _ _
          apply List.ext_getElem (by simp [hl]); intro j h1 h2; simp only [List.getElem_map]
          have hj : j < e.tgts.length := by simpa using h1
          rw [hkeep _ (List.mem_append_left _ (List.getElem_mem hj))]
          have := setAll_mem map e.tgts r.1 hnd hl (fun t ht => hsz ▸ htg e he t ht) j hj
          rw [getD_of_lt _ _ hj, getD_of_lt _ _ (by omega)] at this
          simp only [mget, map1, this, Option.getD_some]
      · exact hedges e he
    cases hop : ed.op with
    | lookup len off =>
      cases hact : act with
      | some a =>
        cases hsrcs : ed.srcs with
        | cons s srest =>
          cases srest with
          | nil =>
            simp only [spliceGo, hop, hact, hsrcs] at hs ⊢
            let g1 := gateIndexW a (mget map s) st
            let r := edgeN (.lookup len off) ed.pl [g1.1] ed.tgts.length g1.2
            let map1 := setAll map ed.tgts r.1
            have hsz1 : map1.size = N := by simp only [map1, size_setAll, hsz]
            obtain ⟨hkeep, hedges⟩ := spliceGo_sound (some a) v N es map1 r.2 (ed.tgts ++ d) hrest hsz1
              (fun e he t ht => htg e (List.mem_cons_of_mem _ he) t ht) hs (hact ▸ hon)
            have hd1 : ∀ w ∈ d, mget map1 w = mget map w := fun w hw => by
              simp only [mget, map1]
              rw [setAll_not_mem _ _ _ w (fun h => by have := htgt w h; simp_all)]
            refine ⟨fun w hw => (hkeep w (List.mem_append_right _ hw)).trans (hd1 w hw), ?_⟩
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · have hmemL : (⟨.lookup len off, e.pl, [g1.1], r.1⟩ : Edge) ∈ (spliceGo (some a) map1 es r.2).2.edges := by
                obtain ⟨⟨es', hes⟩, _⟩ := spliceGo_ext (some a) es map1 r.2
                rw [hes]; exact List.mem_append_right _ (edgeN_mem _ _ _ _ g1.2)
              have hmemG : (⟨.gateIndex, [], [a, mget map s], [g1.1]⟩ : Edge) ∈ (spliceGo (some a) map1 es r.2).2.edges := by
                obtain ⟨⟨es', hes⟩, _⟩ := (edgeN_ext (.lookup len off) e.pl [g1.1] e.tgts.length g1.2).trans (spliceGo_ext (some a) es map1 r.2)
                rw [hes]; exact List.mem_append_right _ (gateIndexW_mem a (mget map s) st)
              have hvG : v g1.1 = Fp61.mul (v a) (v (mget map s)) := edgeOk_gateIndex a (mget map s) g1.1 v (hs.1 _ hmemG)
              have hva : v a = Fp61.one := by simpa [hact, On] using hon
              have hveff : v g1.1 = v (mget map s) := by
                rw [hvG, hva]; apply Fp61.ext; simp [Fp61.mul_val, Fp61.one, Nat.mod_eq_of_lt (v (mget map s)).isLt]
              rw [← hs.1 _ hmemL]
              apply edgeOk_congr e ⟨.lookup len off, e.pl, [g1.1], r.1⟩ _ v hop rfl
              · rw [hsrcs]
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                have hs_in : s ∈ d := hsrc s (by rw [hsrcs]; exact List.mem_cons_self)
                rw [hkeep s (List.mem_append_right _ hs_in), hd1 s hs_in, hveff]
              · have hl : r.1.length = e.tgts.length := freshNS_length _ _ _
                apply List.ext_getElem (by simp [hl])
                intro j h1 h2
                simp only [List.getElem_map]
                have hj : j < e.tgts.length := by simpa using h1
                rw [hkeep _ (List.mem_append_left _ (List.getElem_mem hj))]
                have := setAll_mem map e.tgts r.1 hnd hl (fun t ht => hsz ▸ htg e he t ht) j hj
                rw [getD_of_lt _ _ hj, getD_of_lt _ _ (by omega)] at this
                simp only [mget, map1, this, Option.getD_some]
            · exact hedges e he
          | cons s2 srest2 => rw [← hact]; exact plain (by simp [spliceGo, hop, hact, hsrcs])
        | nil => rw [← hact]; exact plain (by simp [spliceGo, hop, hact, hsrcs])
      | none => rw [← hact]; exact plain (by simp [spliceGo, hop, hact])
    | const _ | add | scale _ | mul | matVec _ _ _ | varMatVec _ _ _ | outer _ _ | rankOneUpdate _ _ | gateIndex =>
      exact plain (by simp [spliceGo, hop])

/-- **Splicing is sound.** If the copied edges hold and the activity wire is on, the netlist
evaluates (both strictly and under totalized lookups) on the argument values and the copies of its
outputs carry its outputs. -/
theorem spliceW_sound (g : Net) (ins : List Nat) (act : Option Nat) (st st' : LSt) (outs : List Nat)
    (h : spliceW g ins act st = .ok (outs, st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign), Sat st' v → On v act →
      ∃ u, g.evalWiresTotal (ins.map v) = some u ∧ outs.map v = g.outputs.map u := by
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
  obtain ⟨e1, i1⟩ := spliceGo_good act g.edges map0 st hi
  refine ⟨e1, i1, fun v hs hon => ?_⟩
  have hsz : map0.size = N := by simp [map0, size_setAll, N]
  obtain ⟨hkeep, hedges⟩ := spliceGo_sound act v N g.edges map0 st g.inputs ho hsz
    (fun ed hed t ht => htg ed hed t ht) hs hon
  generalize hM : (spliceGo act map0 g.edges st).1 = M at hkeep hedges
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
  refine ⟨u, Net.evalWires_eq_total (by simp only [Net.evalWires, hxl, ↓reduceIte]; exact hu), ?_⟩
  simp only [List.map_map]
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp]
  have := huniq w (hdef w (hout w hw))
  simp only [a] at this
  exact this

/-! ## `Gamma`: the predicate bit, the arm gates, the merge -/

def IsBit (v : Assign) (w : Nat) : Prop := iv (v w) = 0 ∨ iv (v w) = 1

theorem nonzeroL_good (p : Lv) (act : Option Nat) : Good (nonzeroL p act) := by
  intro st hi
  unfold nonzeroL
  split
  · exact ⟨Ext.refl st, hi⟩
  · obtain ⟨e1, i1⟩ := konstW_good Fp61.zero st hi
    obtain ⟨e2, i2⟩ := eqW_good p.wire _ act _ i1
    obtain ⟨e3, i3⟩ := oneW_good _ i2
    obtain ⟨e4, i4⟩ := subW_good _ _ _ i3
    exact ⟨e1.trans (e2.trans (e3.trans e4)), i4⟩

theorem nonzeroL_sound (p : Lv) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign) (P : Val)
    (hs : Sat (nonzeroL p act st).2 v) (hon : On v act) (hp : R v p P) :
    IsBit v (nonzeroL p act st).1 ∧ (iv (v (nonzeroL p act st).1) = 1 ↔ P.asWord ≠ 0) := by
  unfold nonzeroL at hs ⊢
  split
  · rename_i h1
    have h2 := hp.2 1 h1
    have h0 := hp.1
    simp only [Nat.pow_one] at h2
    simp only [IsBit, iv]
    rw [h0]
    refine ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩
  · rename_i h1
    rw [if_neg h1] at hs
    let s1 := konstW Fp61.zero st
    let s2 := eqW p.wire s1.1 act s1.2
    let s3 := oneW s2.2
    obtain ⟨e1, i1⟩ := konstW_good Fp61.zero st hi
    obtain ⟨e2, i2⟩ := eqW_good p.wire s1.1 act s1.2 i1
    obtain ⟨e3, i3⟩ := oneW_good s2.2 i2
    have hs3 : Sat s3.2 v := Sat.of_ext (subW_ext _ _ _) hs
    have hs2 : Sat s2.2 v := Sat.of_ext e3 hs3
    have hs1 : Sat s1.2 v := Sat.of_ext e2 hs2
    obtain ⟨hb, he⟩ := eqW_sound p.wire s1.1 act s1.2 i1 v hs2 hon
    have hz : v s1.1 = Fp61.zero := konstW_val _ _ v hs1
    have hn := notBit_val s3.1 s2.1 s3.2 v hs (oneW_val _ i2 v hs3) hb
    have hpz : v p.wire = v s1.1 ↔ P.asWord = 0 := by
      rw [hz]; constructor
      · intro h; rw [← hp.1, h]; rfl
      · intro h; apply Fp61.ext; rw [hp.1, h]; rfl
    show IsBit v (subW s3.1 s2.1 s3.2).1 ∧ (iv (v (subW s3.1 s2.1 s3.2).1) = 1 ↔ P.asWord ≠ 0)
    have hiff := he.trans hpz
    simp only [s1, s2, s3] at hb hiff hn ⊢
    simp only [IsBit, iv] at hb hiff hn ⊢
    rw [hn]
    constructor
    · omega
    · constructor
      · intro h1 h0; have := hiff.mpr h0; omega
      · intro h0; rcases hb with hb | hb
        · omega
        · exact absurd (hiff.mp hb) h0

theorem armActs_good (nz : Nat) (act : Option Nat) : Good (armActs nz act) := by
  intro st hi
  cases act with
  | none =>
    obtain ⟨e1, i1⟩ := oneW_good st hi
    obtain ⟨e2, i2⟩ := subW_good _ nz _ i1
    exact ⟨e1.trans e2, i2⟩
  | some a =>
    obtain ⟨e1, i1⟩ := edge1_good .mul [] [a, nz] st hi
    obtain ⟨e2, i2⟩ := subW_good a _ _ i1
    exact ⟨e1.trans e2, i2⟩

theorem armActs_sound (nz : Nat) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign)
    (hs : Sat (armActs nz act st).2 v) (hon : On v act) (hb : IsBit v nz) :
    (iv (v nz) = 1 → On v (some (armActs nz act st).1.1)) ∧
    (iv (v nz) = 0 → On v (some (armActs nz act st).1.2)) := by
  simp only [On, IsBit] at hb ⊢
  cases act with
  | none =>
    simp only [armActs] at hs ⊢
    have i1 := (oneW_good st hi).2
    have hone := oneW_val st hi v (Sat.of_ext (subW_ext _ _ _) hs)
    have h := subW_val _ nz _ v hs
    rw [hone, iv_one] at h
    have := iv_lt (v (subW (oneW st).1 nz (oneW st).2).1); have := iv_nonneg (v (subW (oneW st).1 nz (oneW st).2).1)
    refine ⟨fun h1 => Fp61.ext ?_, fun h0 => Fp61.ext ?_⟩
    · simp only [iv] at h1; show (v nz).val = 1; omega
    · simp only [iv] at h h0; show _ = 1; rw [h0] at h; omega
  | some a =>
    simp only [On] at hon
    simp only [armActs] at hs ⊢
    let s1 := mulW a nz st
    have hs1 : Sat s1.2 v := Sat.of_ext (subW_ext _ _ _) hs
    have hm : v s1.1 = Fp61.mul (v a) (v nz) := edgeOk_mul _ _ _ v (hs1.1 _ (edge1_mem _ _ _ st))
    have h := subW_val a s1.1 s1.2 v hs
    rw [hon, iv_one] at h
    rw [hon] at hm
    have hmv : iv (v s1.1) = iv (v nz) := by
      rw [hm, iv_mul, iv_one, Int.one_mul]; exact Int.emod_eq_of_lt (iv_nonneg _) (iv_lt _)
    have := iv_lt (v (subW a s1.1 s1.2).1); have := iv_nonneg (v (subW a s1.1 s1.2).1)
    refine ⟨fun h1 => Fp61.ext ?_, fun h0 => Fp61.ext ?_⟩
    · have : iv (v s1.1) = 1 := by omega
      simp only [iv] at this; show (v s1.1).val = 1; omega
    · show (v (subW a s1.1 s1.2).1).val = 1; simp only [iv] at *; rw [hmv, h0] at h; omega

theorem mergeL_good (nz : Nat) : ∀ (ts es : List Lv), Good (mergeL nz ts es)
  | t :: ts, e :: es => fun st hi => by
    unfold mergeL
    split
    · exact mergeL_good nz ts es st hi
    · obtain ⟨e1, i1⟩ := muxW_good nz t.wire e.wire st hi
      obtain ⟨e2, i2⟩ := mergeL_good nz ts es _ i1
      exact ⟨e1.trans e2, i2⟩
  | [], _ => fun st hi => by simp only [mergeL]; exact ⟨Ext.refl st, hi⟩
  | _ :: _, [] => fun st hi => by simp only [mergeL]; exact ⟨Ext.refl st, hi⟩

theorem mergeBits_lt (v : Assign) (nz : Nat) (hb : IsBit v nz) (t e : Lv) (y : Val)
    (ht : iv (v nz) = 1 → R v t y) (he : iv (v nz) = 0 → R v e y) :
    ∀ b, mergeBits t.bits e.bits = some b → y.asWord < 2 ^ b := by
  intro b hb'
  cases hta : t.bits <;> cases hea : e.bits <;> rw [hta, hea] at hb' <;> simp only [mergeBits] at hb' <;>
    try cases hb'
  rename_i a c
  rcases hb with h | h
  · exact Nat.lt_of_lt_of_le ((he h).2 c hea) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  · exact Nat.lt_of_lt_of_le ((ht h).2 a hta) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))

/-- The merge carries the taken arm's values, with the max width. -/
theorem mergeL_sound (nz : Nat) (v : Assign) (hb : IsBit v nz) :
    ∀ (ts es : List Lv) (ys : List Val) (st : LSt), Inv st → Sat (mergeL nz ts es st).2 v →
      ts.length = es.length → (iv (v nz) = 1 → Forall2 (R v) ts ys) →
      (iv (v nz) = 0 → Forall2 (R v) es ys) → Forall2 (R v) (mergeL nz ts es st).1 ys
  | [], [], ys, st, _, _, _, ht, he => by
    rcases hb with h | h
    · cases he h; exact .nil
    · cases ht h; exact .nil
  | t :: ts, e :: es, ys, st, hi, hs, hl, ht, he => by
    have key : ∀ y yr, (iv (v nz) = 1 → R v t y ∧ Forall2 (R v) ts yr) →
        (iv (v nz) = 0 → R v e y ∧ Forall2 (R v) es yr) → ys = y :: yr →
        Forall2 (R v) (mergeL nz (t :: ts) (e :: es) st).1 ys := by
      intro y yr hty hey hys
      subst hys
      have hbits := mergeBits_lt v nz hb t e y (fun h => (hty h).1) (fun h => (hey h).1)
      unfold mergeL at hs ⊢
      split
      · rename_i hw
        rw [if_pos hw] at hs
        refine .cons ⟨?_, hbits⟩ (mergeL_sound nz v hb ts es yr st hi hs (by simpa using hl)
          (fun h => (hty h).2) (fun h => (hey h).2))
        rcases hb with h | h
        · rw [hw]; exact (hey h).1.1
        · exact (hty h).1.1
      · rename_i hw
        rw [if_neg hw] at hs
        have i1 := (muxW_good nz t.wire e.wire st hi).2
        have hsm : Sat (muxW nz t.wire e.wire st).2 v := Sat.of_ext (mergeL_good nz ts es _ i1).1 hs
        have hmux := muxW_sound nz t.wire e.wire st hi v hsm hb
        refine .cons ⟨?_, hbits⟩ (mergeL_sound nz v hb ts es yr _ i1 hs (by simpa using hl)
          (fun h => (hty h).2) (fun h => (hey h).2))
        show (v (muxW nz t.wire e.wire st).1).val = _
        rw [hmux]
        rcases hb with h | h
        · rw [if_neg (by omega)]; exact (hey h).1.1
        · rw [if_pos h]; exact (hty h).1.1
    rcases hb with h | h
    · cases he h with
      | cons hy hr => exact key _ _ (fun h1 => by omega) (fun _ => ⟨hy, hr⟩) rfl
    · cases ht h with
      | cons hy hr => exact key _ _ (fun _ => ⟨hy, hr⟩) (fun h0 => by omega) rfl
  | [], _ :: _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl

/-! ## Regions, node lists, nodes -/

theorem iterateL_sound (f : List Lv → LM (List Lv)) (sem : List Val → Option (List Val)) (act : Option Nat)
    (hf : ∀ c st c' st', f c st = .ok (c', st') → Inv st → Ext st st' ∧ Inv st' ∧
      ∀ v xs, Sat st' v → On v act → Forall2 (R v) c xs → ∃ ys, sem xs = some ys ∧ Forall2 (R v) c' ys) :
    ∀ n c st c' st', iterateL f n c st = .ok (c', st') → Inv st → Ext st st' ∧ Inv st' ∧
      ∀ v xs, Sat st' v → On v act → Forall2 (R v) c xs → ∃ ys, iterateO sem n xs = some ys ∧ Forall2 (R v) c' ys
  | 0, c, st, c', st', h, hi => by
    simp only [iterateL, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl _, hi, fun v xs _ _ hc => ⟨xs, rfl, hc⟩⟩
  | n + 1, c, st, c', st', h, hi => by
    simp only [iterateL, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨c1, st1⟩ := r
      obtain ⟨e1, i1, h1⟩ := hf c st c1 st1 hr hi
      obtain ⟨e2, i2, h2⟩ := iterateL_sound f sem act hf n c1 st1 c' st' h i1
      refine ⟨e1.trans e2, i2, fun v xs hs hon hc => ?_⟩
      obtain ⟨ys1, hy1, hr1⟩ := h1 v xs (Sat.of_ext e2 hs) hon hc
      obtain ⟨ys2, hy2, hr2⟩ := h2 v ys1 hs hon hr1
      exact ⟨ys2, by simp [iterateO, hy1, hy2], hr2⟩

theorem asFp_val {x : Val} (h : x.asWord < p61) : x.asFp.val = x.asWord := by
  cases x with
  | w n => exact ofNat_val_of_lt h
  | f a => rfl

theorem map_asFp (v : Assign) : ∀ (ls : List Lv) (xs : List Val), Forall2 (R v) ls xs →
    (ls.map Lv.wire).map v = xs.map Val.asFp
  | [], [], _ => rfl
  | _ :: ls, _ :: xs, .cons h hr => by simp [h.fp, map_asFp v ls xs hr]

theorem box_outs (v u : Assign) : ∀ (os : List Nat) (ws : List Nat), os.map v = ws.map u →
    Forall2 (R v) (os.map fun w => (⟨w, none⟩ : Lv)) (ws.map fun w => Val.f (u w))
  | [], [], _ => .nil
  | o :: os, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons ⟨by simp [h.1], fun b hb => by cases hb⟩ (box_outs v u os ws h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

def RegOk (act : Option Nat) (st st' : LSt) (ins outs : List Lv) (sem : List Val → Option (List Val)) : Prop :=
  Ext st st' ∧ Inv st' ∧ ∀ v xs, Sat st' v → On v act → Forall2 (R v) ins xs →
    ∃ ys, sem xs = some ys ∧ Forall2 (R v) outs ys

def NodesOk (act : Option Nat) (st st' : LSt) (ins : List Lv) (vals vals' : List (List Lv))
    (sem : List Val → List (List Val) → Option (List (List Val))) : Prop :=
  Ext st st' ∧ Inv st' ∧ ∀ v xs ys, Sat st' v → On v act → Forall2 (R v) ins xs →
    Forall2 (Forall2 (R v)) vals ys → ∃ ys', sem xs ys = some ys' ∧ Forall2 (Forall2 (R v)) vals' ys'

def NodeOk (act : Option Nat) (st st' : LSt) (ins : List Lv) (vals : List (List Lv)) (o : List Lv)
    (sem : List Val → List (List Val) → Option (List Val)) : Prop :=
  Ext st st' ∧ Inv st' ∧ ∀ v xs ys, Sat st' v → On v act → Forall2 (R v) ins xs →
    Forall2 (Forall2 (R v)) vals ys → ∃ zs, sem xs ys = some zs ∧ Forall2 (R v) o zs

/-! ## The hinted wrappers: hints change no constraint -/

theorem wordOpH_sound (op : WOp) (x y : Lv) (act : Option Nat) (st st' : LSt) (l : Lv)
    (h : wordOpH op x y act st = .ok (l, st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ WordOk act x y l st' op.eval := by
  unfold wordOpH at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨l1, st1⟩ := r
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨e1, i1, hw⟩ := wordOpL_sound op x y act st st1 l1 hr hi
  exact ⟨e1.annot_right _ _, i1.annot _ _, fun v X Y hs => hw v X Y hs⟩

theorem splitH_sound (x : Lv) (k : Nat) (act : Option Nat) (st st' : LSt) (q r : Lv)
    (h : splitH x k act st = .ok ((q, r), st')) (hi : Inv st) :
    Ext st st' ∧ Inv st' ∧ ∀ (v : Assign) (X : Val), Sat st' v → On v act → R v x X →
      R v q (.w (X.asWord / 2 ^ k)) ∧ R v r (.w (X.asWord % 2 ^ k)) := by
  unfold splitH at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i res hr
  obtain ⟨⟨q1, r1⟩, st1⟩ := res
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨e1, i1, hs⟩ := splitL_sound x k act st st1 q1 r1 hr hi
  exact ⟨e1.annot_right _ _, i1.annot _ _, fun v X hsat => hs v X hsat⟩

theorem nonzeroH_good (p : Lv) (act : Option Nat) : Good (nonzeroH p act) := fun st hi =>
  ⟨(nonzeroL_good p act st hi).1.annot_right _ _, (nonzeroL_good p act st hi).2.annot _ _⟩

theorem nonzeroH_sound (p : Lv) (act : Option Nat) (st : LSt) (hi : Inv st) (v : Assign) (P : Val)
    (hs : Sat (nonzeroH p act st).2 v) (hon : On v act) (hp : R v p P) :
    IsBit v (nonzeroH p act st).1 ∧ (iv (v (nonzeroH p act st).1) = 1 ↔ P.asWord ≠ 0) :=
  nonzeroL_sound p act st hi v P hs hon hp

theorem node_const (c : Nat) (ins : List Lv) (act : Option Nat) (vals : List (List Lv)) (st st' : LSt)
    (o : List Lv) (h : lowerNode (.const c) ins act vals st = .ok (o, st')) (hi : Inv st) :
    NodeOk act st st' ins vals o (evalNode (.const c)) := by
  simp only [lowerNode] at h
  split at h
  · cases h
  rename_i hc
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨e1, i1⟩ := konstW_good (Fp61.ofNat c) st hi
  refine ⟨e1, i1, fun v xs ys hs _ _ _ => ⟨_, rfl, .cons ⟨?_, fun b hb => ?_⟩ .nil⟩⟩
  · have hlt := lt_bitlen c
    have h59 : bitlen c ≤ 59 := by simp only [maxBits] at hc; omega
    rw [konstW_val _ _ v hs, Val.asWord_w]
    exact ofNat_val_of_lt (lt_p_of_bits h59 hlt)
  · cases hb; exact lt_bitlen c

theorem node_word (op : WOp) (a b : Port) (ins : List Lv) (act : Option Nat) (vals : List (List Lv))
    (st st' : LSt) (o : List Lv) (h : lowerNode (.word op a b) ins act vals st = .ok (o, st')) (hi : Inv st) :
    NodeOk act st st' ins vals o (evalNode (.word op a b)) := by
  simp only [lowerNode, bind, Except.bind] at h
  cases hx : getL ins vals a with
  | error e => simp [hx] at h
  | ok x =>
  cases hy : getL ins vals b with
  | error e => simp [hx, hy] at h
  | ok y =>
  simp only [hx, hy] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨l, st1⟩ := r
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨e1, i1, hw⟩ := wordOpH_sound op x y act st st1 l hr hi
  refine ⟨e1, i1, fun v xs ys hs hon hin hv => ?_⟩
  obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
  obtain ⟨Y, hY, hry⟩ := getL_sound v ins xs vals ys hin hv b y hy
  exact ⟨_, by simp [evalNode, hX, hY], .cons (hw v X Y hs hon hrx hry) .nil⟩

theorem node_shift (op : PShift) (a : Port) (k : Nat) (ins : List Lv) (act : Option Nat)
    (vals : List (List Lv)) (st st' : LSt) (o : List Lv)
    (h : lowerNode (.shift op a k) ins act vals st = .ok (o, st')) (hi : Inv st) :
    NodeOk act st st' ins vals o (evalNode (.shift op a k)) := by
  simp only [lowerNode, bind, Except.bind] at h
  cases hx : getL ins vals a with
  | error e => simp [hx] at h
  | ok x =>
  cases hw : widthOf x with
  | error e => simp [hx, hw] at h
  | ok bx =>
  simp only [hx, hw] at h
  split at h
  · cases h
  rename_i hk
  have hk' : k < 64 := by omega
  cases op with
  | lsl =>
    simp only at h
    split at h
    · cases h
    rename_i hb
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, i1⟩ := edge1_good (.scale (Fp61.ofNat (2 ^ k))) [] [x.wire] st hi
    refine ⟨e1, i1, fun v xs ys hs hon hin hv => ?_⟩
    obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
    obtain ⟨hbx, hXb, hvx⟩ := hrx.width hw
    simp only [maxBits] at hb
    have hlt : X.asWord * 2 ^ k < 2 ^ (bx + k) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hXb (Nat.two_pow_pos _)
    have h59 : 2 ^ (bx + k) ≤ 2 ^ 59 := pow_le59 (by omega)
    rw [pow59_lit] at h59
    have hk59 : 2 ^ k ≤ 2 ^ 59 := pow_le59 (by omega)
    rw [pow59_lit] at hk59
    have hsc := edgeOk_scale _ _ _ v (hs.1 _ (edge1_mem _ _ _ st))
    have hval : (v (scaleW (Fp61.ofNat (2 ^ k)) x.wire st).1).val = X.asWord * 2 ^ k := by
      show (v (edge1 _ _ _ st).1).val = _
      rw [hsc, Fp61.mul_val, ofNat_val_of_lt (by rw [p61_lit]; omega), hvx, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by rw [p61_lit]; omega)
    refine ⟨_, by simp [evalNode, hX, hk']; rfl, .cons ⟨?_, fun b hb' => ?_⟩ .nil⟩
    · rw [hval, Val.asWord_w, PShift.eval, w64_lit]; omega
    · cases hb'; rw [Val.asWord_w, PShift.eval, w64_lit, Nat.mod_eq_of_lt (by omega)]; exact hlt
  | lsr | asr =>
    simp only at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨⟨q, rr⟩, st1⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, i1, hsp⟩ := splitH_sound x k act st st1 q rr hr hi
    refine ⟨e1, i1, fun v xs ys hs hon hin hv => ?_⟩
    obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
    obtain ⟨hbx, hXb, _⟩ := hrx.width hw
    have h63 : X.asWord < 2 ^ 63 := Nat.lt_of_lt_of_le hXb (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨_, by simp [evalNode, hX, hk']; rfl, .cons ?_ .nil⟩
    first
      | (simp only [PShift.eval, h63, ↓reduceIte]; exact (hsp v X hs hon hrx).1)
      | exact (hsp v X hs hon hrx).1

theorem node_embed (a : Port) (ins : List Lv) (act : Option Nat) (vals : List (List Lv)) (st st' : LSt)
    (o : List Lv) (h : lowerNode (.embed a) ins act vals st = .ok (o, st')) (hi : Inv st) :
    NodeOk act st st' ins vals o (evalNode (.embed a)) := by
  simp only [lowerNode, bind, Except.bind] at h
  cases hx : getL ins vals a with
  | error e => simp [hx] at h
  | ok x =>
  simp only [hx, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨Ext.refl st, hi, fun v xs ys _ _ hin hv => ?_⟩
  obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
  have hv' : (Fp61.ofNat X.asWord).val = X.asWord := ofNat_val_of_lt hrx.lt_p
  refine ⟨_, by simp [evalNode, hX]; rfl, .cons ⟨?_, fun b hb => ?_⟩ .nil⟩
  · rw [Val.asWord_f, hv']; exact hrx.1
  · rw [Val.asWord_f, hv']; exact hrx.2 b hb

theorem node_narrow (bits : Nat) (a : Port) (ins : List Lv) (act : Option Nat) (vals : List (List Lv))
    (st st' : LSt) (o : List Lv) (h : lowerNode (.narrow bits a) ins act vals st = .ok (o, st'))
    (hi : Inv st) : NodeOk act st st' ins vals o (evalNode (.narrow bits a)) := by
  simp only [lowerNode, bind, Except.bind] at h
  cases hx : getL ins vals a with
  | error e => simp [hx] at h
  | ok x =>
  simp only [hx] at h
  split at h
  · cases h
  rename_i hb
  simp only [maxBits] at hb
  have ev : ∀ v xs ys X, Sat st' v → Forall2 (R v) ins xs → Forall2 (Forall2 (R v)) vals ys →
      getV xs ys a = some X → evalNode (.narrow bits a) xs ys = some [.w X.asFp.val] := by
    intro v xs ys X _ _ _ hX; simp [evalNode, hX]
  have checked : ∀ hs0, st' = annot hs0 st (checkRange x.wire bits act st) →
      NodeOk act st st' ins vals [⟨x.wire, some bits⟩] (evalNode (.narrow bits a)) := by
    intro hs0 hst
    subst hst
    obtain ⟨e1, i1⟩ := checkRange_good x.wire bits act st hi
    refine ⟨e1.annot_right _ _, i1.annot _ _, fun v xs ys hs hon hin hv => ?_⟩
    rw [sat_annot] at hs
    obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
    have hlt := checkRange_sound x.wire bits act st hi v hs hon (by omega)
    refine ⟨_, ev v xs ys X hs hin hv hX, .cons ⟨?_, fun b hb' => ?_⟩ .nil⟩
    · rw [Val.asWord_w, asFp_val hrx.lt_p]; exact hrx.1
    · cases hb'; rw [Val.asWord_w, asFp_val hrx.lt_p, ← hrx.1]; exact hlt
  cases hxb : x.bits with
  | none =>
    simp only [hxb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact checked _ rfl
  | some b =>
    simp only [hxb] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Ext.refl st, hi, fun v xs ys hs _ hin hv => ?_⟩
      obtain ⟨X, hX, hrx⟩ := getL_sound v ins xs vals ys hin hv a x hx
      refine ⟨_, ev v xs ys X hs hin hv hX, .cons ⟨?_, fun b' hb' => ?_⟩ .nil⟩
      · rw [Val.asWord_w, asFp_val hrx.lt_p]; exact hrx.1
      · rw [Val.asWord_w, asFp_val hrx.lt_p]; exact hrx.2 b' hb'
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact checked _ rfl

theorem node_box (hg : Net) (args : List Port) (ins : List Lv) (act : Option Nat) (vals : List (List Lv))
    (st st' : LSt) (o : List Lv) (h : lowerNode (.box hg args) ins act vals st = .ok (o, st'))
    (hi : Inv st) : NodeOk act st st' ins vals o (evalNode (.box hg args)) := by
  simp only [lowerNode, bind, Except.bind] at h
  cases ha : args.mapM (getL ins vals) with
  | error e => simp [ha] at h
  | ok argv =>
  simp only [ha] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨os, st1⟩ := r
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨e1, i1, hsp⟩ := spliceW_sound hg _ act st st1 os hr hi
  refine ⟨e1, i1, fun v xs ys hs hon hin hv => ?_⟩
  obtain ⟨zs, hzs, hrz⟩ := mapM_getL_sound v ins xs vals ys hin hv args argv ha
  obtain ⟨u, hu, hou⟩ := hsp v hs hon
  rw [map_asFp v argv zs hrz] at hu
  exact ⟨_, by simp [evalNode, hzs, boxEval, hu], box_outs v u os hg.outputs hou⟩

mutual
theorem lowerRegion_sound : ∀ (r : Region) (ins : List Lv) (act : Option Nat) (st st' : LSt) (outs : List Lv),
    lowerRegion r ins act st = .ok (outs, st') → Inv st → RegOk act st st' ins outs r.eval
  | .mk tys nodes os, ins, act, st, st', outs, h, hi => by
    simp only [lowerRegion, bind, Except.bind] at h
    split at h
    · cases h
    rename_i hlen
    simp only [pure, Except.pure] at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨vals, st1⟩ := r
    split at h
    · cases h
    rename_i ls hls
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e1, i1, hn⟩ := lowerNodes_sound nodes ins act [] st st1 vals hr hi
    refine ⟨e1, i1, fun v xs hs hon hin => ?_⟩
    obtain ⟨ys, hys, hry⟩ := hn v xs [] hs hon hin .nil
    obtain ⟨zs, hzs, hrz⟩ := mapM_getL_sound v ins xs vals ys hin hry os ls hls
    have hl : xs.length = tys.length := by rw [← hin.length_eq]; simpa using hlen
    exact ⟨zs, by simp [Region.eval, hl, hys, hzs], hrz⟩

theorem lowerNodes_sound : ∀ (ns : List Node) (ins : List Lv) (act : Option Nat) (vals : List (List Lv))
    (st st' : LSt) (vals' : List (List Lv)), lowerNodes ns ins act vals st = .ok (vals', st') → Inv st →
    NodesOk act st st' ins vals vals' (evalNodes ns)
  | [], ins, act, vals, st, st', vals', h, hi => by
    simp only [lowerNodes, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl _, hi, fun v xs ys _ _ _ hv => ⟨ys, rfl, hv⟩⟩
  | n :: ns, ins, act, vals, st, st', vals', h, hi => by
    simp only [lowerNodes, bind, Except.bind] at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨o, st1⟩ := r
    obtain ⟨e1, i1, h1⟩ := lowerNode_sound n ins act vals st st1 o hr hi
    obtain ⟨e2, i2, h2⟩ := lowerNodes_sound ns ins act (vals ++ [o]) st1 st' vals' h i1
    refine ⟨e1.trans e2, i2, fun v xs ys hs hon hin hv => ?_⟩
    obtain ⟨zs, hzs, hrz⟩ := h1 v xs ys (Sat.of_ext e2 hs) hon hin hv
    obtain ⟨ys', hys', hry⟩ := h2 v xs (ys ++ [zs]) hs hon hin (hv.append hrz)
    exact ⟨ys', by simp [evalNodes, hzs, hys'], hry⟩

theorem lowerNode_sound : ∀ (n : Node) (ins : List Lv) (act : Option Nat) (vals : List (List Lv))
    (st st' : LSt) (o : List Lv), lowerNode n ins act vals st = .ok (o, st') → Inv st →
    NodeOk act st st' ins vals o (evalNode n)
  | .const c, ins, act, vals, st, st', o, h, hi => node_const c ins act vals st st' o h hi
  | .word op a b, ins, act, vals, st, st', o, h, hi => node_word op a b ins act vals st st' o h hi
  | .shift op a k, ins, act, vals, st, st', o, h, hi => node_shift op a k ins act vals st st' o h hi
  | .embed a, ins, act, vals, st, st', o, h, hi => node_embed a ins act vals st st' o h hi
  | .narrow bits a, ins, act, vals, st, st', o, h, hi => node_narrow bits a ins act vals st st' o h hi
  | .box hg args, ins, act, vals, st, st', o, h, hi => node_box hg args ins act vals st st' o h hi
  | .theta trip args body, ins, act, vals, st, st', o, h, hi => by
    simp only [lowerNode, bind, Except.bind] at h
    cases ha : args.mapM (getL ins vals) with
    | error e => simp [ha] at h
    | ok argv =>
    simp only [ha] at h
    obtain ⟨e1, i1, hit⟩ := iterateL_sound (fun c => lowerRegion body c act) body.eval act
      (fun c st c' st' hc hi => lowerRegion_sound body c act st st' c' hc hi) trip argv st o st' h hi
    refine ⟨e1, i1, fun v xs ys hs hon hin hv => ?_⟩
    obtain ⟨zs, hzs, hrz⟩ := mapM_getL_sound v ins xs vals ys hin hv args argv ha
    obtain ⟨ws, hws, hrw⟩ := hit v zs hs hon hrz
    exact ⟨ws, by simp [evalNode, hzs, hws], hrw⟩
  | .gamma pred args t e, ins, act, vals, st, st', o, h, hi => by
    simp only [lowerNode, bind, Except.bind] at h
    cases hp : getL ins vals pred with
    | error err => simp [hp] at h
    | ok p =>
    cases ha : args.mapM (getL ins vals) with
    | error err => simp [hp, ha] at h
    | ok argv =>
    simp only [hp, ha] at h
    let s1 := nonzeroH p act st
    let s2 := armActs s1.1 act s1.2
    obtain ⟨e1, i1⟩ := nonzeroH_good p act st hi
    obtain ⟨e2, i2⟩ := armActs_good s1.1 act s1.2 i1
    split at h
    · cases h
    rename_i rt hrt
    obtain ⟨tv, st3⟩ := rt
    split at h
    · cases h
    rename_i re hre
    obtain ⟨ev, st4⟩ := re
    split at h
    · cases h
    rename_i hlen
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have ho : o = (mergeL s1.1 tv ev st4).1 := by rw [h]
    have hst : st' = (mergeL s1.1 tv ev st4).2 := by rw [h]
    subst ho hst
    obtain ⟨e3, i3, ht⟩ := lowerRegion_sound t argv (some s2.1.1) s2.2 st3 tv hrt i2
    obtain ⟨e4, i4, he⟩ := lowerRegion_sound e argv (some s2.1.2) st3 st4 ev hre i3
    obtain ⟨e5, i5⟩ := mergeL_good s1.1 tv ev st4 i4
    refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), i5, fun v xs ys hs hon hin hv => ?_⟩
    have hs4 : Sat st4 v := Sat.of_ext e5 hs
    have hs3 : Sat st3 v := Sat.of_ext e4 hs4
    have hs2 : Sat s2.2 v := Sat.of_ext e3 hs3
    have hs1 : Sat s1.2 v := Sat.of_ext e2 hs2
    obtain ⟨P, hP, hrp⟩ := getL_sound v ins xs vals ys hin hv pred p hp
    obtain ⟨zs, hzs, hrz⟩ := mapM_getL_sound v ins xs vals ys hin hv args argv ha
    obtain ⟨hbit, hnz⟩ := nonzeroH_sound p act st hi v P hs1 hon hrp
    obtain ⟨hat, hae⟩ := armActs_sound s1.1 act s1.2 i1 v hs2 hon hbit
    have hl : tv.length = ev.length := by simpa using hlen
    by_cases hP0 : P.asWord ≠ 0
    · have h1 : iv (v s1.1) = 1 := hnz.mpr hP0
      obtain ⟨ws, hws, hrw⟩ := ht v zs hs3 (hat h1) hrz
      refine ⟨ws, by simp [evalNode, hP, hzs, hP0, hws], ?_⟩
      exact mergeL_sound s1.1 v hbit tv ev ws st4 i4 hs hl (fun _ => hrw) (fun h0 => by omega)
    · have h0 : iv (v s1.1) = 0 := by
        rcases hbit with h | h
        · exact h
        · exact absurd (hnz.mp h) hP0
      obtain ⟨ws, hws, hrw⟩ := he v zs hs4 (hae h0) hrz
      refine ⟨ws, by simp [evalNode, hP, hzs]; simp at hP0; simp [hP0, hws], ?_⟩
      exact mergeL_sound s1.1 v hbit tv ev ws st4 i4 hs hl (fun h1 => by omega) (fun _ => hrw)
end

/-! ## The top-level circuit -/

/-- What the theorem needs of the public inputs: a word input below its declared width. Every
input list `check_public` accepts satisfies it (`check_public` also checks value kinds and
`Index < p`, which the theorem does not need). -/
def PubOk : List Ty → List Nat → List Val → Prop
  | [], _, [] => True
  | t :: ts, b :: bs, x :: xs => (t = .word → x.asWord < 2 ^ b) ∧ PubOk ts bs xs
  | _, _, _ => False

theorem Forall2.map_left {α β γ : Type} {P : γ → β → Prop} (f : α → γ) :
    ∀ {as : List α} {bs : List β}, Forall2 P (as.map f) bs → Forall2 (fun a b => P (f a) b) as bs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (Forall2.map_left f hr)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem Forall2.map_left' {α β γ : Type} {P : γ → β → Prop} (f : α → γ) :
    ∀ {as : List α} {bs : List β}, Forall2 (fun a b => P (f a) b) as bs → Forall2 P (as.map f) bs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (Forall2.map_left' f hr)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem inputLvs_sound : ∀ (tys : List Ty) (bs : List Nat) (st st' : LSt) (ins : List Lv),
    inputLvs tys bs st = .ok (ins, st') → Inv st →
    Ext st st' ∧ Inv st' ∧ ins.length = tys.length ∧
      ∀ v xs, Forall2 (fun l x => (v (Lv.wire l)).val = Val.asWord x) ins xs →
        PubOk tys bs xs → Forall2 (R v) ins xs
  | [], _, st, st', ins, h, hi => by
    simp only [inputLvs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl _, hi, rfl, fun v xs hx _ => by cases hx; exact .nil⟩
  | _ :: _, [], st, st', ins, h, hi => by simp [inputLvs] at h
  | t :: ts, b :: bs, st, st', ins, h, hi => by
    have hf : ∀ s, Ext st (fresh s st).2 ∧ Inv (fresh s st).2 := fun s => ⟨⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩, hi⟩
    have tail : ∀ (s : WSort) (bits : Option Nat) (rest : List Lv) (st2 : LSt),
        inputLvs ts bs (fresh s st).2 = .ok (rest, st2) → ins = ⟨(fresh s st).1, bits⟩ :: rest → st' = st2 →
        (∀ b', bits = some b' → t = .word ∧ b' = b) →
        Ext st st' ∧ Inv st' ∧ ins.length = (t :: ts).length ∧
          ∀ v xs, Forall2 (fun l x => (v (Lv.wire l)).val = Val.asWord x) ins xs →
            PubOk (t :: ts) (b :: bs) xs → Forall2 (R v) ins xs := by
      intro s bits rest st2 hr hins hst hb
      subst hins
      obtain ⟨e2, i2, hl2, h2⟩ := inputLvs_sound ts bs _ st2 rest hr (hf s).2
      rw [hst]
      refine ⟨(hf s).1.trans e2, i2, by simp [hl2], fun v xs hx hp => ?_⟩
      cases hx with
      | cons hx0 hxs =>
        simp only [PubOk] at hp
        refine .cons ⟨hx0, fun b' hb' => ?_⟩ (h2 v _ hxs hp.2)
        obtain ⟨ht, rfl⟩ := hb b' hb'
        exact hp.1 ht
    cases t with
    | word =>
      simp only [inputLvs, bind, Except.bind, reduceCtorEq, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i r hr
      obtain ⟨rest, st2⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tail _ _ rest st2 hr rfl rfl (fun b' hb' => by cases hb'; exact ⟨rfl, rfl⟩)
    | field =>
      simp only [inputLvs, bind, Except.bind, reduceCtorEq, ↓reduceIte] at h
      split at h
      · cases h
      rename_i r hr
      obtain ⟨rest, st2⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tail _ none rest st2 hr rfl rfl (fun b' hb' => by cases hb')
    | index =>
      simp only [inputLvs, bind, Except.bind, ↓reduceIte] at h
      split at h
      · cases h
      rename_i r hr
      obtain ⟨rest, st2⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact tail _ none rest st2 hr rfl rfl (fun b' hb' => by cases hb')

/-- **Soundness of the weld's circuit.** If the region's circuit is `lowerTop r bits = c`, an
assignment that satisfies every edge of `c.net` and carries `0` on every zero-check output, with
public inputs `xs` that `check_public` accepts, carries on its region outputs the values of
`Region.eval r xs`; a word output with a static width is below `2^width`. -/
theorem lowerTop_sound (r : Region) (bits : List Nat) (c : RegionCircuit) (h : lowerTop r bits = .ok c)
    (v : Assign) (xs : List Val) (hholds : c.net.Holds v)
    (hzero : ∀ z ∈ c.net.outputs.drop c.nOutputs, v z = Fp61.zero)
    (hpub : Forall2 (fun w x => (v w).val = Val.asWord x) (c.net.inputs.take c.nPublic) xs)
    (hok : PubOk r.inputs bits xs) :
    ∃ ys, r.eval xs = some ys ∧
      Forall2 (fun w y => (v w).val = Val.asWord y) (c.net.outputs.take c.nOutputs) ys ∧
      ∀ (i b : Nat) (y : Val), c.outputBits[i]? = some (some b) → ys[i]? = some y → y.asWord < 2 ^ b := by
  unfold lowerTop at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  simp only [pure, Except.pure] at h
  split at h
  · cases h
  rename_i r1 hr1
  obtain ⟨ins, st0⟩ := r1
  split at h
  · cases h
  rename_i r2 hr2
  obtain ⟨outs, st⟩ := r2
  split at h
  · cases h
  simp only [Except.ok.injEq] at h
  subst h
  have hi0 : Inv (emptySt 0) := by
    unfold Inv; refine ⟨?_, ?_⟩ <;> intro _ h <;> simp [emptySt] at h
  obtain ⟨_, i1, hinl, hin⟩ := inputLvs_sound r.inputs bits (emptySt 0) st0 ins hr1 hi0
  obtain ⟨_, _, hreg⟩ := lowerRegion_sound r ins none st0 st outs hr2 i1
  simp only at hholds hzero hpub ⊢
  have htake : (ins.map Lv.wire ++ st.wit.reverse).take r.inputs.length = ins.map Lv.wire := by
    rw [← hinl]; simp
  have hotake : (outs.map Lv.wire ++ st.zeros.reverse).take outs.length = outs.map Lv.wire := by simp
  have hodrop : (outs.map Lv.wire ++ st.zeros.reverse).drop outs.length = st.zeros.reverse := by simp
  rw [htake] at hpub
  rw [hodrop] at hzero
  rw [hotake]
  have hsat : Sat st v := ⟨fun e he => hholds e (List.mem_reverse.mpr he),
    fun z hz => hzero z (List.mem_reverse.mpr hz)⟩
  obtain ⟨ys, hys, hry⟩ := hreg v xs hsat trivial (hin v xs (Forall2.map_left Lv.wire hpub) hok)
  refine ⟨ys, hys, Forall2.map_left' Lv.wire (hry.imp fun _ _ h => h.1), ?_⟩
  intro i b y hb hy
  simp only [List.getElem?_map] at hb
  cases hz : (r.outTys.zip outs)[i]? with
  | none => rw [hz] at hb; cases hb
  | some pr =>
    rw [hz] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    obtain ⟨tpe, l⟩ := pr
    have hl : outs[i]? = some l := by
      rw [List.getElem?_zip_eq_some] at hz; exact hz.2
    have hi : i < outs.length := by
      rcases Nat.lt_or_ge i outs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hl; cases hl
    have hyl : i < ys.length := by rw [← hry.length_eq]; exact hi
    rw [List.getElem?_eq_getElem hi] at hl
    rw [List.getElem?_eq_getElem hyl] at hy
    cases hl; cases hy
    have hR := hry.get i hi hyl
    split at hb
    · exact hR.2 b hb
    · cases hb

/-! ## Falsifier

The lowered `a - b` on 3-bit words: the honest witness for `5 - 3` is accepted with output `2`;
for `3 - 5` (which wraps in `Region.eval`) the only field solution of `x = y + r` is
`r = p - 2`, which the real circuit refuses (its limb is not a table index) and a lowering
whose difference is a plain witness accepts. -/

def rSub : Region := .mk [.word, .word] [.word (.bin .sub) (.inp 0) (.inp 1)] [.out 0 0]

def rSubSt : LSt :=
  match lowerRegion rSub [⟨0, some 3⟩, ⟨1, some 3⟩] none (emptySt 2) with
  | .ok (_, st) => st
  | .error _ => emptySt 0

/-- `Sub` with an unranged difference. -/
def subWeak (st : LSt) : LSt :=
  let s1 := witW .field st
  let s2 := addW 1 s1.1 s1.2
  let s3 := subW 0 s2.1 s2.2
  zeroW s3.1 none s3.2

theorem falsifier_lowered_sub_is_ranged :
    satB rSubSt (fill rSubSt (vals [(0, 5), (1, 3), (2, 2), (4, 250)])) = true ∧
    (fill rSubSt (vals [(0, 5), (1, 3), (2, 2), (4, 250)]) 3).val = 2 ∧
    satB (subWeak (emptySt 2)) (fill (subWeak (emptySt 2)) (vals [(0, 3), (1, 5), (2, 2287828610704211967)])) = true ∧
    satB rSubSt (fill rSubSt (vals [(0, 3), (1, 5), (2, 2287828610704211967), (4, 2287828610704211967 + 248)])) = false := by
  decide +kernel

end Dsig.Hypergraph.Weld
